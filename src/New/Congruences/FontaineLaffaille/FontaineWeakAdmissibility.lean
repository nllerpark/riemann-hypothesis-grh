/-
Copyright (c) 2026 Park Junhu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Park Junhu
-/
import New.Congruences.FontaineLaffaille.LaffailleBoundedness
import New.Congruences.FontaineLaffaille.PrescribedLatticeRealization
import Lib.PadicHodge.Crystalline.HodgeTateJumps
import Mathlib.FieldTheory.Fixed
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.RingTheory.Norm.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Fontaine Weak Admissibility (`IsCrystalline ρ → IsWeaklyAdmissible (D_cris ρ)`)

This module proves Fontaine's Weak Admissibility Theorem for crystalline representations in
arbitrary finite rank `d` and arbitrary unramified residue degree `f ≥ 1` (and for `Γ = Gp p`),
and combines it with `LaffailleBoundedness.Dcris.exists_isStronglyDivisible_of_isWeaklyAdmissible`
to obtain the existence of strongly divisible lattices in `D_cris(ρ)`.

## Structure
1. **Fundamental Period-Ring Identities**:
   - `Ainf.exists_unit_frobEnd_eq_mul`: for any unit `v ∈ A_infˣ`, there exists a unit `c ∈ A_infˣ`
     with `φ(c) = v * c` (via `OFlat.isAbsIntegrallyClosed` and `Witt.artin_schreier_witt`).
   - `Bmax.frobEnd_fixed_hodgeFil_zero_eq_Qp`: `B_max^{φ = 1} ∩ Fil^0 B_dR = ℚ_[p]`.
   - `Bmax.eq_zero_of_frobEnd_eq_p_zpow_mul_of_mem_hodgeFil`:
     `B_max^{φ = p^m} ∩ Fil^n B_dR = 0` for all `m < n`.
   - `Bmax.eq_zero_of_frobEnd_eq_p_zpow_unit_mul_of_mem_hodgeFil`:
     `B_max^{φ = p^m u} ∩ Fil^n B_dR = 0` for all `m < n` and `u ∈ A_infˣ` (and `B_cris` variants).

2. **`BmaxFixed Γ` (`K₀`) Valuation, Norm, and Cyclic Galois Group `⟨σ⟩`**:
   - Every nonzero `a ∈ K₀` factors as `p^m * u` with `u ∈ A_infˣ`, with `v_p(N_{K₀/ℚ_p}(a)) = f · m`.
   - `Bmax.eq_zero_of_frobEnd_eq_bmaxFixed_mul_of_mem_hodgeFil`:
     `B_max^{φ = a} ∩ Fil^n B_dR = 0` for all `a ∈ K₀ˣ` with `val(a) < n`.

3. **Subobject Inequality `t_H(V) ≤ t_N(V)` for `φ`-Stable `K₀`-Subspaces**:
   - Adapted `K₀`-basis and `r × r` minor determinant in `B_max`.

4. **Subobject Inequality `t_H(W) ≤ t_N(W)` for All `φ`-Stable `ℚ_[p]`-Subspaces**:
   - Galois descent `K₀ ⊗_{ℚ_p} D ≃ ∏_{h ∈ ⟨σ⟩} D^{(h)}` and telescoping `t_H = ∑_{i ≥ 1} dim Fil^i`.

5. **Full Equality `t_N(D) = t_H(D)` for Unramified Base `K = K₀` (including `Γ = Gp p`)**:
   - `New.Period.le_of_hodgeTate_stable` (Ax–Sen–Tate) shows `det(P̃) ∈ (B_dR⁺)ˣ`, yielding
     `δ⁻¹ ∈ Fil^{-t_H} B_dR` and hence `t_N(D) ≤ t_H(D)`.

6. **Main Theorems and Examples**:
   - `Dcris.isWeaklyAdmissible_of_isCrystalline`, `Dcris.isWeaklyAdmissible_of_isCrystalline_Gp`,
     `Dcris.exists_isStronglyDivisible_of_isCrystalline`, and rank-1 / rank-2 examples.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 160000

namespace New.Congruences.FontaineLaffaille

open New New.Period New.Lift New.Variety Submodule TensorProduct

/-! ============================================================================================
## Section 1: Fundamental Period-Ring Identities
============================================================================================ -/

section PeriodRingIdentities

variable {p : ℕ} [hp : ThePrime p]

/-- **Unit-Stripping Lemma in `A_inf`**:
For every unit `v ∈ A_infˣ`, there exists a unit `c ∈ A_infˣ` such that `φ(c) = v * c`.
Proved via `OFlat.isAbsIntegrallyClosed` (modulo `p`) and `Witt.artin_schreier_witt` (for `1 + p A_inf`). -/
theorem Ainf.exists_unit_frobEnd_eq_mul (v : (Ainf (p := p))ˣ) :
    ∃ c : (Ainf (p := p))ˣ, frobEnd c.val = v.val * c.val := by
  -- Step 1: Solve `c₀ ^ (p - 1) = constantCoeff v` in the absolutely integrally closed ring `OFlat`.
  let v₀ : OFlat (p := p) := WittVector.constantCoeff v.val
  have hv₀_unit : IsUnit v₀ := v.isUnit.map WittVector.constantCoeff
  have h_aic : IsAbsIntegrallyClosed (OFlat (p := p)) := OFlat.isAbsIntegrallyClosed
  have hp_sub_pos : 0 < p - 1 := Nat.sub_pos_of_lt hp.out.one_lt
  let poly : Polynomial (OFlat (p := p)) := Polynomial.X ^ (p - 1) - Polynomial.C v₀
  have hmonic : poly.Monic :=
    Polynomial.monic_X_pow_sub_C v₀ (Nat.ne_of_gt hp_sub_pos)
  have hdeg : 0 < poly.natDegree := by
    rw [Polynomial.natDegree_X_pow_sub_C]
    exact hp_sub_pos
  obtain ⟨c₀, hc₀_root⟩ := h_aic.exists_root poly hmonic hdeg
  have hc₀_pow : c₀ ^ (p - 1) = v₀ := by
    have h1 : Polynomial.eval c₀ poly = 0 := hc₀_root
    simp only [poly, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C, sub_eq_zero] at h1
    exact h1
  have hc₀_unit : IsUnit c₀ := by
    have hdvd : c₀ ∣ v₀ := by
      rw [← hc₀_pow]
      exact dvd_pow_self c₀ (Nat.ne_of_gt hp_sub_pos)
    exact isUnit_of_dvd_unit hdvd hv₀_unit
  -- Step 2: Lift `c₀` via Teichmüller: `c₁ = [c₀]` is a unit in `A_inf` with `φ(c₁) = [v₀] * c₁`.
  let c₁ : Ainf (p := p) := WittVector.teichmuller p c₀
  have hc₁_unit : IsUnit c₁ := by
    rw [Ainf.isUnit_iff_isUnit_constantCoeff]
    simpa [c₁] using hc₀_unit
  have hc₁_frob : frobEnd c₁ = WittVector.teichmuller p v₀ * c₁ := by
    rw [frobEnd_teichmuller]
    change (WittVector.teichmuller p c₀) ^ p = WittVector.teichmuller p v₀ * WittVector.teichmuller p c₀
    rw [← map_pow, ← map_mul]
    congr 1
    calc c₀ ^ p = c₀ ^ ((p - 1) + 1) := by rw [Nat.sub_add_cancel (Nat.le_of_lt hp.out.one_lt)]
      _ = c₀ ^ (p - 1) * c₀ := by rw [pow_succ]
      _ = v₀ * c₀ := by rw [hc₀_pow]
  -- Step 3: Form `w₀ = v * [v₀]⁻¹ ≡ 1 (mod p)` in `A_inf`.
  let t₀ : Ainf (p := p) := WittVector.teichmuller p v₀
  have ht₀_unit : IsUnit t₀ := by
    rw [Ainf.isUnit_iff_isUnit_constantCoeff]
    simpa [t₀] using hv₀_unit
  let w₀ : Ainf (p := p) := v.val * ht₀_unit.unit⁻¹.val
  have hw₀_const : WittVector.constantCoeff w₀ = 1 := by
    have hmul : WittVector.constantCoeff t₀ * WittVector.constantCoeff ht₀_unit.unit⁻¹.val = 1 := by
      rw [← map_mul]
      change WittVector.constantCoeff (ht₀_unit.unit.val * ht₀_unit.unit⁻¹.val) = 1
      rw [Units.mul_inv, map_one]
    have ht₀_c : WittVector.constantCoeff t₀ = v₀ := by
      simp [t₀]
    rw [map_mul]
    change v₀ * WittVector.constantCoeff ht₀_unit.unit⁻¹.val = 1
    rwa [← ht₀_c]
  have hp_dvd : (p : Ainf (p := p)) ∣ w₀ - 1 := by
    have h1 : (p : WittVector p (OFlat (p := p))) ^ 1 ∣ w₀ - 1 := by
      rw [Witt.pow_dvd_sub_iff_coeff_eq]
      intro i hi
      have hi0 : i = 0 := by omega
      subst hi0
      simpa [WittVector.constantCoeff_apply] using hw₀_const
    simpa using h1
  rcases hp_dvd with ⟨r, hr⟩
  have hw₀_eq : w₀ = 1 + (p : Ainf (p := p)) * r := eq_add_of_sub_eq' hr
  -- Step 4: Solve `φ(y) - w₀ * y = r` via `Witt.artin_schreier_witt`, set `w = 1 + p * y`.
  obtain ⟨y, hy⟩ := Witt.artin_schreier_witt (p := p) (k := OFlat (p := p)) w₀ r
  let w : Ainf (p := p) := 1 + (p : Ainf (p := p)) * y
  have hw_unit : IsUnit w := by
    rw [Ainf.isUnit_iff_isUnit_constantCoeff]
    have hcw : WittVector.constantCoeff w = 1 := by
      simp only [w, map_add, map_one, map_mul, map_natCast, CharP.cast_eq_zero, zero_mul, add_zero]
    rw [hcw]
    exact isUnit_one
  have hw_frob : frobEnd w = w₀ * w := by
    rw [frobEnd_eq_frobenius]
    have hfrob_y : WittVector.frobenius y = w₀ * y + r := by
      rw [← hy]; ring
    change WittVector.frobenius (1 + (p : Ainf (p := p)) * y) = w₀ * (1 + (p : Ainf (p := p)) * y)
    rw [map_add, map_one, map_mul, map_natCast, hfrob_y]
    rw [hw₀_eq]
    ring
  -- Step 5: Combine `c = c₁ * w`.
  refine ⟨hc₁_unit.unit * hw_unit.unit, ?_⟩
  change frobEnd (c₁ * w) = v.val * (c₁ * w)
  rw [map_mul, hc₁_frob, hw_frob]
  have htw : t₀ * w₀ = v.val := by
    change ht₀_unit.unit.val * (v.val * ht₀_unit.unit⁻¹.val) = v.val
    rw [mul_left_comm, Units.mul_inv, mul_one]
  calc t₀ * c₁ * (w₀ * w) = (t₀ * w₀) * (c₁ * w) := by ring
    _ = v.val * (c₁ * w) := by rw [htw]

/-- The Fontaine period `tPeriodAmax` viewed as a unit in `Bmax`. -/
def Bmax.tPeriodUnit : (Bmax (p := p))ˣ :=
  IsUnit.unit <| by
    refine (associated_mu_mul_p_tPeriodAmax.map (algebraMap (Amax (p := p)) (Bmax (p := p)))).isUnit ?_
    rw [map_mul, map_natCast]
    have hmu : IsUnit (algebraMap (Amax (p := p)) (Bmax (p := p))
        (algebraMap (Ainf (p := p)) (Amax (p := p)) (mu (p := p)))) := by
      rw [← IsScalarTower.algebraMap_apply (Ainf (p := p)) (Amax (p := p)) (Bmax (p := p)),
        IsScalarTower.algebraMap_apply (Ainf (p := p)) (BPlus (p := p)) (Bmax (p := p))]
      exact IsLocalization.Away.algebraMap_isUnit (algebraMap (Ainf (p := p)) (BPlus (p := p)) (mu (p := p)))
    have hpB : IsUnit (p : Bmax (p := p)) := by
      simpa using (BPlus.isUnit_p (p := p)).map (algebraMap (BPlus (p := p)) (Bmax (p := p)))
    exact hmu.mul hpB

lemma Bmax.tPeriodUnit_val :
    (Bmax.tPeriodUnit (p := p) : Bmax (p := p)) =
      algebraMap (Amax (p := p)) (Bmax (p := p)) (tPeriodAmax (p := p)) :=
  rfl

lemma Bmax.frobEnd_algebraMap_Amax (a : Amax (p := p)) :
    frobEnd (algebraMap (Amax (p := p)) (Bmax (p := p)) a) =
      algebraMap (Amax (p := p)) (Bmax (p := p)) (frobEnd a) := by
  rw [IsScalarTower.algebraMap_apply (Amax (p := p)) (BPlus (p := p)) (Bmax (p := p)),
    frobEnd_algebraMap, frobEnd_algebraMap]
  exact (IsScalarTower.algebraMap_apply (Amax (p := p)) (BPlus (p := p)) (Bmax (p := p)) (frobEnd a)).symm

lemma Bmax.frobEnd_algebraMap_Ainf (a : Ainf (p := p)) :
    frobEnd (algebraMap (Ainf (p := p)) (Bmax (p := p)) a) =
      algebraMap (Ainf (p := p)) (Bmax (p := p)) (frobEnd a) := by
  rw [IsScalarTower.algebraMap_apply (Ainf (p := p)) (Amax (p := p)) (Bmax (p := p)),
    Bmax.frobEnd_algebraMap_Amax, frobEnd_algebraMap]
  exact (IsScalarTower.algebraMap_apply (Ainf (p := p)) (Amax (p := p)) (Bmax (p := p)) (frobEnd a)).symm

lemma Bmax.frobEnd_tPeriodUnit :
    frobEnd (Bmax.tPeriodUnit (p := p) : Bmax (p := p)) =
      (p : Bmax (p := p)) * (Bmax.tPeriodUnit (p := p) : Bmax (p := p)) := by
  have hfrob_t : frobEnd (tPeriodAmax (p := p)) = (p : Amax (p := p)) * tPeriodAmax :=
    exists_tPeriod.choose_spec.2.1
  rw [Bmax.tPeriodUnit_val, Bmax.frobEnd_algebraMap_Amax, hfrob_t, map_mul, map_natCast]

lemma Bmax.frobEnd_tPeriodUnit_zpow (m : ℤ) :
    frobEnd (((Bmax.tPeriodUnit (p := p) ^ m : (Bmax (p := p))ˣ) : Bmax (p := p))) =
      algebraMap ℚ_[p] (Bmax (p := p)) ((p : ℚ_[p]) ^ m) *
        (((Bmax.tPeriodUnit (p := p) ^ m : (Bmax (p := p))ˣ) : Bmax (p := p))) := by
  have hp_ne : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have h1 : ∀ k : ℕ,
      frobEnd (((Bmax.tPeriodUnit (p := p) ^ k : (Bmax (p := p))ˣ) : Bmax (p := p))) =
        (p : Bmax (p := p)) ^ k *
          (((Bmax.tPeriodUnit (p := p) ^ k : (Bmax (p := p))ˣ) : Bmax (p := p))) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      simp only [pow_succ, Units.val_mul, map_mul, ih, Bmax.frobEnd_tPeriodUnit]
      ring
  cases m with
  | ofNat k =>
    simp only [Int.ofNat_eq_natCast, zpow_natCast, map_pow, map_natCast]
    exact h1 k
  | negSucc k =>
    have hmul := congrArg (fun x => frobEnd x)
      (Units.mul_inv (Bmax.tPeriodUnit (p := p) ^ (k + 1)))
    rw [map_mul, map_one, h1 (k + 1)] at hmul
    have hqp : algebraMap ℚ_[p] (Bmax (p := p)) ((p : ℚ_[p]) ^ Int.negSucc k) *
        (p : Bmax (p := p)) ^ (k + 1) = 1 := by
      rw [show (p : Bmax (p := p)) ^ (k + 1) =
          algebraMap ℚ_[p] (Bmax (p := p)) ((p : ℚ_[p]) ^ (k + 1)) by simp,
        ← map_mul, zpow_negSucc, inv_mul_cancel₀ (pow_ne_zero _ hp_ne), map_one]
    have hinv : ((Bmax.tPeriodUnit (p := p) ^ Int.negSucc k : (Bmax (p := p))ˣ) : Bmax (p := p)) =
        (((Bmax.tPeriodUnit (p := p) ^ (k + 1))⁻¹ : (Bmax (p := p))ˣ) : Bmax (p := p)) := by
      rw [zpow_negSucc]
    rw [hinv]
    have h2 := congrArg (fun x =>
      (algebraMap ℚ_[p] (Bmax (p := p)) ((p : ℚ_[p]) ^ Int.negSucc k) *
        (((Bmax.tPeriodUnit (p := p) ^ (k + 1))⁻¹ : (Bmax (p := p))ˣ) : Bmax (p := p))) * x) hmul
    simp only [mul_one] at h2
    calc frobEnd (((Bmax.tPeriodUnit (p := p) ^ (k + 1))⁻¹ : (Bmax (p := p))ˣ) : Bmax (p := p))
        = (algebraMap ℚ_[p] (Bmax (p := p)) ((p : ℚ_[p]) ^ Int.negSucc k) *
            (p : Bmax (p := p)) ^ (k + 1)) *
          ((((Bmax.tPeriodUnit (p := p) ^ (k + 1))⁻¹ : (Bmax (p := p))ˣ) : Bmax (p := p)) *
            (((Bmax.tPeriodUnit (p := p) ^ (k + 1) : (Bmax (p := p))ˣ) : Bmax (p := p)))) *
          frobEnd (((Bmax.tPeriodUnit (p := p) ^ (k + 1))⁻¹ : (Bmax (p := p))ˣ) : Bmax (p := p)) := by
            rw [hqp, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul, one_mul]
      _ = (algebraMap ℚ_[p] (Bmax (p := p)) ((p : ℚ_[p]) ^ Int.negSucc k) *
            (((Bmax.tPeriodUnit (p := p) ^ (k + 1))⁻¹ : (Bmax (p := p))ˣ) : Bmax (p := p))) *
          ((p : Bmax (p := p)) ^ (k + 1) *
            (((Bmax.tPeriodUnit (p := p) ^ (k + 1) : (Bmax (p := p))ˣ) : Bmax (p := p))) *
            frobEnd (((Bmax.tPeriodUnit (p := p) ^ (k + 1))⁻¹ : (Bmax (p := p))ˣ) : Bmax (p := p))) := by
            ring
      _ = algebraMap ℚ_[p] (Bmax (p := p)) ((p : ℚ_[p]) ^ Int.negSucc k) *
            (((Bmax.tPeriodUnit (p := p) ^ (k + 1))⁻¹ : (Bmax (p := p))ˣ) : Bmax (p := p)) := h2

lemma Bmax.algebraMap_BdR_tPeriodUnit :
    algebraMap (Bmax (p := p)) (BdR (p := p)) (Bmax.tPeriodUnit (p := p) : Bmax (p := p)) =
      (tUnit (p := p) : BdR (p := p)) := by
  rw [Bmax.tPeriodUnit_val, ← IsScalarTower.algebraMap_apply (Amax (p := p)) (Bmax (p := p)) (BdR (p := p)),
    IsScalarTower.algebraMap_apply (Amax (p := p)) (BdRPlus (p := p)) (BdR (p := p))]
  rfl

lemma Bmax.algebraMap_BdR_tPeriodUnit_zpow (m : ℤ) :
    algebraMap (Bmax (p := p)) (BdR (p := p))
        (((Bmax.tPeriodUnit (p := p) ^ m : (Bmax (p := p))ˣ) : Bmax (p := p))) =
      ((tUnit (p := p) ^ m : (BdR (p := p))ˣ) : BdR (p := p)) := by
  have hmap : Units.map (algebraMap (Bmax (p := p)) (BdR (p := p))).toMonoidHom
      (Bmax.tPeriodUnit (p := p)) = tUnit (p := p) := by
    ext
    exact Bmax.algebraMap_BdR_tPeriodUnit (p := p)
  have hpow : Units.map (algebraMap (Bmax (p := p)) (BdR (p := p))).toMonoidHom
      (Bmax.tPeriodUnit (p := p) ^ m) = tUnit (p := p) ^ m := by
    rw [map_zpow, hmap]
  exact congrArg Units.val hpow

/-- **Fundamental Period-Ring Identity 1 (`Fil^0 B_max^{φ = 1} = ℚ_[p]`)**:
Every `φ`-fixed element of `B_max` lying in `Fil^0 B_dR = B_dR⁺` belongs to `ℚ_[p]`. -/
theorem Bmax.frobEnd_fixed_hodgeFil_zero_eq_Qp {x : Bmax (p := p)}
    (hfrob : frobEnd x = x)
    (hfil : algebraMap (Bmax (p := p)) (BdR (p := p)) x ∈ hodgeFil (p := p) 0) :
    ∃ q : ℚ_[p], algebraMap ℚ_[p] (Bmax (p := p)) q = x := by
  rw [mem_hodgeFil] at hfil
  rcases hfil with ⟨y, hy⟩
  simp only [zpow_zero, Units.val_one, mul_one] at hy
  exact Bmax.exists_padic_eq_of_frobEnd_fixed_chartFree hfrob hy.symm

/-- **Fundamental Period-Ring Identity 2 (`B_max^{φ = p^m} ∩ Fil^n B_dR = 0` for `m < n`)**:
For all `m < n`, any `x ∈ B_max` with `φ(x) = p^m x` and `x ∈ Fil^n B_dR` is `0`. -/
theorem Bmax.eq_zero_of_frobEnd_eq_p_zpow_mul_of_mem_hodgeFil {x : Bmax (p := p)} {m n : ℤ}
    (hmn : m < n)
    (hfrob : frobEnd x = algebraMap ℚ_[p] (Bmax (p := p)) ((p : ℚ_[p]) ^ m) * x)
    (hfil : algebraMap (Bmax (p := p)) (BdR (p := p)) x ∈ hodgeFil (p := p) n) :
    x = 0 := by
  have hp_ne : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  -- Set `z := t^{-m} * x ∈ B_max`.
  let z : Bmax (p := p) :=
    (((Bmax.tPeriodUnit (p := p) ^ (-m) : (Bmax (p := p))ˣ) : Bmax (p := p))) * x
  -- 1. `φ(z) = z`.
  have hz_frob : frobEnd z = z := by
    simp only [z, map_mul, Bmax.frobEnd_tPeriodUnit_zpow, hfrob]
    have hcancel : algebraMap ℚ_[p] (Bmax (p := p)) ((p : ℚ_[p]) ^ (-m)) *
        algebraMap ℚ_[p] (Bmax (p := p)) ((p : ℚ_[p]) ^ m) = 1 := by
      rw [← map_mul, ← zpow_add₀ hp_ne, neg_add_cancel, zpow_zero, map_one]
    calc algebraMap ℚ_[p] (Bmax (p := p)) ((p : ℚ_[p]) ^ (-m)) *
          (((Bmax.tPeriodUnit (p := p) ^ (-m) : (Bmax (p := p))ˣ) : Bmax (p := p))) *
          (algebraMap ℚ_[p] (Bmax (p := p)) ((p : ℚ_[p]) ^ m) * x)
        = (algebraMap ℚ_[p] (Bmax (p := p)) ((p : ℚ_[p]) ^ (-m)) *
            algebraMap ℚ_[p] (Bmax (p := p)) ((p : ℚ_[p]) ^ m)) *
          ((((Bmax.tPeriodUnit (p := p) ^ (-m) : (Bmax (p := p))ˣ) : Bmax (p := p))) * x) := by
          ring
      _ = (((Bmax.tPeriodUnit (p := p) ^ (-m) : (Bmax (p := p))ˣ) : Bmax (p := p))) * x := by
          rw [hcancel, one_mul]
  -- 2. `z ∈ Fil^{n - m} B_dR ≤ Fil^1 B_dR ≤ Fil^0 B_dR`.
  have hz_fil_nm : algebraMap (Bmax (p := p)) (BdR (p := p)) z ∈ hodgeFil (p := p) (-m + n) := by
    simp only [z, map_mul, Bmax.algebraMap_BdR_tPeriodUnit_zpow]
    have ht_mem : ((tUnit (p := p) ^ (-m) : (BdR (p := p))ˣ) : BdR (p := p)) ∈ hodgeFil (p := p) (-m) := by
      rw [mem_hodgeFil]
      exact ⟨1, by simp⟩
    exact mul_mem_hodgeFil ht_mem hfil
  have hz_fil1 : algebraMap (Bmax (p := p)) (BdR (p := p)) z ∈ hodgeFil (p := p) 1 :=
    hodgeFil_anti (by omega) hz_fil_nm
  have hz_fil0 : algebraMap (Bmax (p := p)) (BdR (p := p)) z ∈ hodgeFil (p := p) 0 :=
    hodgeFil_anti (by omega) hz_fil1
  -- 3. By `Fil^0 B_max^{φ = 1} = ℚ_[p]`, `z = q ∈ ℚ_[p] ∩ Fil^1 B_dR = 0`.
  obtain ⟨q, hq⟩ := Bmax.frobEnd_fixed_hodgeFil_zero_eq_Qp hz_frob hz_fil0
  have hq_fil1 : algebraMap (PadicAlgCl p) (BdR (p := p)) (algebraMap ℚ_[p] (PadicAlgCl p) q) ∈
      hodgeFil (p := p) 1 := by
    rw [← IsScalarTower.algebraMap_apply ℚ_[p] (PadicAlgCl p) (BdR (p := p)),
      IsScalarTower.algebraMap_apply ℚ_[p] (Bmax (p := p)) (BdR (p := p)), hq]
    exact hz_fil1
  have hq_alg0 : algebraMap ℚ_[p] (PadicAlgCl p) q = 0 :=
    (coe_mem_hodgeFil_iff.mp hq_fil1) (by omega)
  have hq0 : q = 0 := (algebraMap ℚ_[p] (PadicAlgCl p)).injective (hq_alg0.trans (map_zero _).symm)
  have hz0 : z = 0 := by rw [← hq, hq0, map_zero]
  exact ((Bmax.tPeriodUnit (p := p) ^ (-m)).isUnit.mul_right_eq_zero).mp hz0

/-- **Fundamental Period-Ring Identity 3 (`B_max^{φ = p^m u} ∩ Fil^n B_dR = 0` for `m < n`, `u ∈ A_infˣ`)**:
For any `m < n` and any unit `u ∈ A_infˣ` (covering `ℤ_[p]ˣ` as well as `W(𝔽_q)ˣ`), any `x ∈ B_max`
with `φ(x) = p^m u x` and `x ∈ Fil^n B_dR` is `0`. -/
theorem Bmax.eq_zero_of_frobEnd_eq_p_zpow_unit_mul_of_mem_hodgeFil
    {x : Bmax (p := p)} {m n : ℤ} {u : (Ainf (p := p))ˣ}
    (hmn : m < n)
    (hfrob : frobEnd x =
      (algebraMap ℚ_[p] (Bmax (p := p)) ((p : ℚ_[p]) ^ m) *
        algebraMap (Ainf (p := p)) (Bmax (p := p)) u.val) * x)
    (hfil : algebraMap (Bmax (p := p)) (BdR (p := p)) x ∈ hodgeFil (p := p) n) :
    x = 0 := by
  obtain ⟨c, hc⟩ := Ainf.exists_unit_frobEnd_eq_mul (p := p) u⁻¹
  let y : Bmax (p := p) := algebraMap (Ainf (p := p)) (Bmax (p := p)) c.val * x
  have hy_frob : frobEnd y = algebraMap ℚ_[p] (Bmax (p := p)) ((p : ℚ_[p]) ^ m) * y := by
    have hinv : algebraMap (Ainf (p := p)) (Bmax (p := p)) (u⁻¹ : (Ainf (p := p))ˣ).val *
        algebraMap (Ainf (p := p)) (Bmax (p := p)) u.val = 1 := by
      rw [← map_mul, Units.inv_mul, map_one]
    have h1 : frobEnd y =
        (algebraMap (Ainf (p := p)) (Bmax (p := p)) (u⁻¹ : (Ainf (p := p))ˣ).val *
          algebraMap (Ainf (p := p)) (Bmax (p := p)) c.val) *
        (algebraMap ℚ_[p] (Bmax (p := p)) ((p : ℚ_[p]) ^ m) *
          algebraMap (Ainf (p := p)) (Bmax (p := p)) u.val * x) := by
      rw [show y = algebraMap (Ainf (p := p)) (Bmax (p := p)) c.val * x from rfl,
        map_mul, Bmax.frobEnd_algebraMap_Ainf, hc, map_mul, hfrob]
    rw [h1]
    set a := algebraMap (Ainf (p := p)) (Bmax (p := p)) (u⁻¹ : (Ainf (p := p))ˣ).val
    set b := algebraMap (Ainf (p := p)) (Bmax (p := p)) u.val
    set d := algebraMap (Ainf (p := p)) (Bmax (p := p)) c.val
    set q := algebraMap ℚ_[p] (Bmax (p := p)) ((p : ℚ_[p]) ^ m)
    change (a * d) * (q * b * x) = q * (d * x)
    calc (a * d) * (q * b * x) = (a * b) * (q * (d * x)) := by ring
      _ = q * (d * x) := by rw [hinv, one_mul]
  have hy_fil : algebraMap (Bmax (p := p)) (BdR (p := p)) y ∈ hodgeFil (p := p) n := by
    simp only [y, map_mul]
    have hc_bdr : algebraMap (Bmax (p := p)) (BdR (p := p))
        (algebraMap (Ainf (p := p)) (Bmax (p := p)) c.val) =
        algebraMap (BdRPlus (p := p)) (BdR (p := p))
          (algebraMap (Ainf (p := p)) (BdRPlus (p := p)) c.val) := by
      rw [IsScalarTower.algebraMap_apply (Ainf (p := p)) (BPlus (p := p)) (Bmax (p := p)),
        ← IsScalarTower.algebraMap_apply (BPlus (p := p)) (Bmax (p := p)) (BdR (p := p)),
        IsScalarTower.algebraMap_apply (BPlus (p := p)) (BdRPlus (p := p)) (BdR (p := p)),
        ← IsScalarTower.algebraMap_apply (Ainf (p := p)) (BPlus (p := p)) (BdRPlus (p := p))]
    rw [mem_hodgeFil] at hfil ⊢
    rcases hfil with ⟨w, hw⟩
    refine ⟨algebraMap (Ainf (p := p)) (BdRPlus (p := p)) c.val * w, ?_⟩
    rw [algebraMap.coe_mul, mul_assoc, hw, hc_bdr]
  have hy0 : y = 0 := Bmax.eq_zero_of_frobEnd_eq_p_zpow_mul_of_mem_hodgeFil hmn hy_frob hy_fil
  have hc_unit : IsUnit (algebraMap (Ainf (p := p)) (Bmax (p := p)) c.val) :=
    c.isUnit.map (algebraMap (Ainf (p := p)) (Bmax (p := p)))
  exact (hc_unit.mul_right_eq_zero).mp hy0

/-- **`B_cris` Variant 1 (`Fil^0 B_cris^{φ = 1} ⊆ ℚ_[p]` in `B_max`)**:
Every `Bcris.frob`-fixed element of `B_cris` lying in `Fil^0 B_dR` maps to `ℚ_[p]` in `B_max`. -/
theorem Bcris.frob_fixed_hodgeFil_zero_eq_Qp {x : Bcris (p := p)}
    (hfrob : Bcris.frob (p := p) x = x)
    (hfil : algebraMap (Bmax (p := p)) (BdR (p := p)) (Bcris.toBmax (p := p) x) ∈ hodgeFil (p := p) 0) :
    ∃ q : ℚ_[p], algebraMap ℚ_[p] (Bmax (p := p)) q = Bcris.toBmax (p := p) x :=
  Bmax.frobEnd_fixed_hodgeFil_zero_eq_Qp
    (by rw [← Bcris.toBmax_frob, hfrob]) hfil

/-- **`B_cris` Variant 2 (`B_cris^{φ = p^m} ∩ Fil^n B_dR` vanishes in `B_max` for `m < n`)**: -/
theorem Bcris.toBmax_eq_zero_of_frob_eq_p_zpow_mul_of_mem_hodgeFil
    {x : Bcris (p := p)} {m n : ℤ} (hmn : m < n)
    (hfrob : Bcris.toBmax (p := p) (Bcris.frob (p := p) x) =
      algebraMap ℚ_[p] (Bmax (p := p)) ((p : ℚ_[p]) ^ m) * Bcris.toBmax (p := p) x)
    (hfil : algebraMap (Bmax (p := p)) (BdR (p := p)) (Bcris.toBmax (p := p) x) ∈ hodgeFil (p := p) n) :
    Bcris.toBmax (p := p) x = 0 :=
  Bmax.eq_zero_of_frobEnd_eq_p_zpow_mul_of_mem_hodgeFil hmn
    (by rw [← Bcris.toBmax_frob]; exact hfrob) hfil

end PeriodRingIdentities

/-! ============================================================================================
## Section 2: `BmaxFixed Γ` (`K₀`) — Valuation, Norm, and Cyclic Galois Group `⟨σ⟩`
============================================================================================ -/

section BmaxFixedTheory

variable {p : ℕ} [hp : ThePrime p] {Γ : Type*} [Group Γ] [OverGp Γ p]

/-- Every element of `BmaxFixed Γ` lies in `B_dR⁺` (inside `B_dR`). -/
lemma BmaxFixed.mem_BdRPlus (c : BmaxFixed (p := p) Γ) :
    ∃ a : BdRPlus (p := p),
      algebraMap (BdRPlus (p := p)) (BdR (p := p)) a =
        algebraMap (Bmax (p := p)) (BdR (p := p)) c.1 :=
  O5ChartFree.BmaxFixedCF.mem_BdRPlus (p := p) (Γ := Γ) c

/-- Every nonzero element of `WittFq f` factors as `p ^ k * u` with `u` mapping to a unit in `A_inf`. -/
private lemma WittFq.exists_p_pow_mul_ainfUnit {f : ℕ+} {w : WittFq (p := p) f} (hw : w ≠ 0) :
    ∃ (k : ℕ) (u : (Ainf (p := p))ˣ),
      algebraMap (WittFq (p := p) f) (Ainf (p := p)) w =
        (p : Ainf (p := p)) ^ k * u.val := by
  classical
  have hex : ∃ n : ℕ, w.coeff n ≠ 0 := by
    by_contra h
    push Not at h
    exact hw (WittVector.ext fun n => by simpa using h n)
  let k : ℕ := Nat.find hex
  have hk_ne : w.coeff k ≠ 0 := Nat.find_spec hex
  have hk_lt : ∀ i < k, w.coeff i = 0 := fun i hi => by
    by_contra h
    exact Nat.find_min hex hi h
  have hdvd : (p : WittVector p (flatFq (p := p) f)) ^ k ∣ w - 0 := by
    rw [Witt.pow_dvd_sub_iff_coeff_eq]
    intro i hi
    simpa using hk_lt i hi
  rw [sub_zero] at hdvd
  rcases hdvd with ⟨u, hu⟩
  have hu0 : WittVector.constantCoeff u ≠ 0 := by
    intro h0
    have hdvd1 : (p : WittVector p (flatFq (p := p) f)) ^ 1 ∣ u - 0 := by
      rw [Witt.pow_dvd_sub_iff_coeff_eq]
      intro i hi
      have hi0 : i = 0 := by omega
      subst hi0
      simpa [WittVector.constantCoeff_apply] using h0
    rw [sub_zero, pow_one] at hdvd1
    rcases hdvd1 with ⟨u', hu'⟩
    have hdvd_succ : (p : WittVector p (flatFq (p := p) f)) ^ (k + 1) ∣ w - 0 := by
      rw [sub_zero, hu, hu', pow_succ]
      exact ⟨u', by ring⟩
    rw [Witt.pow_dvd_sub_iff_coeff_eq] at hdvd_succ
    have hzk := hdvd_succ k (Nat.lt_succ_self k)
    simp only [WittVector.zero_coeff] at hzk
    exact hk_ne hzk
  have huA_unit : IsUnit (algebraMap (WittFq (p := p) f) (Ainf (p := p)) u) := by
    rw [Ainf.isUnit_iff_isUnit_constantCoeff]
    have hcu : IsUnit (WittVector.constantCoeff u) := isUnit_iff_ne_zero.mpr hu0
    have hconst : WittVector.constantCoeff (algebraMap (WittFq (p := p) f) (Ainf (p := p)) u) =
        (flatFq (p := p) f).subtype (WittVector.constantCoeff u) := rfl
    rw [hconst]
    exact hcu.map (flatFq (p := p) f).subtype
  refine ⟨k, huA_unit.unit, ?_⟩
  rw [hu, map_mul, map_pow, map_natCast]
  rfl

/-- **Factorization in `BmaxFixed Γ`**:
Every nonzero `a ∈ BmaxFixed Γ` factors in `Bmax` as `p ^ m * u` for some `m : ℤ` and `u ∈ A_infˣ`. -/
theorem BmaxFixed.exists_p_zpow_mul_ainfUnit {a : BmaxFixed (p := p) Γ} (ha : a ≠ 0) :
    ∃ (m : ℤ) (u : (Ainf (p := p))ˣ),
      a.1 = algebraMap ℚ_[p] (Bmax (p := p)) ((p : ℚ_[p]) ^ m) *
        algebraMap (Ainf (p := p)) (Bmax (p := p)) u.val :=
  O5ChartFree.BmaxFixedCF.exists_p_zpow_mul_ainfUnit_chartFree (p := p) (Γ := Γ) ha

/-- Every `BmaxFixed.frob`-fixed element of `BmaxFixed Γ` lies in `ℚ_[p]`. -/
theorem BmaxFixed.frob_fixed_eq_Qp {a : BmaxFixed (p := p) Γ}
    (hfrob : BmaxFixed.frob (p := p) Γ a = a) :
    ∃ q : ℚ_[p], algebraMap ℚ_[p] (BmaxFixed (p := p) Γ) q = a := by
  obtain ⟨y, hy⟩ := BmaxFixed.mem_BdRPlus a
  have hf : frobEnd a.1 = a.1 := congrArg Subtype.val hfrob
  obtain ⟨q, hq⟩ := Bmax.exists_padic_eq_of_frobEnd_fixed_chartFree hf hy.symm
  exact ⟨q, Subtype.ext hq⟩

/-- When `BmaxFixed Γ` is finite-dimensional over `ℚ_[p]`, Frobenius is a `ℚ_[p]`-algebra
automorphism `K₀ ≃ₐ[ℚ_[p]] K₀`. -/
def BmaxFixed.frobEquiv [FiniteDimensional ℚ_[p] (BmaxFixed (p := p) Γ)] :
    BmaxFixed (p := p) Γ ≃ₐ[ℚ_[p]] BmaxFixed (p := p) Γ :=
  AlgEquiv.ofBijective (BmaxFixed.frob (p := p) Γ)
    ⟨(BmaxFixed.frob (p := p) Γ).injective,
      (LinearMap.injective_iff_surjective (f := (BmaxFixed.frob (p := p) Γ).toLinearMap)).mp
        (BmaxFixed.frob (p := p) Γ).injective⟩

@[simp]
lemma BmaxFixed.frobEquiv_apply [FiniteDimensional ℚ_[p] (BmaxFixed (p := p) Γ)]
    (a : BmaxFixed (p := p) Γ) :
    BmaxFixed.frobEquiv (p := p) (Γ := Γ) a = BmaxFixed.frob (p := p) Γ a :=
  AlgEquiv.ofBijective_apply _ _ a

/-- `BmaxFixed Γ` is Galois over `ℚ_[p]`, with Galois group generated by `BmaxFixed.frobEquiv`. -/
theorem BmaxFixed.isGalois_and_zpowers [FiniteDimensional ℚ_[p] (BmaxFixed (p := p) Γ)] :
    let σ := BmaxFixed.frobEquiv (p := p) (Γ := Γ)
    let H : Subgroup (BmaxFixed (p := p) Γ ≃ₐ[ℚ_[p]] BmaxFixed (p := p) Γ) := Subgroup.zpowers σ
    IsGalois ℚ_[p] (BmaxFixed (p := p) Γ) ∧
    H = ⊤ ∧
    Finite H ∧
    Nat.card H = Module.finrank ℚ_[p] (BmaxFixed (p := p) Γ) := by
  intro σ H
  have hfin_aut : Finite (BmaxFixed (p := p) Γ ≃ₐ[ℚ_[p]] BmaxFixed (p := p) Γ) := inferInstance
  have hfin_H : Finite H := Subtype.finite
  -- Show the fixed field `IntermediateField.fixedField H` is `⊥ = ℚ_[p]`.
  have hfix : ∀ a : BmaxFixed (p := p) Γ, (∀ h : H, h.1 a = a) →
      ∃ q : ℚ_[p], algebraMap ℚ_[p] (BmaxFixed (p := p) Γ) q = a := by
    intro a ha
    have hσ : BmaxFixed.frob (p := p) Γ a = a := by
      have h1 := ha ⟨σ, Subgroup.mem_zpowers σ⟩
      simpa [σ] using h1
    exact BmaxFixed.frob_fixed_eq_Qp hσ
  have hfix_sub : IntermediateField.fixedField H = ⊥ := by
    rw [eq_bot_iff]
    intro a ha
    rw [IntermediateField.mem_fixedField_iff] at ha
    obtain ⟨q, hq⟩ := hfix a (fun h => ha h.1 h.2)
    rw [IntermediateField.mem_bot]
    exact ⟨q, hq⟩
  have hcard_eq : Nat.card H = Module.finrank ℚ_[p] (BmaxFixed (p := p) Γ) := by
    have h1 := IntermediateField.finrank_fixedField_eq_card H
    rw [hfix_sub] at h1
    have hbot_dim : Module.finrank ℚ_[p] (⊥ : IntermediateField ℚ_[p] (BmaxFixed (p := p) Γ)) = 1 := by
      rw [(IntermediateField.botEquiv ℚ_[p] (BmaxFixed (p := p) Γ)).toLinearEquiv.finrank_eq,
        Module.finrank_self]
    have hmul := Module.finrank_mul_finrank ℚ_[p]
      (⊥ : IntermediateField ℚ_[p] (BmaxFixed (p := p) Γ)) (BmaxFixed (p := p) Γ)
    rw [hbot_dim, one_mul] at hmul
    rw [hmul] at h1
    exact h1.symm
  have hgal : IsGalois ℚ_[p] (BmaxFixed (p := p) Γ) := by
    have htop : IntermediateField.fixedField (⊤ : Subgroup (BmaxFixed (p := p) Γ ≃ₐ[ℚ_[p]] BmaxFixed (p := p) Γ)) = ⊥ := by
      rw [eq_bot_iff, ← hfix_sub]
      exact IntermediateField.fixedField_antitone le_top
    exact ((IsGalois.tfae (F := ℚ_[p]) (E := BmaxFixed (p := p) Γ)).out 1 2).mpr htop
  have hH_top : H = ⊤ := by
    have : IsGalois ℚ_[p] (BmaxFixed (p := p) Γ) := hgal
    have hcard_top : Nat.card (BmaxFixed (p := p) Γ ≃ₐ[ℚ_[p]] BmaxFixed (p := p) Γ) =
        Module.finrank ℚ_[p] (BmaxFixed (p := p) Γ) := IsGalois.card_aut_eq_finrank _ _
    exact Subgroup.eq_top_of_card_eq H (hcard_eq.trans hcard_top.symm)
  exact ⟨hgal, hH_top, hfin_H, hcard_eq⟩

/-- Helper: if `u ∈ BmaxFixed Γ` maps into `A_infˣ` inside `Bmax`, then `v_p(N_{K₀/ℚ_p}(u)) = 0`. -/
lemma BmaxFixed.padic_val_norm_eq_zero_of_ainfUnit [FiniteDimensional ℚ_[p] (BmaxFixed (p := p) Γ)]
    {uK : BmaxFixed (p := p) Γ} {uA : (Ainf (p := p))ˣ}
    (hu : uK.1 = algebraMap (Ainf (p := p)) (Bmax (p := p)) uA.val) :
    Padic.valuation (Algebra.norm ℚ_[p] uK) = 0 := by
  have ⟨hgal, hH_top, _, _⟩ := BmaxFixed.isGalois_and_zpowers (p := p) (Γ := Γ)
  have : IsGalois ℚ_[p] (BmaxFixed (p := p) Γ) := hgal
  let σ := BmaxFixed.frobEquiv (p := p) (Γ := Γ)
  -- Every `h : K₀ ≃ₐ[ℚ_p] K₀` is a power `σ ^ k` (for some `k : ℕ`, since `σ` has finite order).
  have hpow : ∀ h : BmaxFixed (p := p) Γ ≃ₐ[ℚ_[p]] BmaxFixed (p := p) Γ,
      ∃ k : ℕ, h = σ ^ k := by
    intro h
    have hmem : h ∈ Subgroup.zpowers σ := by rw [hH_top]; exact Subgroup.mem_top h
    rcases hmem with ⟨z, rfl⟩
    have hord_pos : 0 < orderOf σ := orderOf_pos σ
    let r : ℕ := (z % (orderOf σ : ℤ)).toNat
    refine ⟨r, ?_⟩
    have hr : (r : ℤ) = z % (orderOf σ : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg z (Int.natCast_ne_zero.mpr (Nat.ne_of_gt hord_pos)))
    rw [← zpow_natCast, hr, zpow_mod_orderOf]
  -- For every `h : K₀ ≃ₐ[ℚ_p] K₀`, `(h uK).1` is the image of a unit of `A_inf`, hence
  -- `thetaBdR` maps it to a unit of `OC` (norm `1` in `ℂ_[p]`).
  have hunit_bdr : ∀ h : BmaxFixed (p := p) Γ ≃ₐ[ℚ_[p]] BmaxFixed (p := p) Γ,
      ∃ w : (BdRPlus (p := p))ˣ,
        algebraMap (BdRPlus (p := p)) (BdR (p := p)) w.val =
          algebraMap (Bmax (p := p)) (BdR (p := p)) (h uK).1 ∧
        ‖thetaBdR (p := p) w.val‖ = 1 := by
    intro h
    obtain ⟨k, rfl⟩ := hpow h
    have hk_val : ∀ n : ℕ, ((σ ^ n) uK).1 =
        algebraMap (Ainf (p := p)) (Bmax (p := p)) (frobEnd^[n] uA.val) := by
      intro n
      induction n with
      | zero => simpa using hu
      | succ n ih =>
        rw [pow_succ', AlgEquiv.mul_apply, Function.iterate_succ_apply', BmaxFixed.frobEquiv_apply]
        change frobEnd (((σ ^ n) uK).1) = _
        rw [ih, Bmax.frobEnd_algebraMap_Ainf]
    have hfk_unit : IsUnit (frobEnd^[k] uA.val) := by
      have h1 : frobEnd^[k] uA.val = (frobEnd ^ k : Ainf (p := p) →+* Ainf (p := p)) uA.val := by
        rw [RingHom.coe_pow]
      rw [h1]
      exact uA.isUnit.map (frobEnd ^ k : Ainf (p := p) →+* Ainf (p := p))
    let w : (BdRPlus (p := p))ˣ :=
      Units.map (algebraMap (Ainf (p := p)) (BdRPlus (p := p))).toMonoidHom hfk_unit.unit
    refine ⟨w, ?_, ?_⟩
    · rw [hk_val k]
      change algebraMap (BdRPlus (p := p)) (BdR (p := p))
          (algebraMap (Ainf (p := p)) (BdRPlus (p := p)) (frobEnd^[k] uA.val)) = _
      rw [IsScalarTower.algebraMap_apply (Ainf (p := p)) (BPlus (p := p)) (Bmax (p := p)),
        ← IsScalarTower.algebraMap_apply (BPlus (p := p)) (Bmax (p := p)) (BdR (p := p)),
        IsScalarTower.algebraMap_apply (BPlus (p := p)) (BdRPlus (p := p)) (BdR (p := p)),
        ← IsScalarTower.algebraMap_apply (Ainf (p := p)) (BPlus (p := p)) (BdRPlus (p := p))]
    · -- `thetaBdR (algebraMap Ainf BdRPlus a) = (theta a : ℂ_[p])`, and `theta` maps `Ainfˣ` to `OCˣ`.
      have hth : thetaBdR (p := p) w.val =
          (theta (p := p) (frobEnd^[k] uA.val) : ℂ_[p]) := by
        change thetaBdR (algebraMap (Ainf (p := p)) (BdRPlus (p := p)) (frobEnd^[k] uA.val)) = _
        rw [IsScalarTower.algebraMap_apply (Ainf (p := p)) (BPlus (p := p)) (BdRPlus (p := p)),
          thetaBdR_algebraMap_BPlus, thetaBPlus_ainf]
      rw [hth]
      have hoc_unit : IsUnit (theta (p := p) (frobEnd^[k] uA.val)) :=
        hfk_unit.map (theta (p := p))
      have hle1 : ‖(theta (p := p) (frobEnd^[k] uA.val) : ℂ_[p])‖ ≤ 1 :=
        (theta (p := p) (frobEnd^[k] uA.val)).2
      rcases hoc_unit.exists_right_inv with ⟨inv_oc, hinv_oc⟩
      have hinv_le1 : ‖(inv_oc : ℂ_[p])‖ ≤ 1 := inv_oc.2
      have hmul1 : ‖(theta (p := p) (frobEnd^[k] uA.val) : ℂ_[p])‖ * ‖(inv_oc : ℂ_[p])‖ = 1 := by
        rw [← norm_mul]
        have h1 : ((theta (p := p) (frobEnd^[k] uA.val) : ℂ_[p]) * (inv_oc : ℂ_[p])) = 1 := by
          exact_mod_cast hinv_oc
        rw [h1, norm_one]
      nlinarith [norm_nonneg (theta (p := p) (frobEnd^[k] uA.val) : ℂ_[p]), norm_nonneg (inv_oc : ℂ_[p])]
  -- Use `Algebra.norm_eq_prod_automorphisms` and compute the norm in `ℂ_[p]` via `thetaBdR`.
  have hnorm_prod := Algebra.norm_eq_prod_automorphisms (K := ℚ_[p]) (L := BmaxFixed (p := p) Γ) uK
  choose w hw_eq hw_norm using hunit_bdr
  have hprod_eq : algebraMap (BdRPlus (p := p)) (BdR (p := p)) (∏ h, (w h).val) =
      algebraMap (BdRPlus (p := p)) (BdR (p := p))
        (algebraMap ℚ_[p] (BdRPlus (p := p)) (Algebra.norm ℚ_[p] uK)) := by
    rw [map_prod]
    have h1 : ∏ h : BmaxFixed (p := p) Γ ≃ₐ[ℚ_[p]] BmaxFixed (p := p) Γ,
        algebraMap (BdRPlus (p := p)) (BdR (p := p)) (w h).val =
        algebraMap (Bmax (p := p)) (BdR (p := p))
          ((∏ h : BmaxFixed (p := p) Γ ≃ₐ[ℚ_[p]] BmaxFixed (p := p) Γ, h uK).1) := by
      simp_rw [hw_eq]
      rw [← map_prod]
      congr 1
      exact (SubmonoidClass.coe_finsetProd _ _).symm
    rw [h1, ← hnorm_prod]
    change algebraMap (Bmax (p := p)) (BdR (p := p))
        (algebraMap ℚ_[p] (Bmax (p := p)) (Algebra.norm ℚ_[p] uK)) = _
    rw [← IsScalarTower.algebraMap_apply ℚ_[p] (Bmax (p := p)) (BdR (p := p)),
      IsScalarTower.algebraMap_apply ℚ_[p] (BdRPlus (p := p)) (BdR (p := p))]
  have hprod_bdrPlus : (∏ h, (w h).val) =
      algebraMap ℚ_[p] (BdRPlus (p := p)) (Algebra.norm ℚ_[p] uK) :=
    IsFractionRing.injective (BdRPlus (p := p)) (BdR (p := p)) hprod_eq
  have hnorm_cp : ‖algebraMap ℚ_[p] ℂ_[p] (Algebra.norm ℚ_[p] uK)‖ = 1 := by
    have hth_eq : thetaBdR (p := p) (algebraMap ℚ_[p] (BdRPlus (p := p)) (Algebra.norm ℚ_[p] uK)) =
        algebraMap ℚ_[p] ℂ_[p] (Algebra.norm ℚ_[p] uK) := by
      simp
    rw [← hth_eq, ← hprod_bdrPlus, map_prod, norm_prod]
    exact Finset.prod_eq_one fun h _ => hw_norm h
  have hnorm_qp : ‖Algebra.norm ℚ_[p] uK‖ = 1 := by
    rwa [norm_algebraMap' ℂ_[p] (Algebra.norm ℚ_[p] uK)] at hnorm_cp
  have hne : Algebra.norm ℚ_[p] uK ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hnorm_qp; norm_num at hnorm_qp
  rw [Padic.norm_eq_zpow_neg_valuation hne] at hnorm_qp
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  by_contra hval_ne
  rcases lt_or_gt_of_ne hval_ne with hlt | hgt
  · have : ((p : ℝ) ^ (-Padic.valuation (Algebra.norm ℚ_[p] uK))) > 1 := one_lt_zpow₀ hp1 (by omega)
    linarith
  · have : ((p : ℝ) ^ (-Padic.valuation (Algebra.norm ℚ_[p] uK))) < 1 := zpow_lt_one_of_neg₀ hp1 (by omega)
    linarith

/-- If `a ∈ BmaxFixed Γ` factors as `p ^ m * u` (`u ∈ A_infˣ`), then
`v_p(N_{K₀/ℚ_p}(a)) = [K₀ : ℚ_p] * m`. -/
theorem BmaxFixed.padic_val_norm_eq_finrank_mul [FiniteDimensional ℚ_[p] (BmaxFixed (p := p) Γ)]
    {a : BmaxFixed (p := p) Γ} {m : ℤ} {uA : (Ainf (p := p))ˣ}
    (ha : a.1 = algebraMap ℚ_[p] (Bmax (p := p)) ((p : ℚ_[p]) ^ m) *
      algebraMap (Ainf (p := p)) (Bmax (p := p)) uA.val) :
    Padic.valuation (Algebra.norm ℚ_[p] a) =
      (Module.finrank ℚ_[p] (BmaxFixed (p := p) Γ) : ℤ) * m := by
  have hp_ne : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hpm_ne : (p : ℚ_[p]) ^ m ≠ 0 := zpow_ne_zero m hp_ne
  let uK : BmaxFixed (p := p) Γ :=
    algebraMap ℚ_[p] (BmaxFixed (p := p) Γ) ((p : ℚ_[p]) ^ (-m)) * a
  have huK_val : uK.1 = algebraMap (Ainf (p := p)) (Bmax (p := p)) uA.val := by
    change algebraMap ℚ_[p] (Bmax (p := p)) ((p : ℚ_[p]) ^ (-m)) * a.1 = _
    rw [ha, ← mul_assoc, ← map_mul, ← zpow_add₀ hp_ne, neg_add_cancel, zpow_zero, map_one, one_mul]
  have ha_eq : a = algebraMap ℚ_[p] (BmaxFixed (p := p) Γ) ((p : ℚ_[p]) ^ m) * uK := by
    simp only [uK, ← mul_assoc, ← map_mul, ← zpow_add₀ hp_ne, add_neg_cancel, zpow_zero, map_one, one_mul]
  have huK_ne : uK ≠ 0 := by
    intro h0
    have h1 : algebraMap (Ainf (p := p)) (Bmax (p := p)) uA.val = 0 := by
      rw [← huK_val, h0]; rfl
    exact (uA.isUnit.map (algebraMap (Ainf (p := p)) (Bmax (p := p)))).ne_zero h1
  have hnorm_uK_ne : Algebra.norm ℚ_[p] uK ≠ 0 := by
    intro h0
    exact huK_ne (Algebra.norm_eq_zero_iff.mp h0)
  have hnorm_a : Algebra.norm ℚ_[p] a =
      ((p : ℚ_[p]) ^ m) ^ Module.finrank ℚ_[p] (BmaxFixed (p := p) Γ) * Algebra.norm ℚ_[p] uK := by
    rw [ha_eq, map_mul, Algebra.norm_algebraMap]
  rw [hnorm_a, Padic.valuation_mul (pow_ne_zero _ hpm_ne) hnorm_uK_ne,
    BmaxFixed.padic_val_norm_eq_zero_of_ainfUnit huK_val, add_zero,
    Padic.valuation_pow _ _, Padic.valuation_zpow _ _, Padic.valuation_p]
  ring

/-- **Fundamental Vanishing over `K₀ = BmaxFixed Γ`**:
For any `x ∈ Bmax`, nonzero `a ∈ K₀`, and `n : ℤ`, if `v_p(N_{K₀/ℚ_p}(a)) < [K₀ : ℚ_p] * n`,
`φ(x) = a * x`, and `x ∈ Fil^n B_dR`, then `x = 0`. -/
theorem Bmax.eq_zero_of_frobEnd_eq_bmaxFixed_mul_of_mem_hodgeFil
    [FiniteDimensional ℚ_[p] (BmaxFixed (p := p) Γ)]
    {x : Bmax (p := p)} {a : BmaxFixed (p := p) Γ} (ha : a ≠ 0) {n : ℤ}
    (hlt : Padic.valuation (Algebra.norm ℚ_[p] a) <
      (Module.finrank ℚ_[p] (BmaxFixed (p := p) Γ) : ℤ) * n)
    (hfrob : frobEnd x = a.1 * x)
    (hfil : algebraMap (Bmax (p := p)) (BdR (p := p)) x ∈ hodgeFil (p := p) n) :
    x = 0 := by
  obtain ⟨m, uA, hm⟩ := BmaxFixed.exists_p_zpow_mul_ainfUnit ha
  have hval := BmaxFixed.padic_val_norm_eq_finrank_mul hm
  have hf_pos : (0 : ℤ) < (Module.finrank ℚ_[p] (BmaxFixed (p := p) Γ) : ℤ) :=
    Int.natCast_pos.mpr Module.finrank_pos
  have hmn : m < n := by nlinarith
  rw [hm] at hfrob
  exact Bmax.eq_zero_of_frobEnd_eq_p_zpow_unit_mul_of_mem_hodgeFil hmn hfrob hfil

end BmaxFixedTheory

/-! ============================================================================================
## Section 3: Adapted `K₀`-Basis, `det(φ) ≠ 0`, and `t_H(V) ≤ t_N(V)` for `K₀`-Subspaces
============================================================================================ -/

section K0SubspaceInequality

variable {p : ℕ} [hp : ThePrime p] {Γ : Type*} [Group Γ] [OverGp Γ p]
variable {T : Type*} [AddCommGroup T] [Module ℤ_[p] T]

/-- Telescoping identity for `t_H` of any finite-dimensional filtered vector space over a field `K`:
`∑_{i < p - 1} i · dim(Fil^i / Fil^{i+1}) = ∑_{i = 1}^{p - 2} dim(Fil^i)`. -/
lemma sum_mul_finrank_gr_eq_sum_finrank_fil {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V]
    (fil : ℕ → Submodule K V) (hanti : Antitone fil) (htop : fil (p - 1) = ⊥) :
    ∑ i ∈ Finset.range (p - 1),
        i * Module.finrank K (fil i ⧸ (fil (i + 1)).submoduleOf (fil i)) =
      ∑ i ∈ Finset.Ico 1 (p - 1), Module.finrank K (fil i) := by
  have hgr : ∀ i : ℕ,
      Module.finrank K (fil i ⧸ (fil (i + 1)).submoduleOf (fil i)) +
        Module.finrank K (fil (i + 1)) = Module.finrank K (fil i) := by
    intro i
    have hadd := Submodule.finrank_quotient_add_finrank ((fil (i + 1)).submoduleOf (fil i))
    have he : ((fil (i + 1)).submoduleOf (fil i)) ≃ₗ[K] fil (i + 1) :=
      { toFun := fun x => ⟨x.1.1, x.2⟩
        invFun := fun y => ⟨⟨y.1, hanti (Nat.le_succ i) y.2⟩, y.2⟩
        left_inv := fun _ => rfl, right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    rwa [he.finrank_eq] at hadd
  -- Prove by induction on `N`:
  -- `∑ i < N, i * (d i - d (i+1)) + N * d N = ∑ i ∈ Ico 1 (N + 1), d i` (in `ℤ`).
  have htele : ∀ N : ℕ,
      (∑ i ∈ Finset.range N,
          (i : ℤ) * (Module.finrank K (fil i ⧸ (fil (i + 1)).submoduleOf (fil i)) : ℤ)) +
        (N : ℤ) * (Module.finrank K (fil N) : ℤ) =
      ∑ i ∈ Finset.Ico 1 (N + 1), (Module.finrank K (fil i) : ℤ) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ]
      have hsub : (Module.finrank K (fil N ⧸ (fil (N + 1)).submoduleOf (fil N)) : ℤ) =
          (Module.finrank K (fil N) : ℤ) - (Module.finrank K (fil (N + 1)) : ℤ) := by
        have := hgr N; omega
      have hIco : Finset.Ico 1 (N + 1 + 1) = insert (N + 1) (Finset.Ico 1 (N + 1)) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hnotmem : N + 1 ∉ Finset.Ico 1 (N + 1) := by simp
      rw [hIco, Finset.sum_insert hnotmem, ← ih, hsub]
      push_cast
      ring
  have hspec := htele (p - 1)
  have hbot : Module.finrank K (fil (p - 1)) = 0 := by rw [htop, finrank_bot]
  have hp_pos : 1 ≤ p - 1 := Nat.sub_pos_of_lt hp.out.one_lt
  have hIco_eq : Finset.Ico 1 (p - 1 + 1) = insert (p - 1) (Finset.Ico 1 (p - 1)) := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  rw [hIco_eq, Finset.sum_insert (by simp), hbot, Nat.cast_zero, mul_zero, add_zero, zero_add] at hspec
  exact_mod_cast hspec

/-- Adapted basis of a finite-dimensional filtered vector space over a field `K`. -/
structure FieldAdaptedBasis {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (p : ℕ) (fil : ℕ → Submodule K V) where
  rank : ℕ
  basis : Module.Basis (Fin rank) K V
  weight : Fin rank → ℕ
  weight_lt : ∀ j, weight j < p - 1
  fil_eq_span : ∀ r : ℕ, fil r = Submodule.span K (basis '' { j | r ≤ weight j })

omit hp in
/-- Every finite-dimensional filtered vector space `(V, fil)` over a field `K` with `fil 0 = ⊤`
and `fil (p - 1) = ⊥` admits an adapted `K`-basis. -/
theorem exists_fieldAdaptedBasis {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V]
    (fil : ℕ → Submodule K V) (hzero : fil 0 = ⊤) (htop : fil (p - 1) = ⊥) (hanti : Antitone fil) :
    Nonempty (FieldAdaptedBasis p fil) := by
  classical
  -- By induction on `k` from `0` to `p - 1`, construct a basis of `fil (p - 1 - k)` adapted to `fil`.
  suffices h : ∀ k : ℕ, k ≤ p - 1 →
      ∃ (n : ℕ) (b : Module.Basis (Fin n) K (fil (p - 1 - k))) (w : Fin n → ℕ),
        (∀ j, p - 1 - k ≤ w j ∧ w j < p - 1) ∧
        (∀ r, p - 1 - k ≤ r →
          fil r = Submodule.span K ((fun j => (b j : V)) '' { j | r ≤ w j })) by
    obtain ⟨n, b, w, hw_bnd, hw_span⟩ := h (p - 1) (le_refl _)
    have h0 : p - 1 - (p - 1) = 0 := Nat.sub_self _
    let eTop : fil (p - 1 - (p - 1)) ≃ₗ[K] V :=
      (LinearEquiv.ofEq _ ⊤ (by rw [h0, hzero])).trans Submodule.topEquiv
    refine ⟨⟨n, b.map eTop, w, fun j => (hw_bnd j).2, fun r => ?_⟩⟩
    have heq : (⇑(b.map eTop) : Fin n → V) = fun j => (b j : V) := funext fun j => rfl
    rw [heq]
    exact hw_span r (by omega)
  intro k hk
  induction k with
  | zero =>
    have hbot : fil (p - 1 - 0) = ⊥ := by simpa using htop
    have hsub : Subsingleton (fil (p - 1 - 0)) := by
      refine ⟨fun x y => Subtype.ext ?_⟩
      have hx : x.1 = 0 := (Submodule.mem_bot K).mp (hbot ▸ x.2)
      have hy : y.1 = 0 := (Submodule.mem_bot K).mp (hbot ▸ y.2)
      rw [hx, hy]
    let b0 : Module.Basis (Fin 0) K (fil (p - 1 - 0)) :=
      Module.Basis.mk (v := Fin.elim0) (linearIndependent_empty_type)
        (fun x _ => by rw [Subsingleton.elim x 0]; exact Submodule.zero_mem _)
    refine ⟨0, b0, Fin.elim0, fun j => Fin.elim0 j, fun r hr => ?_⟩
    have hr_bot : fil r = ⊥ := le_bot_iff.mp ((hanti (by omega)).trans_eq htop)
    rw [hr_bot]
    have hemp : { j : Fin 0 | r ≤ j.elim0 } = ∅ := Set.eq_empty_of_isEmpty _
    rw [hemp, Set.image_empty, Submodule.span_empty]
  | succ k ih =>
    obtain ⟨n, b, w, hw_bnd, hw_span⟩ := ih (by omega)
    set r₀ : ℕ := p - 1 - (k + 1)
    have hr₀_succ : r₀ + 1 = p - 1 - k := by omega
    have hle : fil (p - 1 - k) ≤ fil r₀ := hanti (by omega)
    -- Pick a complement `C` of `(fil (p - 1 - k)).submoduleOf (fil r₀)` in `fil r₀`.
    let S : Submodule K (fil r₀) := (fil (p - 1 - k)).submoduleOf (fil r₀)
    obtain ⟨C, hSC⟩ := Submodule.exists_isCompl S
    let m : ℕ := Module.finrank K C
    let c : Module.Basis (Fin m) K C := Module.finBasis K C
    -- Combine `b` (into `S`) and `c` (into `C`) to get a basis of `fil r₀ = S ⊔ C`.
    let eS : fil (p - 1 - k) ≃ₗ[K] S :=
      { toFun := fun x => ⟨⟨x.1, hle x.2⟩, x.2⟩
        invFun := fun y => ⟨y.1.1, y.2⟩
        left_inv := fun _ => rfl, right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    let eProd : (S × C) ≃ₗ[K] fil r₀ := Submodule.prodEquivOfIsCompl S C hSC
    let bSum : Module.Basis (Fin n ⊕ Fin m) K (fil r₀) :=
      ((b.map eS).prod c).map eProd
    let eIdx : Fin (n + m) ≃ Fin n ⊕ Fin m := finSumFinEquiv.symm
    let b' : Module.Basis (Fin (n + m)) K (fil r₀) := bSum.reindex eIdx.symm
    let w' : Fin (n + m) → ℕ := fun j =>
      match eIdx j with
      | Sum.inl j₁ => w j₁
      | Sum.inr _ => r₀
    have hb'_inl : ∀ j₁ : Fin n, (b' (finSumFinEquiv (Sum.inl j₁)) : V) = (b j₁ : V) := by
      intro j₁
      simp [b', bSum, eIdx, eProd, eS]
    have hb'_inr : ∀ j₂ : Fin m, (b' (finSumFinEquiv (Sum.inr j₂)) : V) = ((c j₂ : fil r₀) : V) := by
      intro j₂
      simp [b', bSum, eIdx, eProd]
    have hw'_inl : ∀ j₁ : Fin n, w' (finSumFinEquiv (Sum.inl j₁)) = w j₁ := by
      intro j₁; simp [w', eIdx]
    have hw'_inr : ∀ j₂ : Fin m, w' (finSumFinEquiv (Sum.inr j₂)) = r₀ := by
      intro j₂; simp [w', eIdx]
    refine ⟨n + m, b', w', fun j => ?_, fun r hr => ?_⟩
    · dsimp only [w']
      cases h : eIdx j with
      | inl j₁ => exact ⟨le_trans (by omega) (hw_bnd j₁).1, (hw_bnd j₁).2⟩
      | inr j₂ =>
        change r₀ ≤ r₀ ∧ r₀ < p - 1
        exact ⟨le_refl _, by omega⟩
    · by_cases hreq : r = r₀
      · subst hreq
        have hall : { j : Fin (n + m) | r₀ ≤ w' j } = Set.univ := by
          ext j; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
          dsimp only [w']
          cases h : eIdx j with
          | inl j₁ => exact le_trans (by omega) (hw_bnd j₁).1
          | inr j₂ => exact le_refl _
        rw [hall, Set.image_univ]
        apply le_antisymm
        · intro x hx
          have hx_eq := (b'.sum_repr ⟨x, hx⟩).symm
          have hcoe : x = ∑ j, b'.repr ⟨x, hx⟩ j • (b' j : V) := by
            have := congrArg Subtype.val hx_eq
            simpa only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] using this
          rw [hcoe]
          exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
        · rw [Submodule.span_le]
          rintro _ ⟨j, rfl⟩
          exact (b' j).2
      · have hr_ge : p - 1 - k ≤ r := by omega
        rw [hw_span r hr_ge]
        congr 1
        ext x
        simp only [Set.mem_image, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨j₁, hj₁, rfl⟩
          exact ⟨finSumFinEquiv (Sum.inl j₁), by rw [hw'_inl]; exact hj₁, hb'_inl j₁⟩
        · rintro ⟨j, hj, rfl⟩
          cases h : eIdx j with
          | inl j₁ =>
            have hj_eq : j = finSumFinEquiv (Sum.inl j₁) := by
              rw [← h]; exact (finSumFinEquiv.apply_symm_apply j).symm
            subst hj_eq
            rw [hw'_inl] at hj
            exact ⟨j₁, hj, (hb'_inl j₁).symm⟩
          | inr j₂ =>
            have hwj : w' j = r₀ := by simp [w', h]
            omega

omit hp in
lemma FieldAdaptedBasis.mem_fil {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {fil : ℕ → Submodule K V} (B : FieldAdaptedBasis p fil) (j : Fin B.rank) :
    B.basis j ∈ fil (B.weight j) := by
  rw [B.fil_eq_span (B.weight j)]
  exact Submodule.subset_span ⟨j, show B.weight j ≤ B.weight j from le_refl _, rfl⟩

omit hp in
lemma FieldAdaptedBasis.finrank_fil {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {fil : ℕ → Submodule K V} (B : FieldAdaptedBasis p fil) (r : ℕ) :
    Module.finrank K (fil r) = (Finset.univ.filter (fun j : Fin B.rank => r ≤ B.weight j)).card := by
  classical
  let s : Set (Fin B.rank) := { j | r ≤ B.weight j }
  have hli : LinearIndependent K (fun j : s => B.basis j.1) :=
    B.basis.linearIndependent.comp Subtype.val Subtype.val_injective
  have hrange : Set.range (fun j : s => B.basis j.1) = B.basis '' s := by
    ext x; simp [s]
  rw [B.fil_eq_span r, ← hrange, finrank_span_eq_card hli]
  rw [← Fintype.card_coe]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun j => by simp [s])

lemma FieldAdaptedBasis.sum_weight_eq {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {fil : ℕ → Submodule K V} (hanti : Antitone fil) (htop : fil (p - 1) = ⊥)
    (B : FieldAdaptedBasis p fil) :
    ∑ j : Fin B.rank, B.weight j =
      ∑ i ∈ Finset.range (p - 1),
        i * Module.finrank K (fil i ⧸ (fil (i + 1)).submoduleOf (fil i)) := by
  classical
  rw [sum_mul_finrank_gr_eq_sum_finrank_fil fil hanti htop]
  simp_rw [B.finrank_fil]
  have hcard : ∀ i : ℕ,
      (Finset.univ.filter (fun j : Fin B.rank => i ≤ B.weight j)).card =
        ∑ j : Fin B.rank, if i ≤ B.weight j then 1 else 0 := fun i => by
    rw [Finset.sum_boole, Nat.cast_id]
  simp_rw [hcard]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.card_filter]
  have hfilt : (Finset.Ico 1 (p - 1)).filter (fun i => i ≤ B.weight j) =
      Finset.Ico 1 (B.weight j + 1) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_Ico]
    have hlt := B.weight_lt j
    omega
  rw [hfilt, Nat.card_Ico]
  omega

/-- If `Dcris ρ` is finite-dimensional over `ℚ_[p]` and nontrivial, then `BmaxFixed Γ` is
finite-dimensional over `ℚ_[p]`. -/
lemma BmaxFixed.finiteDimensional_of_nontrivial (ρ : Representation ℤ_[p] Γ T)
    [FiniteDimensional ℚ_[p] (Dcris (p := p) ρ)] [Nontrivial (Dcris (p := p) ρ)] :
    FiniteDimensional ℚ_[p] (BmaxFixed (p := p) Γ) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : Dcris (p := p) ρ)
  let f : BmaxFixed (p := p) Γ →ₗ[ℚ_[p]] Dcris (p := p) ρ :=
    { toFun := fun c => c • v
      map_add' := fun c₁ c₂ => add_smul c₁ c₂ v
      map_smul' := fun q c => by
        simp only [RingHom.id_apply]
        rw [← algebraMap_smul (BmaxFixed (p := p) Γ) q, smul_assoc, algebraMap_smul] }
  have hinj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    exact (smul_eq_zero.mp hc).resolve_right hv
  have hle := LinearMap.lift_rank_le_of_injective f hinj
  have hlt_lift : Cardinal.lift (Module.rank ℚ_[p] (BmaxFixed (p := p) Γ)) < Cardinal.aleph0 := by
    have h1 := Module.rank_lt_aleph0 ℚ_[p] (Dcris (p := p) ρ)
    exact lt_of_le_of_lt hle (by simpa using h1)
  have hlt : Module.rank ℚ_[p] (BmaxFixed (p := p) Γ) < Cardinal.aleph0 := by
    simpa [Cardinal.lift_lt_aleph0] using hlt_lift
  let b := Module.Basis.ofVectorSpace ℚ_[p] (BmaxFixed (p := p) Γ)
  have hcard : Cardinal.mk (Module.Basis.ofVectorSpaceIndex ℚ_[p] (BmaxFixed (p := p) Γ)) < Cardinal.aleph0 := by
    rw [b.mk_eq_rank'']
    exact hlt
  have : Finite (Module.Basis.ofVectorSpaceIndex ℚ_[p] (BmaxFixed (p := p) Γ)) :=
    Cardinal.lt_aleph0_iff_finite.mp hcard
  exact Module.Finite.of_basis b

/-- Helper: `LinearMap.det (BmaxFixed.frob Γ).toLinearMap ≠ 0`. -/
lemma BmaxFixed.det_frob_ne_zero [FiniteDimensional ℚ_[p] (BmaxFixed (p := p) Γ)] :
    LinearMap.det (BmaxFixed.frob (p := p) Γ).toLinearMap ≠ 0 := by
  let σ := BmaxFixed.frobEquiv (p := p) (Γ := Γ)
  have hord_pos : 0 < orderOf σ := orderOf_pos σ
  have hlin_pow : ((BmaxFixed.frob (p := p) Γ).toLinearMap) ^ orderOf σ = LinearMap.id := by
    have h1 : ∀ n : ℕ, ((BmaxFixed.frob (p := p) Γ).toLinearMap) ^ n = (σ ^ n).toLinearMap := by
      intro n
      induction n with
      | zero => ext x; rfl
      | succ n ih =>
        ext x; rw [pow_succ', pow_succ', Module.End.mul_apply, ih]; simp [σ]
    rw [h1, pow_orderOf_eq_one σ]; rfl
  have hdet_pow : (LinearMap.det (BmaxFixed.frob (p := p) Γ).toLinearMap) ^ orderOf σ = 1 := by
    rw [← map_pow LinearMap.det, hlin_pow, LinearMap.det_id]
  intro h0
  rw [h0, zero_pow (Nat.ne_of_gt hord_pos)] at hdet_pow
  exact zero_ne_one hdet_pow

/-- Helper: `Padic.valuation (LinearMap.det (BmaxFixed.frob Γ).toLinearMap) = 0`. -/
lemma BmaxFixed.padic_val_det_frob_eq_zero [FiniteDimensional ℚ_[p] (BmaxFixed (p := p) Γ)] :
    Padic.valuation (LinearMap.det (BmaxFixed.frob (p := p) Γ).toLinearMap) = 0 := by
  let σ := BmaxFixed.frobEquiv (p := p) (Γ := Γ)
  have hord_pos : 0 < orderOf σ := orderOf_pos σ
  have hpow1 : σ ^ orderOf σ = 1 := pow_orderOf_eq_one σ
  have hlin_pow : ((BmaxFixed.frob (p := p) Γ).toLinearMap) ^ orderOf σ = LinearMap.id := by
    have h1 : ∀ n : ℕ, ((BmaxFixed.frob (p := p) Γ).toLinearMap) ^ n = (σ ^ n).toLinearMap := by
      intro n
      induction n with
      | zero => ext x; rfl
      | succ n ih =>
        ext x
        rw [pow_succ', pow_succ', Module.End.mul_apply, ih]
        simp [σ]
    rw [h1, hpow1]
    rfl
  have hdet_pow : (LinearMap.det (BmaxFixed.frob (p := p) Γ).toLinearMap) ^ orderOf σ = 1 := by
    rw [← map_pow LinearMap.det, hlin_pow, LinearMap.det_id]
  have hdet_ne : LinearMap.det (BmaxFixed.frob (p := p) Γ).toLinearMap ≠ 0 := by
    intro h0
    rw [h0, zero_pow (Nat.ne_of_gt hord_pos)] at hdet_pow
    exact zero_ne_one hdet_pow
  have hval := congrArg Padic.valuation hdet_pow
  rw [Padic.valuation_pow _ _, Padic.valuation_one] at hval
  have hord_ne : (orderOf σ : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.ne_of_gt hord_pos)
  exact (mul_eq_zero.mp hval).resolve_left hord_ne

/-- Helper: determinant of a `BmaxFixed.frob`-semilinear endomorphism `f` on a finite-dimensional
`K₀`-vector space `V` viewed as a `ℚ_[p]`-linear map. -/
lemma det_semilinear_frob_eq [FiniteDimensional ℚ_[p] (BmaxFixed (p := p) Γ)]
    {V : Type*} [AddCommGroup V] [Module (BmaxFixed (p := p) Γ) V] [Module ℚ_[p] V]
    [IsScalarTower ℚ_[p] (BmaxFixed (p := p) Γ) V]
    {r : ℕ} (b : Module.Basis (Fin r) (BmaxFixed (p := p) Γ) V)
    (f : V →ₛₗ[(BmaxFixed.frob (p := p) Γ).toRingHom] V)
    (fQp : V →ₗ[ℚ_[p]] V) (hfQp : ∀ v, fQp v = f v) :
    let A : Matrix (Fin r) (Fin r) (BmaxFixed (p := p) Γ) := fun k j => b.repr (f (b j)) k
    LinearMap.det fQp =
      (LinearMap.det (BmaxFixed.frob (p := p) Γ).toLinearMap) ^ r * Algebra.norm ℚ_[p] A.det := by
  intro A
  let K₀ := BmaxFixed (p := p) Γ
  -- Define `L_A : V →ₗ[K₀] V` sending `b j ↦ f (b j)` and `sigmaV : V →ₗ[ℚ_[p]] V` sending `∑ c_j b_j ↦ ∑ σ(c_j) b_j`.
  let LA : V →ₗ[K₀] V := b.constr K₀ (fun j => f (b j))
  let sigmaCoord : (Fin r → K₀) →ₗ[ℚ_[p]] (Fin r → K₀) :=
    { toFun := fun c j => BmaxFixed.frob (p := p) Γ (c j)
      map_add' := fun c₁ c₂ => funext fun j => map_add _ _ _
      map_smul' := fun q c => funext fun j => map_smul (BmaxFixed.frob (p := p) Γ).toLinearMap q (c j) }
  let eV : V ≃ₗ[ℚ_[p]] (Fin r → K₀) := b.equivFun.restrictScalars ℚ_[p]
  let sigmaV : V →ₗ[ℚ_[p]] V := eV.symm.toLinearMap.comp (sigmaCoord.comp eV.toLinearMap)
  have hcomp : fQp = (LA.restrictScalars ℚ_[p]).comp sigmaV := by
    apply LinearMap.ext
    intro v
    rw [hfQp v]
    change f v = LA (sigmaV v)
    conv_lhs => rw [← b.sum_repr v]
    rw [map_sum]
    have hSigma : sigmaV v = ∑ j : Fin r, BmaxFixed.frob (p := p) Γ (b.repr v j) • b j := by
      simp [sigmaV, sigmaCoord, eV, Module.Basis.equivFun_symm_apply]
    rw [hSigma, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smulₛₗ, map_smul, show LA (b j) = f (b j) from b.constr_basis K₀ _ j]
    rfl
  rw [hcomp, LinearMap.det_comp]
  -- 1. `det (LA.restrictScalars ℚ_[p]) = Algebra.norm ℚ_[p] A.det`.
  have hdet_LA : LinearMap.det (LA.restrictScalars ℚ_[p]) = Algebra.norm ℚ_[p] A.det := by
    have hfdV : FiniteDimensional K₀ V := Module.Finite.of_basis b
    rw [LinearMap.det_restrictScalars]
    congr 1
    rw [← LinearMap.det_toMatrix b]
    congr 1
    ext k j
    simp [A, LA, LinearMap.toMatrix_apply]
  -- 2. `det sigmaV = (det (BmaxFixed.frob Γ).toLinearMap) ^ r`.
  have hdet_Sigma : LinearMap.det sigmaV = (LinearMap.det (BmaxFixed.frob (p := p) Γ).toLinearMap) ^ r := by
    have hconj : LinearMap.det sigmaV = LinearMap.det sigmaCoord := by
      simpa [sigmaV] using LinearMap.det_conj sigmaCoord eV.symm
    rw [hconj]
    -- Compute `det sigmaCoord` in the product basis `Fin f × Fin r` of `Fin r → K₀`.
    let bK := Module.finBasis ℚ_[p] K₀
    let eIdx : ((_ : Fin r) × Fin (Module.finrank ℚ_[p] K₀)) ≃
        (Fin (Module.finrank ℚ_[p] K₀) × Fin r) :=
      (Equiv.sigmaEquivProd (Fin r) (Fin (Module.finrank ℚ_[p] K₀))).trans (Equiv.prodComm _ _)
    let bProd : Module.Basis (Fin (Module.finrank ℚ_[p] K₀) × Fin r) ℚ_[p] (Fin r → K₀) :=
      (Pi.basis (fun _ : Fin r => bK)).reindex eIdx
    rw [← LinearMap.det_toMatrix bProd, ← LinearMap.det_toMatrix bK]
    let Mf := LinearMap.toMatrix bK bK (BmaxFixed.frob (p := p) Γ).toLinearMap
    have hbProd_apply : ∀ (k : Fin (Module.finrank ℚ_[p] K₀)) (i : Fin r),
        bProd (k, i) = Pi.single i (bK k) := fun k i => by
      simp [bProd, eIdx, Pi.basis_apply]
    have hbProd_repr : ∀ (c : Fin r → K₀) (k : Fin (Module.finrank ℚ_[p] K₀)) (i : Fin r),
        bProd.repr c (k, i) = bK.repr (c i) k := fun c k i => by
      simp [bProd, eIdx, Pi.basis_repr]
    have hmat : LinearMap.toMatrix bProd bProd sigmaCoord = Matrix.blockDiagonal (fun _ : Fin r => Mf) := by
      ext ⟨k₁, i₁⟩ ⟨k₂, i₂⟩
      rw [LinearMap.toMatrix_apply, Matrix.blockDiagonal_apply, hbProd_apply, hbProd_repr]
      simp only [sigmaCoord, LinearMap.coe_mk, AddHom.coe_mk]
      by_cases hi : i₁ = i₂
      · subst hi
        simp [Mf, LinearMap.toMatrix_apply]
      · simp [hi]
    rw [hmat, Matrix.det_blockDiagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hdet_LA, hdet_Sigma, mul_comm]

/-- Helper: if a `d × r` matrix `M` over a domain `B` has `B`-linearly independent columns,
then there exists an injection `ι : Fin r ↪ Fin d` such that `(M.submatrix ι id).det ≠ 0`. -/
lemma exists_submatrix_det_ne_zero_of_col_linearIndependent
    {B : Type*} [CommRing B] [IsDomain B] {d r : ℕ} (M : Matrix (Fin d) (Fin r) B)
    (hli : LinearIndependent B (fun j : Fin r => fun i : Fin d => M i j)) :
    ∃ ι : Fin r ↪ Fin d, (M.submatrix ι id).det ≠ 0 := by
  classical
  let K := FractionRing B
  let MK : Matrix (Fin d) (Fin r) K := M.map (algebraMap B K)
  -- The columns of `MK` are `K`-linearly independent.
  have hliK : LinearIndependent K (fun j : Fin r => fun i : Fin d => MK i j) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    -- Clear denominators of `c : Fin r → K` into `B`.
    have hex : ∀ j : Fin r, ∃ (s : nonZeroDivisors B) (a : B),
        c j = IsLocalization.mk' K a s := fun j => by
      obtain ⟨⟨a, s⟩, h⟩ := IsLocalization.mk'_surjective (nonZeroDivisors B) (c j)
      exact ⟨s, a, h.symm⟩
    choose s a hsa using hex
    let S : nonZeroDivisors B := ∏ j : Fin r, s j
    have hS_ne : (algebraMap B K S.1) ≠ 0 := by
      intro h0
      exact nonZeroDivisors.ne_zero S.2 (IsFractionRing.injective B K (h0.trans (map_zero _).symm))
    let b : Fin r → B := fun j => a j * (∏ l ∈ Finset.univ.erase j, (s l).1)
    have hSc : ∀ j : Fin r, algebraMap B K S.1 * c j = algebraMap B K (b j) := by
      intro j
      have hS_split : S.1 = (s j).1 * ∏ l ∈ Finset.univ.erase j, (s l).1 := by
        simp only [S, SubmonoidClass.coe_finsetProd]
        exact (Finset.mul_prod_erase Finset.univ (fun l => (s l).1) (Finset.mem_univ j)).symm
      rw [hsa j, hS_split, map_mul, mul_comm (algebraMap B K (s j).1), mul_assoc,
        IsLocalization.mul_mk'_eq_mk'_of_mul, IsLocalization.mk'_mul_cancel_left]
      simp [b, map_mul, mul_comm]
    have hsum0 : ∑ j : Fin r, b j • (fun i : Fin d => M i j) = 0 := by
      ext i
      apply IsFractionRing.injective B K
      rw [Pi.zero_apply, map_zero, Finset.sum_apply, map_sum]
      have hci := congrFun hc i
      rw [Finset.sum_apply, Pi.zero_apply] at hci
      have hmul := congrArg (algebraMap B K S.1 * ·) hci
      rw [mul_zero, Finset.mul_sum] at hmul
      rw [← hmul]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul, map_mul, MK, Matrix.map_apply]
      rw [← mul_assoc, hSc j]
    have hb0 := Fintype.linearIndependent_iff.mp hli b hsum0
    intro j
    have hmul0 : algebraMap B K S.1 * c j = 0 := by rw [hSc j, hb0 j, map_zero]
    exact (mul_eq_zero.mp hmul0).resolve_left hS_ne
  -- Row rank = column rank = `r`: the row space of `MK` has `finrank K = r`, so `r` rows form a basis.
  have hcol_rank : Module.finrank K (LinearMap.range MK.mulVecLin) = r := by
    have hker : LinearMap.ker MK.mulVecLin = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro c hc
      rw [LinearMap.mem_ker] at hc
      have hsum : ∑ j : Fin r, c j • (fun i : Fin d => MK i j) = 0 := by
        ext i
        have hi := congrFun hc i
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply] at hi
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        simpa [mul_comm] using hi
      exact funext (Fintype.linearIndependent_iff.mp hliK c hsum)
    have h1 := LinearMap.finrank_range_add_finrank_ker MK.mulVecLin
    rw [hker, finrank_bot, add_zero, Module.finrank_fin_fun] at h1
    exact h1
  -- The rows of `MK` span `Fin r → K` (since `MK.transpose.mulVecLin` has rank `r`).
  have hrow_span : Submodule.span K (Set.range (fun i : Fin d => fun j : Fin r => MK i j)) = ⊤ := by
    have hdual : Module.finrank K (LinearMap.range MK.transpose.mulVecLin) = r := by
      have h1 := Matrix.rank_transpose MK
      exact h1.trans hcol_rank
    have hspan_eq : Submodule.span K (Set.range (fun i : Fin d => fun j : Fin r => MK i j)) =
        LinearMap.range MK.transpose.mulVecLin := by
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        refine ⟨Pi.single i 1, ?_⟩
        ext j
        simp
      · rintro _ ⟨v, rfl⟩
        have hv : MK.transpose.mulVec v = ∑ i : Fin d, v i • (fun j : Fin r => MK i j) := by
          ext j
          simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm]
        change MK.transpose.mulVec v ∈ _
        rw [hv]
        exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    rw [hspan_eq]
    exact Submodule.eq_top_of_finrank_eq (by rw [hdual, Module.finrank_fin_fun])
  -- Extract a subset of `r` rows forming a basis of `Fin r → K`.
  obtain ⟨s, hs_sub, hs_span, hs_li⟩ :=
    exists_linearIndependent K (Set.range (fun i : Fin d => fun j : Fin r => MK i j))
  -- Choose an index `i ∈ Fin d` for each element of `s`.
  have hs_fin : s.Finite := (Set.finite_range _).subset hs_sub
  let _ : Fintype s := hs_fin.fintype
  have hcard_s : Fintype.card s = r := by
    have h1 := finrank_span_eq_card hs_li
    rw [Subtype.range_coe, hs_span, hrow_span, finrank_top, Module.finrank_fin_fun] at h1
    exact h1.symm
  let e_s : Fin r ≃ s := (Fintype.equivFinOfCardEq hcard_s).symm
  have hpick : ∀ k : Fin r, ∃ i : Fin d, (fun j : Fin r => MK i j) = (e_s k).1 := fun k =>
    hs_sub (e_s k).2
  choose f hf using hpick
  have hf_inj : Function.Injective f := by
    intro k₁ k₂ heq
    apply e_s.injective
    apply Subtype.ext
    rw [← hf k₁, ← hf k₂, heq]
  let ι : Fin r ↪ Fin d := ⟨f, hf_inj⟩
  refine ⟨ι, ?_⟩
  intro hdet0
  have hdetK0 : (MK.submatrix ι id).det = 0 := by
    have hmap : ((algebraMap B K).mapMatrix (M.submatrix ι id)) = MK.submatrix ι id := by
      ext k j; rfl
    rw [← hmap, ← RingHom.map_det, hdet0, map_zero]
  have hrows_li : LinearIndependent K (MK.submatrix ι id).row := by
    have hcomp : (MK.submatrix ι id).row = (fun x : s => x.1) ∘ e_s := by
      ext k j
      exact congrFun (hf k) j
    rw [hcomp]
    exact hs_li.comp e_s e_s.injective
  have hunit : IsUnit (MK.submatrix ι id) :=
    Matrix.linearIndependent_row_iff_isUnit.mp hrows_li
  exact ((Matrix.isUnit_iff_isUnit_det _).mp hunit).ne_zero hdetK0

/-- Helper: product of elements in `hodgeFil (w j)` lies in `hodgeFil (∑ j, w j)`. -/
lemma prod_mem_hodgeFil {ι : Type*} (s : Finset ι) (f : ι → BdR (p := p)) (w : ι → ℤ)
    (hf : ∀ j ∈ s, f j ∈ hodgeFil (p := p) (w j)) :
    ∏ j ∈ s, f j ∈ hodgeFil (p := p) (∑ j ∈ s, w j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty]
    simpa using algebraMap_mem_hodgeFil_zero (p := p) (y := 1)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact mul_mem_hodgeFil (hf a (Finset.mem_insert_self a s))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- Helper: if `M : Matrix (Fin r) (Fin r) Bmax` has `j`-th column in `hodgeFil (w j)`,
then `M.det ∈ hodgeFil (∑ j, w j)`. -/
lemma det_mem_hodgeFil {r : ℕ} (M : Matrix (Fin r) (Fin r) (Bmax (p := p))) (w : Fin r → ℤ)
    (hM : ∀ i j : Fin r, algebraMap (Bmax (p := p)) (BdR (p := p)) (M i j) ∈ hodgeFil (p := p) (w j)) :
    algebraMap (Bmax (p := p)) (BdR (p := p)) M.det ∈ hodgeFil (p := p) (∑ j : Fin r, w j) := by
  rw [Matrix.det_apply, map_sum]
  refine Submodule.sum_mem _ fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul, map_mul, map_intCast, map_prod]
  have hprod : ∏ i : Fin r, algebraMap (Bmax (p := p)) (BdR (p := p)) (M (σ i) i) ∈
      hodgeFil (p := p) (∑ i : Fin r, w i) :=
    prod_mem_hodgeFil Finset.univ (fun i => algebraMap (Bmax (p := p)) (BdR (p := p)) (M (σ i) i)) w
      (fun i _ => hM (σ i) i)
  have hsign : ((Equiv.Perm.sign σ : ℤ) : BdR (p := p)) =
      algebraMap (BdRPlus (p := p)) (BdR (p := p)) ((Equiv.Perm.sign σ : ℤ) : BdRPlus (p := p)) := by
    simp
  rw [hsign, ← Algebra.smul_def]
  exact Submodule.smul_mem _ _ hprod

/-- Helper: every finite-dimensional `BmaxFixed Γ`-module `M` has a `Fin (finrank K₀ M)`-basis. -/
def finBasisOfField {K M : Type*} [Field K] [AddCommGroup M] [Module K M] [FiniteDimensional K M] :
    Module.Basis (Fin (Module.finrank K M)) K M := by
  let b0 := Module.Basis.ofVectorSpace K M
  have hfin : Finite (Module.Basis.ofVectorSpaceIndex K M) :=
    Cardinal.lt_aleph0_iff_finite.mp (by rw [b0.mk_eq_rank'']; exact Module.rank_lt_aleph0 K M)
  letI : Fintype (Module.Basis.ofVectorSpaceIndex K M) := Fintype.ofFinite _
  have hcard : Fintype.card (Module.Basis.ofVectorSpaceIndex K M) = Module.finrank K M :=
    (Module.finrank_eq_card_basis b0).symm
  exact b0.reindex (Fintype.equivFinOfCardEq hcard)

/-- For a crystalline representation `ρ` with finite-dimensional `D_cris(ρ)`, constructs a
`ℚ_[p]`-basis `eT` of `ℚ_[p] ⊗_{ℤ_[p]} T` indexed by `Fin (finrank K₀ (Dcris ρ))`, together with
its base-changed `Bmax`-basis `eB` of `Bmax ⊗_{ℤ_[p]} T` satisfying:
1. `eB` is fixed by `frobEnd ⊗ id`,
2. `x ∈ BdRHodgeFil n ↔ ∀ i, algebraMap Bmax BdR (eB.repr x i) ∈ hodgeFil n`. -/
theorem Dcris.exists_rational_basis_of_isCrystalline
    (ρ : Representation ℤ_[p] Γ T) (hcris : IsCrystalline (p := p) ρ)
    (hunram : O5ChartFree.IsUnramifiedBaseCF (p := p) Γ)
    [FiniteDimensional (BmaxFixed (p := p) Γ) (Dcris (p := p) ρ)] :
    let d := Module.finrank (BmaxFixed (p := p) Γ) (Dcris (p := p) ρ)
    ∃ (eT : Module.Basis (Fin d) ℚ_[p] (ℚ_[p] ⊗[ℤ_[p]] T))
      (eB : Module.Basis (Fin d) (Bmax (p := p)) (Bmax (p := p) ⊗[ℤ_[p]] T)),
      (∀ i, eB i = (AlgebraTensorModule.cancelBaseChange ℤ_[p] ℚ_[p] (Bmax (p := p)) (Bmax (p := p)) T)
        ((1 : Bmax (p := p)) ⊗ₜ[ℚ_[p]] eT i)) ∧
      (∀ i, tensorAction (R := ℤ_[p]) (Bmax (p := p)) ((Multiplicative.ofAdd 1, 1) : FrobGal (p := p)) 1 (eB i) = eB i) ∧
      (∀ (x : Bmax (p := p) ⊗[ℤ_[p]] T) (n : ℤ),
        periodTensorMap (Bmax (p := p)) (BdR (p := p)) LinearMap.id x ∈ BdRHodgeFil (p := p) (T := T) n ↔
          ∀ i : Fin d, algebraMap (Bmax (p := p)) (BdR (p := p)) (eB.repr x i) ∈ New.Period.hodgeFil (p := p) n) := by
  intro d
  -- Cancel base change `Bmax ⊗[ℚ_p] (ℚ_p ⊗[ℤ_p] T) ≃ₗ[Bmax] Bmax ⊗[ℤ_p] T`.
  let eCancelB := AlgebraTensorModule.cancelBaseChange ℤ_[p] ℚ_[p] (Bmax (p := p)) (Bmax (p := p)) T
  let eComp := Dcris.compEquiv_of_isCrystalline (p := p) ρ hcris hunram
  let bD : Module.Basis (Fin d) (BmaxFixed (p := p) Γ) (Dcris (p := p) ρ) :=
    finBasisOfField (K := BmaxFixed (p := p) Γ) (M := Dcris (p := p) ρ)
  let bD_Bmax : Module.Basis (Fin d) (Bmax (p := p)) (Bmax (p := p) ⊗[ℤ_[p]] T) :=
    (bD.baseChange (Bmax (p := p))).map eComp
  -- Pick a `ℚ_p`-basis `eQ` of `ℚ_p ⊗[ℤ_p] T` and compare cardinalities via `Bmax`.
  let eQ := Module.Basis.ofVectorSpace ℚ_[p] (ℚ_[p] ⊗[ℤ_[p]] T)
  let eQ_Bmax := (eQ.baseChange (Bmax (p := p))).map eCancelB
  have hmk_eq : Cardinal.mk (Module.Basis.ofVectorSpaceIndex ℚ_[p] (ℚ_[p] ⊗[ℤ_[p]] T)) =
      Cardinal.mk (ULift (Fin d)) := by
    have h1 := eQ_Bmax.mk_eq_rank''
    have h2 := (bD_Bmax.reindex Equiv.ulift.symm).mk_eq_rank''
    rw [h1, h2]
  let eIdx : Module.Basis.ofVectorSpaceIndex ℚ_[p] (ℚ_[p] ⊗[ℤ_[p]] T) ≃ Fin d :=
    (Classical.choice (Cardinal.eq.mp hmk_eq)).trans Equiv.ulift
  let eT : Module.Basis (Fin d) ℚ_[p] (ℚ_[p] ⊗[ℤ_[p]] T) := eQ.reindex eIdx
  let eB : Module.Basis (Fin d) (Bmax (p := p)) (Bmax (p := p) ⊗[ℤ_[p]] T) :=
    (eT.baseChange (Bmax (p := p))).map eCancelB
  refine ⟨eT, eB, ?_, ?_, ?_⟩
  · intro i
    simp only [eB, Module.Basis.map_apply, Module.Basis.baseChange_apply]
    rfl
  · intro i
    have hact_cancel : ∀ z : ℚ_[p] ⊗[ℤ_[p]] T,
        tensorAction (R := ℤ_[p]) (Bmax (p := p)) ((Multiplicative.ofAdd 1, 1) : FrobGal (p := p)) 1
          (eCancelB ((1 : Bmax (p := p)) ⊗ₜ[ℚ_[p]] z)) =
        eCancelB ((1 : Bmax (p := p)) ⊗ₜ[ℚ_[p]] z) := by
      intro z
      induction z using TensorProduct.inductionOn with
      | tmul q t =>
        have h1 : eCancelB ((1 : Bmax (p := p)) ⊗ₜ[ℚ_[p]] (q ⊗ₜ[ℤ_[p]] t)) =
            (algebraMap ℚ_[p] (Bmax (p := p)) q) ⊗ₜ[ℤ_[p]] t := by
          simp [eCancelB, Algebra.smul_def]
        rw [h1]
        change (frobEnd (algebraMap ℚ_[p] (Bmax (p := p)) q)) ⊗ₜ[ℤ_[p]] t =
          (algebraMap ℚ_[p] (Bmax (p := p)) q) ⊗ₜ[ℤ_[p]] t
        congr 1
        rw [Algebra.algebraMap_eq_smul_one,
          show frobEnd (q • (1 : Bmax (p := p))) =
            ((Multiplicative.ofAdd 1, 1) : FrobGal (p := p)) • (q • (1 : Bmax (p := p))) from rfl,
          smul_comm, smul_one]
      | add z₁ z₂ hz₁ hz₂ =>
        rw [tmul_add, map_add, map_add, hz₁, hz₂]
    simpa [eB, Module.Basis.baseChange_apply] using hact_cancel (eT i)
  · intro x n
    -- Base change `eT` to `BdRPlus ⊗[ℤ_p] T` and `BdR ⊗[ℤ_p] T` via `cancelBaseChange`.
    let eCancelPlus := AlgebraTensorModule.cancelBaseChange ℤ_[p] ℚ_[p] (BdRPlus (p := p)) (BdRPlus (p := p)) T
    let eCancelBdR := AlgebraTensorModule.cancelBaseChange ℤ_[p] ℚ_[p] (BdR (p := p)) (BdR (p := p)) T
    let ePlus : Module.Basis (Fin d) (BdRPlus (p := p)) (BdRPlus (p := p) ⊗[ℤ_[p]] T) :=
      (eT.baseChange (BdRPlus (p := p))).map eCancelPlus
    let eBdR : Module.Basis (Fin d) (BdR (p := p)) (BdR (p := p) ⊗[ℤ_[p]] T) :=
      (eT.baseChange (BdR (p := p))).map eCancelBdR
    -- Compatibility of `periodTensorMap` with `eB`, `ePlus`, `eBdR`.
    have hmap_B : ∀ i : Fin d,
        periodTensorMap (Bmax (p := p)) (BdR (p := p)) LinearMap.id (eB i) = eBdR i := by
      intro i
      have hgen : ∀ z : ℚ_[p] ⊗[ℤ_[p]] T,
          periodTensorMap (Bmax (p := p)) (BdR (p := p)) LinearMap.id
            (eCancelB ((1 : Bmax (p := p)) ⊗ₜ[ℚ_[p]] z)) =
          eCancelBdR ((1 : BdR (p := p)) ⊗ₜ[ℚ_[p]] z) := by
        intro z
        induction z using TensorProduct.inductionOn with
        | tmul q t =>
          have h1 : eCancelB ((1 : Bmax (p := p)) ⊗ₜ[ℚ_[p]] (q ⊗ₜ[ℤ_[p]] t)) =
              (algebraMap ℚ_[p] (Bmax (p := p)) q) ⊗ₜ[ℤ_[p]] t := by
            simp [eCancelB, Algebra.smul_def]
          have h2 : eCancelBdR ((1 : BdR (p := p)) ⊗ₜ[ℚ_[p]] (q ⊗ₜ[ℤ_[p]] t)) =
              (algebraMap ℚ_[p] (BdR (p := p)) q) ⊗ₜ[ℤ_[p]] t := by
            simp [eCancelBdR, Algebra.smul_def]
          rw [h1, h2]
          change (algebraMap (Bmax (p := p)) (BdR (p := p)) (algebraMap ℚ_[p] (Bmax (p := p)) q)) ⊗ₜ[ℤ_[p]] t = _
          rw [← IsScalarTower.algebraMap_apply ℚ_[p] (Bmax (p := p)) (BdR (p := p))]
        | add z₁ z₂ hz₁ hz₂ => rw [tmul_add, tmul_add, map_add, map_add, map_add, hz₁, hz₂]
      simpa [eB, eBdR, Module.Basis.baseChange_apply] using hgen (eT i)
    have hmap_Plus : ∀ i : Fin d,
        periodTensorMap (BdRPlus (p := p)) (BdR (p := p)) LinearMap.id (ePlus i) = eBdR i := by
      intro i
      have hgen : ∀ z : ℚ_[p] ⊗[ℤ_[p]] T,
          periodTensorMap (BdRPlus (p := p)) (BdR (p := p)) LinearMap.id
            (eCancelPlus ((1 : BdRPlus (p := p)) ⊗ₜ[ℚ_[p]] z)) =
          eCancelBdR ((1 : BdR (p := p)) ⊗ₜ[ℚ_[p]] z) := by
        intro z
        induction z using TensorProduct.inductionOn with
        | tmul q t =>
          have h1 : eCancelPlus ((1 : BdRPlus (p := p)) ⊗ₜ[ℚ_[p]] (q ⊗ₜ[ℤ_[p]] t)) =
              (algebraMap ℚ_[p] (BdRPlus (p := p)) q) ⊗ₜ[ℤ_[p]] t := by
            simp [eCancelPlus, Algebra.smul_def]
          have h2 : eCancelBdR ((1 : BdR (p := p)) ⊗ₜ[ℚ_[p]] (q ⊗ₜ[ℤ_[p]] t)) =
              (algebraMap ℚ_[p] (BdR (p := p)) q) ⊗ₜ[ℤ_[p]] t := by
            simp [eCancelBdR, Algebra.smul_def]
          rw [h1, h2]
          change (algebraMap (BdRPlus (p := p)) (BdR (p := p)) (algebraMap ℚ_[p] (BdRPlus (p := p)) q)) ⊗ₜ[ℤ_[p]] t = _
          rw [← IsScalarTower.algebraMap_apply ℚ_[p] (BdRPlus (p := p)) (BdR (p := p))]
        | add z₁ z₂ hz₁ hz₂ => rw [tmul_add, tmul_add, map_add, map_add, map_add, hz₁, hz₂]
      simpa [ePlus, eBdR, Module.Basis.baseChange_apply] using hgen (eT i)
    -- Express `periodTensorMap Bmax BdR id x` in `eBdR`.
    have hx_bdr : periodTensorMap (Bmax (p := p)) (BdR (p := p)) LinearMap.id x =
        ∑ i : Fin d, algebraMap (Bmax (p := p)) (BdR (p := p)) (eB.repr x i) • eBdR i := by
      conv_lhs => rw [← eB.sum_repr x]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, hmap_B i, algebraMap_smul]
    constructor
    · rintro ⟨y, -, hy⟩
      have hy_bdr : periodTensorMap (BdRPlus (p := p)) (BdR (p := p)) LinearMap.id y =
          ∑ i : Fin d, algebraMap (BdRPlus (p := p)) (BdR (p := p)) (ePlus.repr y i) • eBdR i := by
        conv_lhs => rw [← ePlus.sum_repr y]
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, hmap_Plus i, algebraMap_smul]
      change (((tUnit (p := p) ^ n : (BdR (p := p))ˣ) : BdR (p := p)) •
          periodTensorMap (BdRPlus (p := p)) (BdR (p := p)) LinearMap.id y) =
        periodTensorMap (Bmax (p := p)) (BdR (p := p)) LinearMap.id x at hy
      rw [hy_bdr, Finset.smul_sum, hx_bdr] at hy
      intro i
      have hi := congrArg (fun z => eBdR.repr z i) hy
      simp only [map_sum, map_smul, smul_smul, Module.Basis.repr_self, Finsupp.coe_finsetSum,
        Finsupp.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finsupp.single_apply,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hi
      rw [mem_hodgeFil]
      exact ⟨ePlus.repr y i, by rw [mul_comm]; exact hi⟩
    · intro hcoords
      choose c hc using fun i => (mem_hodgeFil.mp (hcoords i))
      refine ⟨∑ i : Fin d, c i • ePlus i, trivial, ?_⟩
      change (((tUnit (p := p) ^ n : (BdR (p := p))ˣ) : BdR (p := p)) •
          periodTensorMap (BdRPlus (p := p)) (BdR (p := p)) LinearMap.id (∑ i : Fin d, c i • ePlus i)) =
        periodTensorMap (Bmax (p := p)) (BdR (p := p)) LinearMap.id x
      rw [map_sum, Finset.smul_sum, hx_bdr]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, hmap_Plus i, ← algebraMap_smul (BdR (p := p)) (c i), smul_smul, mul_comm, hc i]

/-- **`det(Dcris.frobQp ρ) ≠ 0` for every crystalline representation `ρ`**:
This follows from invertibility of the period matrix `P ∈ GL_d(Bmax)` and `frobEnd(P) = P * A`. -/
theorem Dcris.det_frobQp_ne_zero_of_isCrystalline
    (ρ : Representation ℤ_[p] Γ T) (hcris : IsCrystalline (p := p) ρ)
    (hunram : O5ChartFree.IsUnramifiedBaseCF (p := p) Γ)
    [FiniteDimensional ℚ_[p] (Dcris (p := p) ρ)] :
    LinearMap.det (M := Dcris (p := p) ρ) (Dcris.frobQp (p := p) ρ) ≠ 0 := by
  by_cases hsub : Subsingleton (Dcris (p := p) ρ)
  · have h1 : LinearMap.det (M := Dcris (p := p) ρ) (Dcris.frobQp (p := p) ρ) = 1 :=
      LinearMap.det_eq_one_of_subsingleton _
    rw [h1]
    exact one_ne_zero
  · have : Nontrivial (Dcris (p := p) ρ) := not_subsingleton_iff_nontrivial.mp hsub
    have : FiniteDimensional ℚ_[p] (BmaxFixed (p := p) Γ) :=
      BmaxFixed.finiteDimensional_of_nontrivial ρ
    have : FiniteDimensional (BmaxFixed (p := p) Γ) (Dcris (p := p) ρ) :=
      Module.Finite.of_restrictScalars_finite ℚ_[p] (BmaxFixed (p := p) Γ) (Dcris (p := p) ρ)
    let d := Module.finrank (BmaxFixed (p := p) Γ) (Dcris (p := p) ρ)
    obtain ⟨_, eB, _, heB_frob, _⟩ := Dcris.exists_rational_basis_of_isCrystalline ρ hcris hunram
    let bD : Module.Basis (Fin d) (BmaxFixed (p := p) Γ) (Dcris (p := p) ρ) :=
      finBasisOfField (K := BmaxFixed (p := p) Γ) (M := Dcris (p := p) ρ)
    let eComp := Dcris.compEquiv_of_isCrystalline (p := p) ρ hcris hunram
    let bDB : Module.Basis (Fin d) (Bmax (p := p)) (Bmax (p := p) ⊗[ℤ_[p]] T) :=
      (bD.baseChange (Bmax (p := p))).map eComp
    have hbDB_apply : ∀ j : Fin d, bDB j = (bD j).1 := fun j => by
      simp [bDB, Module.Basis.baseChange_apply, eComp, Dcris.compEquiv_of_isCrystalline]
    -- Change-of-basis matrix `P ∈ GL_d(Bmax)` from `bDB` to `eB`.
    let P : Matrix (Fin d) (Fin d) (Bmax (p := p)) := fun i j => eB.repr (bD j).1 i
    let A : Matrix (Fin d) (Fin d) (BmaxFixed (p := p) Γ) := fun k j => bD.repr (Dcris.frob (p := p) ρ (bD j)) k
    have hP_unit : IsUnit P := by
      have hP_eq : P = LinearMap.toMatrix bDB eB LinearMap.id := by
        ext i j; simp [P, LinearMap.toMatrix_apply, hbDB_apply]
      rw [hP_eq]
      exact isUnit_iff_exists_inv.mpr ⟨LinearMap.toMatrix eB bDB LinearMap.id, by
        rw [← LinearMap.toMatrix_comp, LinearMap.comp_id, LinearMap.toMatrix_id]⟩
    -- `P.map frobEnd = P * A.map Subtype.val`.
    have hPA : P.map frobEnd = P * A.map Subtype.val := by
      ext i j
      simp only [Matrix.map_apply, Matrix.mul_apply]
      have h1 : (Dcris.frob (p := p) ρ (bD j)).1 =
          ∑ k : Fin d, (A k j).1 • (bD k).1 := by
        have hrepr := (bD.sum_repr (Dcris.frob (p := p) ρ (bD j))).symm
        have hcoe := congrArg Subtype.val hrepr
        rw [AddSubmonoidClass.coe_finsetSum] at hcoe
        exact hcoe.trans (Finset.sum_congr rfl fun k _ => rfl)
      have h2 : (Dcris.frob (p := p) ρ (bD j)).1 =
          ∑ l : Fin d, frobEnd (P l j) • eB l := by
        change tensorAction (Bmax (p := p)) ((Multiplicative.ofAdd 1, 1) : FrobGal (p := p)) 1 (bD j).1 = _
        conv_lhs => rw [← eB.sum_repr (bD j).1]
        rw [map_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [tensorAction_smul, heB_frob l]
        rfl
      have h3 : (Dcris.frob (p := p) ρ (bD j)).1 =
          ∑ l : Fin d, (∑ k : Fin d, P l k * (A k j).1) • eB l := by
        rw [h1]
        have hbk : ∀ k : Fin d, (bD k).1 = ∑ l : Fin d, P l k • eB l := fun k => (eB.sum_repr (bD k).1).symm
        simp_rw [hbk, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [← Finset.sum_smul]
        congr 1
        refine Finset.sum_congr rfl fun k _ => mul_comm _ _
      have heq_i := congrArg (fun z => eB.repr z i) (h2.symm.trans h3)
      simp only [map_sum, map_smul, Module.Basis.repr_self, Finsupp.coe_finsetSum, Finsupp.coe_smul,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finsupp.single_apply, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at heq_i
      exact heq_i
    have hdet_eq : frobEnd P.det = P.det * A.det.1 := by
      have h1 : (P.map frobEnd).det = frobEnd P.det := by
        change ((frobEnd : Bmax (p := p) →+* Bmax (p := p)).mapMatrix P).det = _
        exact (RingHom.map_det _ P).symm
      have h2 : (A.map Subtype.val).det = A.det.1 := by
        change (((BmaxFixed (p := p) Γ).val.toRingHom).mapMatrix A).det = _
        exact (RingHom.map_det _ A).symm
      rw [← h1, hPA, Matrix.det_mul, h2]
    have hAdet_ne : A.det ≠ 0 := by
      intro h0
      have hfP_unit : IsUnit (frobEnd P.det) := ((Matrix.isUnit_iff_isUnit_det P).mp hP_unit).map frobEnd
      rw [hdet_eq, h0, show (0 : BmaxFixed (p := p) Γ).1 = 0 from rfl, mul_zero] at hfP_unit
      exact hfP_unit.ne_zero rfl
    have hdet_frob := det_semilinear_frob_eq (p := p) (Γ := Γ) (V := Dcris (p := p) ρ)
      bD (Dcris.frob (p := p) ρ) (Dcris.frobQp (p := p) ρ) (fun _ => rfl)
    rw [hdet_frob]
    have hdet_sigma_ne : LinearMap.det (BmaxFixed.frob (p := p) Γ).toLinearMap ≠ 0 :=
      BmaxFixed.det_frob_ne_zero (p := p) (Γ := Γ)
    have hnorm_ne : Algebra.norm ℚ_[p] A.det ≠ 0 := fun h0 =>
      hAdet_ne (Algebra.norm_eq_zero_iff.mp h0)
    exact mul_ne_zero (pow_ne_zero d hdet_sigma_ne) hnorm_ne

set_option maxHeartbeats 400000 in
/-- **Key `K₀`-Subspace Inequality (`t_H(V) ≤ t_N(V)` for every `φ`-stable `K₀`-subspace `V ⊂ D_cris(ρ)`)**:
Proved via an adapted `K₀`-basis of `V` and an `r × r` minor determinant in `B_max`. -/
theorem Dcris.tH_le_tN_of_K0_submodule
    (ρ : Representation ℤ_[p] Γ T) (hcris : IsCrystalline (p := p) ρ)
    (hunram : O5ChartFree.IsUnramifiedBaseCF (p := p) Γ)
    (hfil_zero : Dcris.hodgeFil (p := p) ρ 0 = ⊤)
    (hfil_top : Dcris.hodgeFil (p := p) ρ ((p - 1 : ℕ) : ℤ) = ⊥)
    [FiniteDimensional ℚ_[p] (Dcris (p := p) ρ)]
    (V : Submodule (BmaxFixed (p := p) Γ) (Dcris (p := p) ρ))
    (hV_frob : ∀ v ∈ V, Dcris.frob (p := p) ρ v ∈ V) :
    let D := Dcris.toFilteredPhiModule (p := p) ρ hfil_zero hfil_top
    let VQp : Submodule ℚ_[p] D.Carrier := V.restrictScalars ℚ_[p]
    let hVQp : Submodule.map D.frob VQp ≤ VQp := by
      rintro _ ⟨v, hv, rfl⟩; exact hV_frob v hv
    ((D.restrict VQp hVQp).tH : ℤ) ≤ (D.restrict VQp hVQp).tN := by
  intro D VQp hVQp
  by_cases hVsub : Subsingleton V
  · have hsub : Subsingleton (D.restrict VQp hVQp).Carrier := hVsub
    have htH0 : (D.restrict VQp hVQp).tH = 0 := by
      rw [FilteredPhiModule.tH]
      refine Finset.sum_eq_zero fun i _ => ?_
      have : Subsingleton ((D.restrict VQp hVQp).gr i) := inferInstance
      rw [Module.finrank_zero_of_subsingleton, mul_zero]
    have htN0 : (D.restrict VQp hVQp).tN = 0 := by
      rw [FilteredPhiModule.tN, LinearMap.det_eq_one_of_subsingleton, Padic.valuation_one]
    omega
  · have : Nontrivial V := not_subsingleton_iff_nontrivial.mp hVsub
    have : Nontrivial (Dcris (p := p) ρ) := by
      obtain ⟨v, hv⟩ := exists_ne (0 : V)
      exact ⟨⟨v.1, 0, fun h => hv (Subtype.ext h)⟩⟩
    have : FiniteDimensional ℚ_[p] (BmaxFixed (p := p) Γ) :=
      BmaxFixed.finiteDimensional_of_nontrivial ρ
    have : FiniteDimensional (BmaxFixed (p := p) Γ) (Dcris (p := p) ρ) :=
      Module.Finite.of_restrictScalars_finite ℚ_[p] (BmaxFixed (p := p) Γ) (Dcris (p := p) ρ)
    let d := Module.finrank (BmaxFixed (p := p) Γ) (Dcris (p := p) ρ)
    let f := Module.finrank ℚ_[p] (BmaxFixed (p := p) Γ)
    -- Adapted `K₀`-basis `B` of `V`.
    let filV : ℕ → Submodule (BmaxFixed (p := p) Γ) V := fun i => (Dcris.hodgeFil (p := p) ρ (i : ℤ)).submoduleOf V
    have hfilV_zero : filV 0 = ⊤ := by
      ext v; simp only [Submodule.mem_top, iff_true]; change v.1 ∈ Dcris.hodgeFil (p := p) ρ 0
      rw [hfil_zero]; exact Submodule.mem_top
    have hfilV_top : filV (p - 1) = ⊥ := by
      ext v; simp only [Submodule.mem_bot]; change v.1 ∈ Dcris.hodgeFil (p := p) ρ ((p - 1 : ℕ) : ℤ) ↔ v = 0
      rw [hfil_top, Submodule.mem_bot]
      exact Submodule.coe_eq_zero
    have hfilV_anti : Antitone filV := fun _ _ h _ hv => Dcris.hodgeFil_antitone (p := p) ρ (Int.ofNat_le.mpr h) hv
    let _ : AddCommGroup V :=
      { V.addCommMonoid with
        neg := fun x => (-1 : BmaxFixed (p := p) Γ) • x
        sub := fun a b => a + (-1 : BmaxFixed (p := p) Γ) • b
        sub_eq_add_neg := fun _ _ => rfl
        neg_add_cancel := fun x => by
          calc (-1 : BmaxFixed (p := p) Γ) • x + x
              = (-1 : BmaxFixed (p := p) Γ) • x + (1 : BmaxFixed (p := p) Γ) • x := by rw [one_smul]
            _ = (-1 + 1 : BmaxFixed (p := p) Γ) • x := (add_smul _ _ _).symm
            _ = 0 := by rw [neg_add_cancel, zero_smul]
        zsmul := fun z x => (z : BmaxFixed (p := p) Γ) • x
        zsmul_zero' := fun x => by
          change ((0 : ℤ) : BmaxFixed (p := p) Γ) • x = 0
          rw [Int.cast_zero, zero_smul]
        zsmul_succ' := fun n x => by
          change ((n + 1 : ℕ) : BmaxFixed (p := p) Γ) • x = (n : BmaxFixed (p := p) Γ) • x + x
          rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul]
        zsmul_neg' := fun n x => by
          change (Int.negSucc n : BmaxFixed (p := p) Γ) • x =
            (-1 : BmaxFixed (p := p) Γ) • (((n + 1 : ℕ) : BmaxFixed (p := p) Γ) • x)
          rw [Int.cast_negSucc, smul_smul, neg_one_mul] }
    have : FiniteDimensional (BmaxFixed (p := p) Γ) V := by
      have hle : Module.rank (BmaxFixed (p := p) Γ) V ≤
          Module.rank (BmaxFixed (p := p) Γ) (Dcris (p := p) ρ) :=
        LinearMap.rank_le_of_injective V.subtype Subtype.val_injective
      have hlt : Module.rank (BmaxFixed (p := p) Γ) V < Cardinal.aleph0 :=
        lt_of_le_of_lt hle (Module.rank_lt_aleph0 _ _)
      let b0 := Module.Basis.ofVectorSpace (BmaxFixed (p := p) Γ) V
      have : Finite (Module.Basis.ofVectorSpaceIndex (BmaxFixed (p := p) Γ) V) :=
        Cardinal.lt_aleph0_iff_finite.mp (by rw [b0.mk_eq_rank'']; exact hlt)
      exact Module.Finite.of_basis b0
    obtain ⟨B⟩ := exists_fieldAdaptedBasis (p := p) filV hfilV_zero hfilV_top hfilV_anti
    -- Compute `tH(V)` over `ℚ_[p]` = `f * ∑ j, B.weight j` via telescoping (no quotients).
    have htH_eq : (D.restrict VQp hVQp).tH = f * ∑ j : Fin B.rank, B.weight j := by
      rw [FilteredPhiModule.tH,
        sum_mul_finrank_gr_eq_sum_finrank_fil (D.restrict VQp hVQp).fil
          (D.restrict VQp hVQp).fil_antitone (D.restrict VQp hVQp).fil_top,
        B.sum_weight_eq hfilV_anti hfilV_top,
        sum_mul_finrank_gr_eq_sum_finrank_fil filV hfilV_anti hfilV_top,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      let eFil : ((D.restrict VQp hVQp).fil i) ≃ₗ[ℚ_[p]] (filV i) :=
        { toFun := fun x => ⟨⟨x.1.1, x.1.2⟩, x.2⟩
          invFun := fun y => ⟨⟨y.1.1, y.1.2⟩, y.2⟩
          left_inv := fun _ => rfl, right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      rw [eFil.finrank_eq, ← Module.finrank_mul_finrank ℚ_[p] (BmaxFixed (p := p) Γ) (filV i)]
    -- Compute `tN(V)` over `ℚ_[p]` = `Padic.valuation (Algebra.norm ℚ_[p] A.det)`.
    let fV_semi : V →ₛₗ[(BmaxFixed.frob (p := p) Γ).toRingHom] V :=
      { toFun := fun v => ⟨Dcris.frob (p := p) ρ v.1, hV_frob v.1 v.2⟩
        map_add' := fun v₁ v₂ => Subtype.ext (map_add _ v₁.1 v₂.1)
        map_smul' := fun c v => Subtype.ext ((Dcris.frob (p := p) ρ).map_smul' c v.1) }
    let A : Matrix (Fin B.rank) (Fin B.rank) (BmaxFixed (p := p) Γ) := fun k j => B.basis.repr (fV_semi (B.basis j)) k
    let eV : (D.restrict VQp hVQp).Carrier ≃ₗ[ℚ_[p]] V :=
      { toFun := fun x => ⟨x.1, x.2⟩, invFun := fun y => ⟨y.1, y.2⟩,
        left_inv := fun _ => rfl, right_inv := fun _ => rfl,
        map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    let fVQp : V →ₗ[ℚ_[p]] V :=
      eV.toLinearMap.comp ((D.restrict VQp hVQp).frob.comp eV.symm.toLinearMap)
    have hdet_fV_eq : LinearMap.det (D.restrict VQp hVQp).frob =
        (LinearMap.det (BmaxFixed.frob (p := p) Γ).toLinearMap) ^ B.rank * Algebra.norm ℚ_[p] A.det := by
      have h1 : LinearMap.det fVQp =
          (LinearMap.det (BmaxFixed.frob (p := p) Γ).toLinearMap) ^ B.rank * Algebra.norm ℚ_[p] A.det :=
        det_semilinear_frob_eq (p := p) (Γ := Γ) (V := V) B.basis fV_semi fVQp (fun _ => rfl)
      rw [← h1]
      exact (LinearMap.det_conj (D.restrict VQp hVQp).frob eV).symm
    -- `A.det ≠ 0` since `Dcris.frobQp ρ` is injective (its determinant is nonzero).
    have hAdet_ne : A.det ≠ 0 := by
      have hdetD_ne : LinearMap.det D.frob ≠ 0 := Dcris.det_frobQp_ne_zero_of_isCrystalline ρ hcris hunram
      have hD_inj : Function.Injective D.frob := by
        rw [← LinearMap.ker_eq_bot]
        by_contra hne
        exact hdetD_ne (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hne)
      have hV_inj : Function.Injective (D.restrict VQp hVQp).frob := fun v₁ v₂ h =>
        Subtype.ext (hD_inj (congrArg Subtype.val h))
      have hdetV_ne : LinearMap.det (D.restrict VQp hVQp).frob ≠ 0 := by
        intro h0
        have hker := LinearMap.det_eq_zero_iff_ker_ne_bot.mp h0
        obtain ⟨v, hv_ker, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
        exact hv_ne (hV_inj (hv_ker.trans (map_zero _).symm))
      rw [hdet_fV_eq] at hdetV_ne
      intro h0
      rw [h0, Algebra.norm_zero, mul_zero] at hdetV_ne
      exact hdetV_ne rfl
    have hdet_sigma_ne : LinearMap.det (BmaxFixed.frob (p := p) Γ).toLinearMap ≠ 0 :=
      BmaxFixed.det_frob_ne_zero (p := p) (Γ := Γ)
    have hnorm_ne : Algebra.norm ℚ_[p] A.det ≠ 0 := fun h0 =>
      hAdet_ne (Algebra.norm_eq_zero_iff.mp h0)
    have htN_eq : (D.restrict VQp hVQp).tN = Padic.valuation (Algebra.norm ℚ_[p] A.det) := by
      rw [FilteredPhiModule.tN, hdet_fV_eq,
        Padic.valuation_mul (pow_ne_zero _ hdet_sigma_ne) hnorm_ne,
        Padic.valuation_pow _ _, BmaxFixed.padic_val_det_frob_eq_zero, mul_zero, zero_add]
    -- Form the `d × B.rank` coordinate matrix `M` of `B.basis` in the rational basis `eB`.
    obtain ⟨_, eB, _, heB_frob, heB_fil⟩ := Dcris.exists_rational_basis_of_isCrystalline ρ hcris hunram
    let M : Matrix (Fin d) (Fin B.rank) (Bmax (p := p)) := fun i j => eB.repr (B.basis j).1.1 i
    -- Columns of `M` are `Bmax`-linearly independent (via `Dcris.compEquiv_of_isCrystalline`).
    have hM_li : LinearIndependent (Bmax (p := p)) (fun j : Fin B.rank => fun i : Fin d => M i j) := by
      let eComp := Dcris.compEquiv_of_isCrystalline (p := p) ρ hcris hunram
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hsum_B : ∑ j : Fin B.rank, c j • (B.basis j).1.1 = 0 := by
        apply eB.repr.injective
        ext i
        rw [map_sum, map_zero, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.zero_apply]
        have hci := congrFun hc i
        simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_smul, Finsupp.coe_smul,
          Pi.zero_apply, M] using hci
      have hsum_tens : ∑ j : Fin B.rank, c j • ((1 : Bmax (p := p)) ⊗ₜ[BmaxFixed (p := p) Γ] (B.basis j).1) = 0 := by
        apply eComp.injective
        rw [map_sum, map_zero]
        simpa [eComp, Dcris.compEquiv_of_isCrystalline] using hsum_B
      -- For each `k : Fin B.rank`, construct a `K₀`-linear functional `coord_k : Dcris ρ →ₗ[K₀] K₀`
      -- picking out the `k`-th coordinate on `V` (transporting to `Fin d → K₀` to avoid diamonds),
      -- and lift it to `Bmax ⊗[K₀] Dcris ρ →ₗ[Bmax] Bmax`.
      let bD := finBasisOfField (K := BmaxFixed (p := p) Γ) (M := Dcris (p := p) ρ)
      let eD : Dcris (p := p) ρ ≃ₗ[BmaxFixed (p := p) Γ] (Fin d → BmaxFixed (p := p) Γ) := bD.equivFun
      let V_fin : Submodule (BmaxFixed (p := p) Γ) (Fin d → BmaxFixed (p := p) Γ) :=
        Submodule.map eD.toLinearMap V
      obtain ⟨W_fin, hVW_fin⟩ := Submodule.exists_isCompl V_fin
      let proj_fin : (Fin d → BmaxFixed (p := p) Γ) →ₗ[BmaxFixed (p := p) Γ] V_fin :=
        Submodule.projectionOnto V_fin W_fin hVW_fin
      let eV_fin : V ≃ₗ[BmaxFixed (p := p) Γ] V_fin :=
        { toFun := fun v => ⟨eD v.1, ⟨v.1, v.2, rfl⟩⟩
          invFun := fun y => ⟨eD.symm y.1, by
            rcases y.2 with ⟨v, hv, hvy⟩
            rw [← hvy]; simpa using hv⟩
          left_inv := fun v => Subtype.ext (eD.symm_apply_apply v.1)
          right_inv := fun y => Subtype.ext (eD.apply_symm_apply y.1)
          map_add' := fun _ _ => Subtype.ext (map_add eD _ _)
          map_smul' := fun _ _ => Subtype.ext (map_smul eD _ _) }
      let proj : Dcris (p := p) ρ →ₗ[BmaxFixed (p := p) Γ] V :=
        eV_fin.symm.toLinearMap.comp (proj_fin.comp eD.toLinearMap)
      have hproj_left : ∀ v : V, proj v.1 = v := fun v => by
        change eV_fin.symm (proj_fin (eD v.1)) = v
        have h1 : proj_fin (eV_fin v).1 = eV_fin v :=
          Submodule.projectionOnto_apply_left hVW_fin (eV_fin v)
        change eV_fin.symm (proj_fin (eV_fin v).1) = v
        rw [h1, LinearEquiv.symm_apply_apply]
      intro k
      let coordK : Dcris (p := p) ρ →ₗ[BmaxFixed (p := p) Γ] BmaxFixed (p := p) Γ :=
        (LinearMap.proj k).comp (B.basis.equivFun.toLinearMap.comp proj)
      let liftK : (Bmax (p := p) ⊗[BmaxFixed (p := p) Γ] Dcris (p := p) ρ) →ₗ[Bmax (p := p)] Bmax (p := p) :=
        AlgebraTensorModule.lift
          { toFun := fun b =>
              { toFun := fun d => b * (coordK d).1
                map_add' := fun d₁ d₂ => by rw [map_add]; exact mul_add b _ _
                map_smul' := fun a d => by
                  rw [map_smul]
                  change b * (a.1 * (coordK d).1) = a.1 * (b * (coordK d).1)
                  ring }
            map_add' := fun b₁ b₂ => LinearMap.ext fun d => add_mul b₁ b₂ _
            map_smul' := fun r b => LinearMap.ext fun d => by change (r * b) * _ = r * (b * _); ring }
      have hlift_k := congrArg liftK hsum_tens
      rw [map_sum, map_zero] at hlift_k
      have hterm : ∀ j : Fin B.rank,
          liftK (c j • ((1 : Bmax (p := p)) ⊗ₜ[BmaxFixed (p := p) Γ] (B.basis j).1)) =
            if j = k then c j else 0 := by
        intro j
        rw [map_smul]
        change c j * (1 * (coordK (B.basis j).1).1) = _
        have hcj : coordK (B.basis j).1 = if j = k then 1 else 0 := by
          simp only [coordK, LinearMap.comp_apply, LinearMap.proj_apply, LinearEquiv.coe_coe,
            hproj_left (B.basis j), Module.Basis.equivFun_self]
        rw [hcj]
        split_ifs <;> simp
      simp_rw [hterm] at hlift_k
      simpa using hlift_k
    -- Extract an invertible `B.rank × B.rank` minor `δ = (M.submatrix ι id).det ≠ 0`.
    obtain ⟨ι, hι_ne⟩ := exists_submatrix_det_ne_zero_of_col_linearIndependent M hM_li
    let δ : Bmax (p := p) := (M.submatrix ι id).det
    -- 1. `M.map frobEnd = M * A.map Subtype.val`, hence `frobEnd δ = A.det.1 * δ`.
    have hMA : M.map frobEnd = M * A.map Subtype.val := by
      ext i j
      simp only [Matrix.map_apply, Matrix.mul_apply]
      have h1 : (Dcris.frob (p := p) ρ (B.basis j).1).1 =
          ∑ k : Fin B.rank, (A k j).1 • (B.basis k).1.1 := by
        have hrepr := (B.basis.sum_repr (fV_semi (B.basis j))).symm
        have hcoe := congrArg (fun v : V => v.1.1) hrepr
        have hsum_val : (∑ k : Fin B.rank, A k j • B.basis k : V).1.1 =
            ∑ k : Fin B.rank, (A k j).1 • (B.basis k).1.1 := by
          rw [AddSubmonoidClass.coe_finsetSum, AddSubmonoidClass.coe_finsetSum]
          exact Finset.sum_congr rfl fun k _ => rfl
        exact hcoe.trans hsum_val
      have h2 : (Dcris.frob (p := p) ρ (B.basis j).1).1 =
          ∑ l : Fin d, frobEnd (M l j) • eB l := by
        change tensorAction (Bmax (p := p)) ((Multiplicative.ofAdd 1, 1) : FrobGal (p := p)) 1 (B.basis j).1.1 = _
        conv_lhs => rw [← eB.sum_repr (B.basis j).1.1]
        rw [map_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [tensorAction_smul, heB_frob l]
        rfl
      have h3 : (Dcris.frob (p := p) ρ (B.basis j).1).1 =
          ∑ l : Fin d, (∑ k : Fin B.rank, M l k * (A k j).1) • eB l := by
        rw [h1]
        have hbk : ∀ k : Fin B.rank, (B.basis k).1.1 = ∑ l : Fin d, M l k • eB l :=
          fun k => (eB.sum_repr (B.basis k).1.1).symm
        simp_rw [hbk, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [← Finset.sum_smul]
        congr 1
        refine Finset.sum_congr rfl fun k _ => mul_comm _ _
      have heq_i := congrArg (fun z => eB.repr z i) (h2.symm.trans h3)
      simp only [map_sum, map_smul, Module.Basis.repr_self, Finsupp.coe_finsetSum, Finsupp.coe_smul,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finsupp.single_apply, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at heq_i
      exact heq_i
    have hδ_frob : frobEnd δ = A.det.1 * δ := by
      have hsub_eq : (M.submatrix ι id).map frobEnd = (M.submatrix ι id) * A.map Subtype.val := by
        ext k j
        have := congrFun (congrFun hMA (ι k)) j
        simpa [Matrix.map_apply, Matrix.mul_apply, Matrix.submatrix_apply] using this
      have h1 : ((M.submatrix ι id).map frobEnd).det = frobEnd δ := by
        change ((frobEnd : Bmax (p := p) →+* Bmax (p := p)).mapMatrix (M.submatrix ι id)).det = _
        exact (RingHom.map_det _ _).symm
      have h2 : (A.map Subtype.val).det = A.det.1 := by
        change (((BmaxFixed (p := p) Γ).val.toRingHom).mapMatrix A).det = _
        exact (RingHom.map_det _ _).symm
      rw [← h1, hsub_eq, Matrix.det_mul, h2, mul_comm]
    -- 2. `δ ∈ hodgeFil (∑ j, B.weight j)`.
    have hδ_fil : algebraMap (Bmax (p := p)) (BdR (p := p)) δ ∈
        New.Period.hodgeFil (p := p) ((∑ j : Fin B.rank, B.weight j : ℕ) : ℤ) := by
      rw [Nat.cast_sum]
      refine det_mem_hodgeFil (M.submatrix ι id) (fun j => (B.weight j : ℤ)) fun k j => ?_
      have hj_fil : (B.basis j).1 ∈ Dcris.hodgeFil (p := p) ρ (B.weight j : ℤ) := B.mem_fil j
      exact (heB_fil (B.basis j).1.1 (B.weight j : ℤ)).mp hj_fil (ι k)
    -- 3. Conclude by Fundamental Vanishing over `K₀`.
    rw [htH_eq, htN_eq]
    by_contra hlt
    push Not at hlt
    have hlt' : Padic.valuation (Algebra.norm ℚ_[p] A.det) <
        (Module.finrank ℚ_[p] (BmaxFixed (p := p) Γ) : ℤ) * ((∑ j : Fin B.rank, B.weight j : ℕ) : ℤ) := by
      simpa [f, Nat.cast_mul] using hlt
    exact hι_ne (Bmax.eq_zero_of_frobEnd_eq_bmaxFixed_mul_of_mem_hodgeFil hAdet_ne hlt' hδ_frob hδ_fil)

end K0SubspaceInequality

/-! ============================================================================================
## Section 4: `t_H(W) ≤ t_N(W)` for all `φ`-Stable `ℚ_[p]`-Subspaces (via Galois Descent)
============================================================================================ -/

section QpSubspaceInequality

variable {p : ℕ} [hp : ThePrime p] {Γ : Type*} [Group Γ] [OverGp Γ p]
variable {T : Type*} [AddCommGroup T] [Module ℤ_[p] T]

/-- Helper: `b.repr (∑ l, c l • b l) i = c i`, avoiding slow `Finsupp` rewrites on large contexts. -/
private lemma basis_repr_sum_smul {K : Type*} [CommSemiring K] {V : Type*} [AddCommMonoid V]
    [Module K V] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K V) (c : ι → K) (i : ι) :
    b.repr (∑ l : ι, c l • b l) i = c i := by
  rw [map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  have h : ∀ l : ι, b.repr (c l • b l) i = if l = i then c l else 0 := fun l => by
    rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, b.repr_self, Finsupp.single_apply]
    split_ifs <;> simp
  simp_rw [h]
  rw [Finset.sum_ite_eq']
  simp

private lemma bmaxFixed_norm_ne_zero {p : ℕ} [ThePrime p] {Γ : Type*} [Group Γ] [OverGp Γ p]
    [FiniteDimensional ℚ_[p] (BmaxFixed (p := p) Γ)] {x : BmaxFixed (p := p) Γ} (hx : x ≠ 0) :
    Algebra.norm ℚ_[p] x ≠ 0 := by
  intro h
  have h1 : x * x⁻¹ = 1 := mul_inv_cancel₀ hx
  have h2 := congrArg (Algebra.norm ℚ_[p]) h1
  rw [map_mul, map_one, h, zero_mul] at h2
  exact zero_ne_one h2

private lemma bmaxFixed_norm_frob {p : ℕ} [ThePrime p] {Γ : Type*} [Group Γ] [OverGp Γ p]
    [FiniteDimensional ℚ_[p] (BmaxFixed (p := p) Γ)] (x : BmaxFixed (p := p) Γ) :
    Algebra.norm ℚ_[p] (BmaxFixed.frob (p := p) Γ x) = Algebra.norm ℚ_[p] x := by
  let σ := BmaxFixed.frobEquiv (p := p) (Γ := Γ)
  change LinearMap.det (Algebra.lmul ℚ_[p] (BmaxFixed (p := p) Γ) (σ x)) =
    LinearMap.det (Algebra.lmul ℚ_[p] (BmaxFixed (p := p) Γ) x)
  have hconj : Algebra.lmul ℚ_[p] (BmaxFixed (p := p) Γ) (σ x) =
      σ.toLinearEquiv.toLinearMap ∘ₗ
        (Algebra.lmul ℚ_[p] (BmaxFixed (p := p) Γ) x ∘ₗ σ.toLinearEquiv.symm.toLinearMap) := by
    apply LinearMap.ext; intro y
    change σ x * y = σ (x * σ.symm y)
    rw [map_mul, σ.apply_symm_apply]
  rw [hconj, LinearMap.det_conj]

/-- Twisted `K₀`-module wrapper `TwistedDcris ρ k`: same underlying abelian group `Dcris ρ`,
with `K₀`-scalar action `c • d := (σ ^ k) c • d` (where `σ = BmaxFixed.frobEquiv Γ`). -/
structure TwistedDcris (ρ : Representation ℤ_[p] Γ T) (_ : ℕ) where
  val : Dcris (p := p) ρ

namespace TwistedDcris

variable (ρ : Representation ℤ_[p] Γ T)

@[ext]
lemma ext {k : ℕ} {x y : TwistedDcris (p := p) ρ k} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

instance (k : ℕ) : AddCommGroup (TwistedDcris (p := p) ρ k) :=
  let e : TwistedDcris (p := p) ρ k ≃ Dcris (p := p) ρ :=
    { toFun := TwistedDcris.val, invFun := TwistedDcris.mk,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  e.addCommGroup

@[simp] lemma zero_val (k : ℕ) : (0 : TwistedDcris (p := p) ρ k).val = 0 := rfl
@[simp] lemma add_val (k : ℕ) (x y : TwistedDcris (p := p) ρ k) : (x + y).val = x.val + y.val := rfl
@[simp] lemma neg_val (k : ℕ) (x : TwistedDcris (p := p) ρ k) : (-x).val = -x.val := rfl
@[simp] lemma sub_val (k : ℕ) (x y : TwistedDcris (p := p) ρ k) : (x - y).val = x.val - y.val := rfl

variable [FiniteDimensional ℚ_[p] (BmaxFixed (p := p) Γ)]

instance (k : ℕ) : Module (BmaxFixed (p := p) Γ) (TwistedDcris (p := p) ρ k) where
  smul c x := ⟨((BmaxFixed.frobEquiv (p := p) (Γ := Γ) ^ k) c) • x.val⟩
  one_smul x := ext ρ (by change ((BmaxFixed.frobEquiv (p := p) (Γ := Γ) ^ k) 1) • x.val = x.val; simp)
  mul_smul a b x := ext ρ (by
    change ((BmaxFixed.frobEquiv (p := p) (Γ := Γ) ^ k) (a * b)) • x.val =
      ((BmaxFixed.frobEquiv (p := p) (Γ := Γ) ^ k) a) • (((BmaxFixed.frobEquiv (p := p) (Γ := Γ) ^ k) b) • x.val)
    rw [map_mul, mul_smul])
  smul_zero a := ext ρ (by
    change ((BmaxFixed.frobEquiv (p := p) (Γ := Γ) ^ k) a) • (0 : Dcris (p := p) ρ) = 0
    exact smul_zero _)
  smul_add a x y := ext ρ (by
    change ((BmaxFixed.frobEquiv (p := p) (Γ := Γ) ^ k) a) • (x.val + y.val) =
      ((BmaxFixed.frobEquiv (p := p) (Γ := Γ) ^ k) a) • x.val +
      ((BmaxFixed.frobEquiv (p := p) (Γ := Γ) ^ k) a) • y.val
    exact smul_add _ _ _)
  add_smul a b x := ext ρ (by
    change ((BmaxFixed.frobEquiv (p := p) (Γ := Γ) ^ k) (a + b)) • x.val =
      ((BmaxFixed.frobEquiv (p := p) (Γ := Γ) ^ k) a) • x.val +
      ((BmaxFixed.frobEquiv (p := p) (Γ := Γ) ^ k) b) • x.val
    rw [map_add, add_smul])
  zero_smul x := ext ρ (by
    change ((BmaxFixed.frobEquiv (p := p) (Γ := Γ) ^ k) 0) • x.val = 0
    rw [map_zero, zero_smul])

@[simp] lemma smul_val (k : ℕ) (c : BmaxFixed (p := p) Γ) (x : TwistedDcris (p := p) ρ k) :
    (c • x).val = ((BmaxFixed.frobEquiv (p := p) (Γ := Γ) ^ k) c) • x.val := rfl

instance (k : ℕ) : Module ℚ_[p] (TwistedDcris (p := p) ρ k) where
  smul q x := ⟨q • x.val⟩
  one_smul x := ext ρ (one_smul _ x.val)
  mul_smul a b x := ext ρ (mul_smul a b x.val)
  smul_zero a := ext ρ (smul_zero a)
  smul_add a x y := ext ρ (smul_add a x.val y.val)
  add_smul a b x := ext ρ (add_smul a b x.val)
  zero_smul x := ext ρ (zero_smul ℚ_[p] x.val)

omit [FiniteDimensional ℚ_[p] (BmaxFixed (p := p) Γ)] in
@[simp] lemma smul_qp_val (k : ℕ) (q : ℚ_[p]) (x : TwistedDcris (p := p) ρ k) :
    (q • x).val = q • x.val := rfl

instance (k : ℕ) : IsScalarTower ℚ_[p] (BmaxFixed (p := p) Γ) (TwistedDcris (p := p) ρ k) where
  smul_assoc q c x := ext ρ (by
    rw [smul_val, smul_qp_val, smul_val, map_smul, smul_assoc])

/-- The `k`-th twisted Frobenius on `TwistedDcris ρ k`: identical on elements to `Dcris.frob ρ`,
and still `BmaxFixed.frob`-semilinear because `σ` commutes with `σ ^ k`. -/
def frob (k : ℕ) :
    TwistedDcris (p := p) ρ k →ₛₗ[(BmaxFixed.frob (p := p) Γ).toRingHom] TwistedDcris (p := p) ρ k where
  toFun d := ⟨Dcris.frob (p := p) ρ d.val⟩
  map_add' d₁ d₂ := ext ρ (map_add (Dcris.frob (p := p) ρ) d₁.val d₂.val)
  map_smul' c d := ext ρ (by
    let σ := BmaxFixed.frobEquiv (p := p) (Γ := Γ)
    have hcomm : σ ((σ ^ k) c) = (σ ^ k) (σ c) := by
      have : σ * σ ^ k = σ ^ k * σ := (Commute.refl σ).pow_right k
      exact AlgEquiv.congr_fun this c
    change Dcris.frob (p := p) ρ ((σ ^ k) c • d.val) =
      (σ ^ k) (BmaxFixed.frob (p := p) Γ c) • Dcris.frob (p := p) ρ d.val
    rw [map_smulₛₗ]
    congr 1)

@[simp] lemma frob_val (k : ℕ) (d : TwistedDcris (p := p) ρ k) :
    (TwistedDcris.frob (p := p) ρ k d).val = Dcris.frob (p := p) ρ d.val := rfl

/-- The `i`-th Hodge filtration step of `TwistedDcris ρ k` (same underlying set as `Dcris.hodgeFil`). -/
def hodgeFil (k : ℕ) (i : ℕ) : Submodule (BmaxFixed (p := p) Γ) (TwistedDcris (p := p) ρ k) where
  carrier := { d : TwistedDcris (p := p) ρ k | d.val ∈ Dcris.hodgeFil (p := p) ρ (i : ℤ) }
  add_mem' hx hy := (Dcris.hodgeFil (p := p) ρ (i : ℤ)).add_mem hx hy
  zero_mem' := (Dcris.hodgeFil (p := p) ρ (i : ℤ)).zero_mem
  smul_mem' _ _ hd := (Dcris.hodgeFil (p := p) ρ (i : ℤ)).smul_mem _ hd

/-- Every `frob`-stable `K₀`-subspace `V` of `TwistedDcris ρ k` satisfies the `K₀`-level
weak admissibility inequality (by untwisting via `σ ^ (-k)` and applying Section 3). -/
theorem tH_le_tN_submodule
    (hcris : IsCrystalline (p := p) ρ)
    (hunram : O5ChartFree.IsUnramifiedBaseCF (p := p) Γ)
    (hfil_zero : Dcris.hodgeFil (p := p) ρ 0 = ⊤)
    (hfil_top : Dcris.hodgeFil (p := p) ρ ((p - 1 : ℕ) : ℤ) = ⊥)
    [FiniteDimensional ℚ_[p] (Dcris (p := p) ρ)]
    (k : ℕ) (V : Submodule (BmaxFixed (p := p) Γ) (TwistedDcris (p := p) ρ k))
    (hV_frob : ∀ v ∈ V, TwistedDcris.frob (p := p) ρ k v ∈ V)
    [FiniteDimensional (BmaxFixed (p := p) Γ) V]
    {r : ℕ} (b : Module.Basis (Fin r) (BmaxFixed (p := p) Γ) V) :
    let A : Matrix (Fin r) (Fin r) (BmaxFixed (p := p) Γ) :=
      fun i j => b.repr ⟨TwistedDcris.frob (p := p) ρ k (b j).1, hV_frob (b j).1 (b j).2⟩ i
    A.det ≠ 0 ∧
    ((Module.finrank ℚ_[p] (BmaxFixed (p := p) Γ) *
        ∑ i ∈ Finset.Ico 1 (p - 1),
          Module.finrank (BmaxFixed (p := p) Γ) ((TwistedDcris.hodgeFil (p := p) ρ k i).submoduleOf V) : ℕ) : ℤ) ≤
      Padic.valuation (Algebra.norm ℚ_[p] A.det) := by
  intro A
  let σ := BmaxFixed.frobEquiv (p := p) (Γ := Γ)
  -- Untwist `V` to a standard `K₀`-submodule `V₀` of `Dcris ρ`.
  let V₀ : Submodule (BmaxFixed (p := p) Γ) (Dcris (p := p) ρ) :=
    { carrier := { x : Dcris (p := p) ρ | (⟨x⟩ : TwistedDcris (p := p) ρ k) ∈ V }
      add_mem' := fun hx hy => V.add_mem hx hy
      zero_mem' := V.zero_mem
      smul_mem' := fun c {x} hx => by
        have h1 := V.smul_mem ((σ ^ k)⁻¹ c) hx
        have hinv : (σ ^ k) ((σ ^ k)⁻¹ c) = c := AlgEquiv.apply_symm_apply _ c
        change (⟨((σ ^ k) ((σ ^ k)⁻¹ c)) • x⟩ : TwistedDcris (p := p) ρ k) ∈ V at h1
        rwa [hinv] at h1 }
  have hV₀_frob : ∀ v ∈ V₀, Dcris.frob (p := p) ρ v ∈ V₀ := fun v hv => hV_frob ⟨v⟩ hv
  let D := Dcris.toFilteredPhiModule (p := p) ρ hfil_zero hfil_top
  let V₀Qp : Submodule ℚ_[p] D.Carrier := V₀.restrictScalars ℚ_[p]
  have hV₀Qp : Submodule.map D.frob V₀Qp ≤ V₀Qp := by
    rintro _ ⟨v, hv, rfl⟩; exact hV₀_frob v hv
  -- Apply Section 3 (`Dcris.tH_le_tN_of_K0_submodule`) to `V₀`.
  have hsec3 := Dcris.tH_le_tN_of_K0_submodule ρ hcris hunram hfil_zero hfil_top V₀ hV₀_frob
  -- Relate `(D.restrict V₀Qp hV₀Qp).tH` to `f * ∑ i ∈ Ico 1 (p-1), finrank K₀ (fil_k i ∩ V)`.
  have htH_eq : (D.restrict V₀Qp hV₀Qp).tH =
      Module.finrank ℚ_[p] (BmaxFixed (p := p) Γ) *
        ∑ i ∈ Finset.Ico 1 (p - 1),
          Module.finrank (BmaxFixed (p := p) Γ) ((TwistedDcris.hodgeFil (p := p) ρ k i).submoduleOf V) := by
    rw [FilteredPhiModule.tH,
      sum_mul_finrank_gr_eq_sum_finrank_fil (D.restrict V₀Qp hV₀Qp).fil
        (D.restrict V₀Qp hV₀Qp).fil_antitone (D.restrict V₀Qp hV₀Qp).fil_top,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    let eFil : ((D.restrict V₀Qp hV₀Qp).fil i) ≃ₗ[ℚ_[p]] ((TwistedDcris.hodgeFil (p := p) ρ k i).submoduleOf V) :=
      { toFun := fun x => ⟨⟨⟨x.1.1⟩, x.1.2⟩, x.2⟩
        invFun := fun y => ⟨⟨y.1.1.val, y.1.2⟩, y.2⟩
        left_inv := fun _ => rfl, right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    have : Module.Free (BmaxFixed (p := p) Γ) ((TwistedDcris.hodgeFil (p := p) ρ k i).submoduleOf V) :=
      Module.Free.of_basis (finBasisOfField (K := BmaxFixed (p := p) Γ)
        (M := (TwistedDcris.hodgeFil (p := p) ρ k i).submoduleOf V))
    rw [eFil.finrank_eq, ← Module.finrank_mul_finrank ℚ_[p] (BmaxFixed (p := p) Γ)
      ((TwistedDcris.hodgeFil (p := p) ρ k i).submoduleOf V)]
  -- Relate `(D.restrict V₀Qp hV₀Qp).frob` determinant to `det_semilinear_frob_eq` on `V`.
  let fV_semi : V →ₛₗ[(BmaxFixed.frob (p := p) Γ).toRingHom] V :=
    { toFun := fun v => ⟨TwistedDcris.frob (p := p) ρ k v.1, hV_frob v.1 v.2⟩
      map_add' := fun v₁ v₂ => Subtype.ext (map_add _ v₁.1 v₂.1)
      map_smul' := fun c v => Subtype.ext ((TwistedDcris.frob (p := p) ρ k).map_smul' c v.1) }
  let eV : (D.restrict V₀Qp hV₀Qp).Carrier ≃ₗ[ℚ_[p]] V :=
    { toFun := fun x => ⟨⟨x.1⟩, x.2⟩, invFun := fun y => ⟨y.1.val, y.2⟩,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl,
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let fVQp : V →ₗ[ℚ_[p]] V :=
    eV.toLinearMap.comp ((D.restrict V₀Qp hV₀Qp).frob.comp eV.symm.toLinearMap)
  have hdet_eq : LinearMap.det (D.restrict V₀Qp hV₀Qp).frob =
      (LinearMap.det (BmaxFixed.frob (p := p) Γ).toLinearMap) ^ r * Algebra.norm ℚ_[p] A.det := by
    have h1 : LinearMap.det fVQp =
        (LinearMap.det (BmaxFixed.frob (p := p) Γ).toLinearMap) ^ r * Algebra.norm ℚ_[p] A.det :=
      det_semilinear_frob_eq (p := p) (Γ := Γ) (V := V) b fV_semi fVQp (fun _ => rfl)
    rw [← h1]
    exact (LinearMap.det_conj (D.restrict V₀Qp hV₀Qp).frob eV).symm
  have hAdet_ne : A.det ≠ 0 := by
    have hdetD_ne : LinearMap.det D.frob ≠ 0 := Dcris.det_frobQp_ne_zero_of_isCrystalline ρ hcris hunram
    have hD_inj : Function.Injective D.frob := by
      rw [← LinearMap.ker_eq_bot]
      by_contra hne
      exact hdetD_ne (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hne)
    have hV_inj : Function.Injective (D.restrict V₀Qp hV₀Qp).frob := fun v₁ v₂ h =>
      Subtype.ext (hD_inj (congrArg Subtype.val h))
    have hdetV_ne : LinearMap.det (D.restrict V₀Qp hV₀Qp).frob ≠ 0 := by
      intro h0
      have hker := LinearMap.det_eq_zero_iff_ker_ne_bot.mp h0
      obtain ⟨v, hv_ker, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
      exact hv_ne (hV_inj (hv_ker.trans (map_zero _).symm))
    rw [hdet_eq] at hdetV_ne
    intro h0
    rw [h0, Algebra.norm_zero, mul_zero] at hdetV_ne
    exact hdetV_ne rfl
  have hnorm_ne : Algebra.norm ℚ_[p] A.det ≠ 0 := fun h0 =>
    hAdet_ne (Algebra.norm_eq_zero_iff.mp h0)
  have htN_eq : (D.restrict V₀Qp hV₀Qp).tN = Padic.valuation (Algebra.norm ℚ_[p] A.det) := by
    rw [FilteredPhiModule.tN, hdet_eq,
      Padic.valuation_mul (pow_ne_zero r (BmaxFixed.det_frob_ne_zero (p := p) (Γ := Γ))) hnorm_ne,
      Padic.valuation_pow _ _, BmaxFixed.padic_val_det_frob_eq_zero, mul_zero, zero_add]
  refine ⟨hAdet_ne, ?_⟩
  rw [← htH_eq, ← htN_eq]
  exact hsec3

end TwistedDcris

set_option maxHeartbeats 800000 in
/-- **Product Induction**: For any `m : ℕ` and any `frob`-stable `K₀`-subspace `E` of
`∀ k : Fin m, TwistedDcris ρ k.1`, `f * ∑_{i=1}^{p-2} dim_{K₀} (E ∩ Fil^i) ≤ v_p(N_{K₀/ℚ_p}(det A_E))`. -/
theorem TwistedDcris.tH_le_tN_pi_submodule
    (ρ : Representation ℤ_[p] Γ T) (hcris : IsCrystalline (p := p) ρ)
    (hunram : O5ChartFree.IsUnramifiedBaseCF (p := p) Γ)
    (hfil_zero : Dcris.hodgeFil (p := p) ρ 0 = ⊤)
    (hfil_top : Dcris.hodgeFil (p := p) ρ ((p - 1 : ℕ) : ℤ) = ⊥)
    [FiniteDimensional ℚ_[p] (Dcris (p := p) ρ)]
    [FiniteDimensional ℚ_[p] (BmaxFixed (p := p) Γ)] :
    ∀ (m : ℕ)
      (E : Submodule (BmaxFixed (p := p) Γ) (∀ k : Fin m, TwistedDcris (p := p) ρ k.1))
      (hE_frob : ∀ x ∈ E, (fun k : Fin m => TwistedDcris.frob (p := p) ρ k.1 (x k)) ∈ E)
      {r : ℕ} (b : Module.Basis (Fin r) (BmaxFixed (p := p) Γ) E),
      let frobE : E →ₛₗ[(BmaxFixed.frob (p := p) Γ).toRingHom] E :=
        { toFun := fun x => ⟨fun k => TwistedDcris.frob (p := p) ρ k.1 (x.1 k), hE_frob x.1 x.2⟩
          map_add' := fun _ _ => Subtype.ext (funext fun _ => map_add _ _ _)
          map_smul' := fun c x => Subtype.ext (funext fun k => (TwistedDcris.frob (p := p) ρ k.1).map_smul' c (x.1 k)) }
      let A : Matrix (Fin r) (Fin r) (BmaxFixed (p := p) Γ) := fun i j => b.repr (frobE (b j)) i
      let filE : ℕ → Submodule (BmaxFixed (p := p) Γ) E := fun i =>
        { carrier := { x : E | ∀ k : Fin m, x.1 k ∈ TwistedDcris.hodgeFil (p := p) ρ k.1 i }
          add_mem' := fun hx hy k => Submodule.add_mem _ (hx k) (hy k)
          zero_mem' := fun _ => Submodule.zero_mem _
          smul_mem' := fun c _ hx k => Submodule.smul_mem _ c (hx k) }
      A.det ≠ 0 ∧
      ((Module.finrank ℚ_[p] (BmaxFixed (p := p) Γ) *
          ∑ i ∈ Finset.Ico 1 (p - 1), Module.finrank (BmaxFixed (p := p) Γ) (filE i) : ℕ) : ℤ) ≤
        Padic.valuation (Algebra.norm ℚ_[p] A.det) := by
  have : FiniteDimensional (BmaxFixed (p := p) Γ) (Dcris (p := p) ρ) :=
    Module.Finite.of_restrictScalars_finite ℚ_[p] (BmaxFixed (p := p) Γ) (Dcris (p := p) ρ)
  have hfd_twist : ∀ k : ℕ, FiniteDimensional (BmaxFixed (p := p) Γ) (TwistedDcris (p := p) ρ k) := fun k => by
    have : FiniteDimensional ℚ_[p] (TwistedDcris (p := p) ρ k) :=
      Module.Finite.equiv
        ({ toFun := fun x => ⟨x⟩, invFun := fun y => y.val,
           left_inv := fun _ => rfl, right_inv := fun _ => rfl,
           map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } :
          Dcris (p := p) ρ ≃ₗ[ℚ_[p]] TwistedDcris (p := p) ρ k)
    exact Module.Finite.of_restrictScalars_finite ℚ_[p] (BmaxFixed (p := p) Γ) (TwistedDcris (p := p) ρ k)
  intro m
  induction m with
  | zero =>
    intro E hE_frob r b frobE A filE
    have hsub : Subsingleton E := ⟨fun x y => Subtype.ext (funext fun k => Fin.elim0 k)⟩
    have hr0 : r = 0 := by
      have h1 := Module.finrank_eq_card_basis b
      rw [Module.finrank_zero_of_subsingleton, Fintype.card_fin] at h1
      exact h1.symm
    subst hr0
    have hdet1 : A.det = 1 := Matrix.det_isEmpty
    refine ⟨by rw [hdet1]; exact one_ne_zero, ?_⟩
    rw [hdet1, map_one, Padic.valuation_one]
    have hsum0 : ∑ i ∈ Finset.Ico 1 (p - 1), Module.finrank (BmaxFixed (p := p) Γ) (filE i) = 0 :=
      Finset.sum_eq_zero fun i _ => Module.finrank_zero_of_subsingleton
    rw [hsum0, mul_zero]
    exact le_refl 0
  | succ m ih =>
    intro E hE_frob r b frobE A filE
    have hfd_pi : FiniteDimensional (BmaxFixed (p := p) Γ) (∀ k : Fin (m + 1), TwistedDcris (p := p) ρ k.1) :=
      inferInstance
    have hfd_E : FiniteDimensional (BmaxFixed (p := p) Γ) E := Module.Finite.of_basis b
    -- Project `E` onto the last coordinate `Fin.last m`.
    let π : E →ₗ[BmaxFixed (p := p) Γ] TwistedDcris (p := p) ρ m :=
      { toFun := fun x => x.1 (Fin.last m)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let E₂ : Submodule (BmaxFixed (p := p) Γ) (TwistedDcris (p := p) ρ m) := LinearMap.range π
    have hE₂_frob : ∀ v ∈ E₂, TwistedDcris.frob (p := p) ρ m v ∈ E₂ := by
      rintro _ ⟨x, rfl⟩
      exact ⟨frobE x, rfl⟩
    -- Kernel `E₁ = ker π` embeds into `∀ k : Fin m, TwistedDcris ρ k.1` via `Fin.castSucc`.
    let initMap : E →ₗ[BmaxFixed (p := p) Γ] (∀ k : Fin m, TwistedDcris (p := p) ρ k.1) :=
      { toFun := fun x k => x.1 k.castSucc
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let E₁ : Submodule (BmaxFixed (p := p) Γ) (∀ k : Fin m, TwistedDcris (p := p) ρ k.1) :=
      Submodule.map initMap (LinearMap.ker π)
    have hE₁_frob : ∀ y ∈ E₁, (fun k : Fin m => TwistedDcris.frob (p := p) ρ k.1 (y k)) ∈ E₁ := by
      rintro _ ⟨x, hx_ker, rfl⟩
      refine ⟨frobE x, ?_, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker] at hx_ker ⊢
      change TwistedDcris.frob (p := p) ρ m (π x) = 0
      rw [hx_ker, map_zero]
    -- `eKer : LinearMap.ker π ≃ₗ[K₀] E₁`.
    have hker_inj : ∀ x ∈ LinearMap.ker π, initMap x = 0 → x = 0 := by
      intro x hx_ker hinit
      apply Subtype.ext
      funext k
      refine Fin.lastCases ?_ (fun j => ?_) k
      · exact hx_ker
      · exact congrFun hinit j
    let eKer : LinearMap.ker π ≃ₗ[BmaxFixed (p := p) Γ] E₁ :=
      LinearEquiv.ofBijective
        { toFun := fun x => ⟨initMap x.1, ⟨x.1, x.2, rfl⟩⟩
          map_add' := fun _ _ => Subtype.ext (map_add initMap _ _)
          map_smul' := fun _ _ => Subtype.ext (map_smul initMap _ _) }
        ⟨fun x₁ x₂ h => Subtype.ext (sub_eq_zero.mp (hker_inj (x₁.1 - x₂.1)
            (Submodule.sub_mem _ x₁.2 x₂.2) (by rw [map_sub, sub_eq_zero]; exact congrArg Subtype.val h))),
         fun y => by rcases y.2 with ⟨x, hx, hxy⟩; exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩
    have hfd_ker : FiniteDimensional (BmaxFixed (p := p) Γ) (LinearMap.ker π) := inferInstance
    have hfd_E₁ : FiniteDimensional (BmaxFixed (p := p) Γ) E₁ := Module.Finite.equiv eKer
    have hfd_E₂ : FiniteDimensional (BmaxFixed (p := p) Γ) E₂ := inferInstance
    let r₁ := Module.finrank (BmaxFixed (p := p) Γ) E₁
    let r₂ := Module.finrank (BmaxFixed (p := p) Γ) E₂
    let b₁ : Module.Basis (Fin r₁) (BmaxFixed (p := p) Γ) E₁ := finBasisOfField
    let b₂ : Module.Basis (Fin r₂) (BmaxFixed (p := p) Γ) E₂ := finBasisOfField
    -- Apply IH to `(E₁, b₁)` and Section 4's `TwistedDcris.tH_le_tN_submodule` to `(E₂, b₂)`.
    obtain ⟨hdet₁_ne, hle₁⟩ := ih E₁ hE₁_frob b₁
    obtain ⟨hdet₂_ne, hle₂⟩ := TwistedDcris.tH_le_tN_submodule ρ hcris hunram hfil_zero hfil_top m E₂ hE₂_frob b₂
    -- Build a combined basis `bComb` of `E` from `b₁` (in `ker π`) and lifts of `b₂`.
    have hlift : ∀ j : Fin r₂, ∃ x : E, π x = (b₂ j).1 := fun j => (b₂ j).2
    choose s hs using hlift
    let bSum : Fin r₁ ⊕ Fin r₂ → E := Sum.elim (fun j => (eKer.symm (b₁ j)).1) s
    have hbSum_li : LinearIndependent (BmaxFixed (p := p) Γ) bSum := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hpi := congrArg π hc
      rw [map_sum, map_zero, Fintype.sum_sum_type] at hpi
      simp only [bSum, Sum.elim_inl, Sum.elim_inr] at hpi
      have hleft0 : ∑ j : Fin r₁, π (c (Sum.inl j) • (eKer.symm (b₁ j)).1) = 0 :=
        Finset.sum_eq_zero fun j _ => by rw [map_smul, (eKer.symm (b₁ j)).2, smul_zero]
      rw [hleft0, zero_add] at hpi
      have hright : ∑ j : Fin r₂, c (Sum.inr j) • b₂ j = 0 := by
        apply Subtype.ext
        rw [AddSubmonoidClass.coe_finsetSum, ZeroMemClass.coe_zero]
        simpa only [SetLike.val_smul, map_smul, hs] using hpi
      have hc2 : ∀ j : Fin r₂, c (Sum.inr j) = 0 :=
        Fintype.linearIndependent_iff.mp b₂.linearIndependent (fun j => c (Sum.inr j)) hright
      rw [Fintype.sum_sum_type] at hc
      simp only [bSum, Sum.elim_inl, Sum.elim_inr] at hc
      have hright0 : ∑ j : Fin r₂, c (Sum.inr j) • s j = 0 :=
        Finset.sum_eq_zero fun j _ => by rw [hc2 j, zero_smul]
      rw [hright0, add_zero] at hc
      have hleft : ∑ j : Fin r₁, c (Sum.inl j) • b₁ j = 0 := by
        apply eKer.symm.injective
        rw [map_sum, map_zero]
        apply Subtype.ext
        rw [AddSubmonoidClass.coe_finsetSum, ZeroMemClass.coe_zero]
        simpa only [SetLike.val_smul, map_smul] using hc
      have hc1 : ∀ j : Fin r₁, c (Sum.inl j) = 0 :=
        Fintype.linearIndependent_iff.mp b₁.linearIndependent (fun j => c (Sum.inl j)) hleft
      intro idx
      cases idx with
      | inl j => exact hc1 j
      | inr j => exact hc2 j
    have hrank_add : r₁ + r₂ = r := by
      have h1 := LinearMap.finrank_range_add_finrank_ker π
      have h2 : Module.finrank (BmaxFixed (p := p) Γ) (LinearMap.ker π) = r₁ := eKer.finrank_eq
      have h3 : Module.finrank (BmaxFixed (p := p) Γ) E = r := by
        rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
      change r₂ + Module.finrank (BmaxFixed (p := p) Γ) (LinearMap.ker π) =
        Module.finrank (BmaxFixed (p := p) Γ) E at h1
      omega
    have hbSum_span : ⊤ ≤ Submodule.span (BmaxFixed (p := p) Γ) (Set.range bSum) := by
      have hcard : Fintype.card (Fin r₁ ⊕ Fin r₂) = Module.finrank (BmaxFixed (p := p) Γ) E := by
        rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, hrank_add,
          Module.finrank_eq_card_basis b, Fintype.card_fin]
      exact (Submodule.eq_top_of_finrank_eq ((finrank_span_eq_card hbSum_li).trans hcard)).ge
    let bComb : Module.Basis (Fin r₁ ⊕ Fin r₂) (BmaxFixed (p := p) Γ) E :=
      Module.Basis.mk hbSum_li hbSum_span
    have hbComb_inl : ∀ j : Fin r₁, bComb (Sum.inl j) = (eKer.symm (b₁ j)).1 := fun j => by
      simp [bComb, bSum]
    have hbComb_inr : ∀ j : Fin r₂, bComb (Sum.inr j) = s j := fun j => by
      simp [bComb, bSum]
    -- Matrix `A_comb` of `frobE` in `bComb` is block upper-triangular with diagonal blocks `A₁, A₂`.
    let Acomb : Matrix (Fin r₁ ⊕ Fin r₂) (Fin r₁ ⊕ Fin r₂) (BmaxFixed (p := p) Γ) :=
      fun i j => bComb.repr (frobE (bComb j)) i
    let frobE₁ : E₁ →ₛₗ[(BmaxFixed.frob (p := p) Γ).toRingHom] E₁ :=
      { toFun := fun x => ⟨fun k => TwistedDcris.frob (p := p) ρ k.1 (x.1 k), hE₁_frob x.1 x.2⟩
        map_add' := fun _ _ => Subtype.ext (funext fun _ => map_add _ _ _)
        map_smul' := fun c x => Subtype.ext (funext fun k => (TwistedDcris.frob (p := p) ρ k.1).map_smul' c (x.1 k)) }
    let A₁ : Matrix (Fin r₁) (Fin r₁) (BmaxFixed (p := p) Γ) := fun i j => b₁.repr (frobE₁ (b₁ j)) i
    let A₂ : Matrix (Fin r₂) (Fin r₂) (BmaxFixed (p := p) Γ) :=
      fun i j => b₂.repr ⟨TwistedDcris.frob (p := p) ρ m (b₂ j).1, hE₂_frob (b₂ j).1 (b₂ j).2⟩ i
    have hAcomb_bl : ∀ (i : Fin r₂) (j : Fin r₁), Acomb (Sum.inr i) (Sum.inl j) = 0 := by
      intro i j
      have hf_ker : π (frobE (bComb (Sum.inl j))) = 0 := by
        rw [hbComb_inl j]
        change TwistedDcris.frob (p := p) ρ m (π (eKer.symm (b₁ j)).1) = 0
        rw [(eKer.symm (b₁ j)).2, map_zero]
      have hrepr := (bComb.sum_repr (frobE (bComb (Sum.inl j)))).symm
      have hpi := congrArg π hrepr
      rw [hf_ker, map_sum, Fintype.sum_sum_type] at hpi
      have hleft0 : ∑ l : Fin r₁, π (Acomb (Sum.inl l) (Sum.inl j) • bComb (Sum.inl l)) = 0 :=
        Finset.sum_eq_zero fun l _ => by
          rw [map_smul, hbComb_inl l, (eKer.symm (b₁ l)).2, smul_zero]
      rw [hleft0, zero_add] at hpi
      have hright : ∑ l : Fin r₂, Acomb (Sum.inr l) (Sum.inl j) • b₂ l = 0 := by
        apply Subtype.ext
        rw [AddSubmonoidClass.coe_finsetSum, ZeroMemClass.coe_zero]
        have hsum_eq : ∑ l : Fin r₂, (Acomb (Sum.inr l) (Sum.inl j) • b₂ l : E₂).1 =
            ∑ l : Fin r₂, π (Acomb (Sum.inr l) (Sum.inl j) • bComb (Sum.inr l)) := by
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [SetLike.val_smul, map_smul, hbComb_inr l, hs l]
        rw [hsum_eq, ← hpi]
      exact Fintype.linearIndependent_iff.mp b₂.linearIndependent _ hright i
    have hAcomb_tl : ∀ (i j : Fin r₁), Acomb (Sum.inl i) (Sum.inl j) = A₁ i j := by
      intro i j
      have hrepr := (bComb.sum_repr (frobE (bComb (Sum.inl j)))).symm
      rw [Fintype.sum_sum_type] at hrepr
      have hr0 : ∑ l : Fin r₂, Acomb (Sum.inr l) (Sum.inl j) • bComb (Sum.inr l) = 0 :=
        Finset.sum_eq_zero fun l _ => by rw [hAcomb_bl l j, zero_smul]
      rw [hr0, add_zero] at hrepr
      have hek : ∀ l : Fin r₁, (bComb (Sum.inl l)).1 = fun k : Fin (m + 1) => ((eKer.symm (b₁ l)).1).1 k :=
        fun l => by rw [hbComb_inl l]
      have hek_cast : ∀ (l : Fin r₁) (k : Fin m), (bComb (Sum.inl l)).1 k.castSucc = (b₁ l).1 k := fun l k => by
        rw [hbComb_inl l]
        have h1 : initMap (eKer.symm (b₁ l)).1 = (b₁ l).1 :=
          congrArg Subtype.val (eKer.apply_symm_apply (b₁ l))
        exact congrFun h1 k
      have hinit : frobE₁ (b₁ j) = ∑ l : Fin r₁, Acomb (Sum.inl l) (Sum.inl j) • b₁ l := by
        apply Subtype.ext
        funext k
        have hk := congrArg (fun x : E => x.1 k.castSucc) hrepr
        have hfk : (frobE (bComb (Sum.inl j))).1 k.castSucc = (frobE₁ (b₁ j)).1 k := by
          change TwistedDcris.frob (p := p) ρ k.1 ((bComb (Sum.inl j)).1 k.castSucc) =
            TwistedDcris.frob (p := p) ρ k.1 ((b₁ j).1 k)
          rw [hek_cast j k]
        rw [hfk] at hk
        have hsum_lhs : (∑ l : Fin r₁, Acomb (Sum.inl l) (Sum.inl j) • bComb (Sum.inl l) : E).1 k.castSucc =
            ∑ l : Fin r₁, Acomb (Sum.inl l) (Sum.inl j) • (b₁ l).1 k := by
          rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [SetLike.val_smul, Pi.smul_apply, hek_cast l k]
        have hsum_rhs : (∑ l : Fin r₁, Acomb (Sum.inl l) (Sum.inl j) • b₁ l : E₁).1 k =
            ∑ l : Fin r₁, Acomb (Sum.inl l) (Sum.inl j) • (b₁ l).1 k := by
          rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
          rfl
        rw [hsum_rhs, ← hsum_lhs]
        exact hk
      have hi := congrArg (fun x => b₁.repr x i) hinit
      rw [basis_repr_sum_smul] at hi
      exact hi.symm
    have hAcomb_br : ∀ (i j : Fin r₂), Acomb (Sum.inr i) (Sum.inr j) = A₂ i j := by
      intro i j
      have hrepr := (bComb.sum_repr (frobE (bComb (Sum.inr j)))).symm
      have hpi := congrArg π hrepr
      rw [map_sum, Fintype.sum_sum_type] at hpi
      have hl0 : ∑ l : Fin r₁, π (Acomb (Sum.inl l) (Sum.inr j) • bComb (Sum.inl l)) = 0 :=
        Finset.sum_eq_zero fun l _ => by
          rw [map_smul, hbComb_inl l, (eKer.symm (b₁ l)).2, smul_zero]
      rw [hl0, zero_add] at hpi
      have h2 : (⟨TwistedDcris.frob (p := p) ρ m (b₂ j).1, hE₂_frob (b₂ j).1 (b₂ j).2⟩ : E₂) =
          ∑ l : Fin r₂, Acomb (Sum.inr l) (Sum.inr j) • b₂ l := by
        apply Subtype.ext
        rw [AddSubmonoidClass.coe_finsetSum]
        have hpi_lhs : π (frobE (bComb (Sum.inr j))) = TwistedDcris.frob (p := p) ρ m (b₂ j).1 := by
          rw [hbComb_inr j]
          change TwistedDcris.frob (p := p) ρ m (π (s j)) = _
          rw [hs j]
        rw [hpi_lhs] at hpi
        have hsum_eq : ∑ l : Fin r₂, (Acomb (Sum.inr l) (Sum.inr j) • b₂ l : E₂).1 =
            ∑ l : Fin r₂, π (Acomb (Sum.inr l) (Sum.inr j) • bComb (Sum.inr l)) := by
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [SetLike.val_smul, map_smul, hbComb_inr l, hs l]
        rw [hsum_eq]
        exact hpi
      have hi := congrArg (fun x => b₂.repr x i) h2
      rw [basis_repr_sum_smul] at hi
      exact hi.symm
    -- Hence `Acomb.det = A₁.det * A₂.det` by `Matrix.det_fromBlocks_zero₂₁`.
    have hdet_comb : Acomb.det = A₁.det * A₂.det := by
      have hblk : Acomb = Matrix.fromBlocks A₁ (fun i j => Acomb (Sum.inl i) (Sum.inr j))
          (0 : Matrix (Fin r₂) (Fin r₁) (BmaxFixed (p := p) Γ)) A₂ := by
        funext i j
        cases i with
        | inl i =>
          cases j with
          | inl j => exact hAcomb_tl i j
          | inr j => rfl
        | inr i =>
          cases j with
          | inl j => exact hAcomb_bl i j
          | inr j => exact hAcomb_br i j
      rw [hblk]
      exact Matrix.det_fromBlocks_zero₂₁ A₁ (fun i j => Acomb (Sum.inl i) (Sum.inr j)) A₂
    -- Relate `A.det` and `Acomb.det` via change-of-basis matrix `P` (`A = P⁻¹ * Acomb * σ(P)`):
    -- `Norm(A.det) = Norm(Acomb.det)` because `Norm(σ(det P)) = Norm(det P)`.
    let eIdx : Fin r ≃ Fin r₁ ⊕ Fin r₂ := (finCongr hrank_add.symm).trans finSumFinEquiv.symm
    let bComb' : Module.Basis (Fin r) (BmaxFixed (p := p) Γ) E := bComb.reindex eIdx.symm
    let Acomb' : Matrix (Fin r) (Fin r) (BmaxFixed (p := p) Γ) := fun i j => bComb'.repr (frobE (bComb' j)) i
    have hdet_Acomb' : Acomb'.det = Acomb.det := by
      have hsub : Acomb' = Acomb.submatrix eIdx eIdx := by
        funext i j
        change (bComb.reindex eIdx.symm).repr (frobE ((bComb.reindex eIdx.symm) j)) i =
          bComb.repr (frobE (bComb (eIdx j))) (eIdx i)
        rw [Module.Basis.reindex_apply, Module.Basis.repr_reindex_apply, Equiv.symm_symm]
      rw [hsub, Matrix.det_submatrix_equiv_self]
    let P : Matrix (Fin r) (Fin r) (BmaxFixed (p := p) Γ) := LinearMap.toMatrix b bComb' LinearMap.id
    have hP_unit : IsUnit P := isUnit_iff_exists_inv.mpr ⟨LinearMap.toMatrix bComb' b LinearMap.id, by
      rw [← LinearMap.toMatrix_comp, LinearMap.comp_id, LinearMap.toMatrix_id]⟩
    have hP_conj : P * A = Acomb' * P.map (BmaxFixed.frob (p := p) Γ) := by
      funext i j
      simp only [Matrix.mul_apply, Matrix.map_apply]
      -- Compute `bComb'.repr (frobE (b j)) i` in two ways.
      have h1 : bComb'.repr (frobE (b j)) i = ∑ k : Fin r, P i k * A k j := by
        conv_lhs => rw [← b.sum_repr (frobE (b j))]
        rw [map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
        change (bComb'.repr (b k)) i * A k j = P i k * A k j
        rw [show P i k = (bComb'.repr (b k)) i from LinearMap.toMatrix_apply b bComb' LinearMap.id i k]
      have h2 : bComb'.repr (frobE (b j)) i =
          ∑ k : Fin r, Acomb' i k * BmaxFixed.frob (p := p) Γ (P k j) := by
        conv_lhs => rw [← bComb'.sum_repr (b j)]
        rw [map_sum, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_smulₛₗ, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
        change Acomb' i k * BmaxFixed.frob (p := p) Γ ((bComb'.repr (b j)) k) =
          Acomb' i k * BmaxFixed.frob (p := p) Γ (P k j)
        rw [show P k j = (bComb'.repr (b j)) k from LinearMap.toMatrix_apply b bComb' LinearMap.id k j]
      exact h1.symm.trans h2
    have hnorm_A_eq : Algebra.norm ℚ_[p] A.det = Algebra.norm ℚ_[p] A₁.det * Algebra.norm ℚ_[p] A₂.det := by
      have hdet_mul := congrArg Matrix.det hP_conj
      rw [Matrix.det_mul, Matrix.det_mul] at hdet_mul
      have hmap_det : (P.map (BmaxFixed.frob (p := p) Γ)).det = BmaxFixed.frob (p := p) Γ P.det := by
        change (((BmaxFixed.frob (p := p) Γ).toRingHom).mapMatrix P).det = _
        exact (RingHom.map_det _ P).symm
      rw [hmap_det, hdet_Acomb', hdet_comb] at hdet_mul
      have hnorm_eq := congrArg (Algebra.norm ℚ_[p]) hdet_mul
      rw [map_mul, map_mul, map_mul] at hnorm_eq
      have hnorm_frob : Algebra.norm ℚ_[p] (BmaxFixed.frob (p := p) Γ P.det) =
          Algebra.norm ℚ_[p] P.det := bmaxFixed_norm_frob P.det
      rw [hnorm_frob] at hnorm_eq
      have hnormP_ne : Algebra.norm ℚ_[p] P.det ≠ 0 :=
        bmaxFixed_norm_ne_zero ((Matrix.isUnit_iff_isUnit_det P).mp hP_unit).ne_zero
      exact mul_left_cancel₀ hnormP_ne (hnorm_eq.trans (mul_comm _ _))
    have hAdet_ne : A.det ≠ 0 := by
      intro h0
      rw [h0, Algebra.norm_zero] at hnorm_A_eq
      exact mul_ne_zero (bmaxFixed_norm_ne_zero hdet₁_ne) (bmaxFixed_norm_ne_zero hdet₂_ne) hnorm_A_eq.symm
    -- Filtration inequality: `dim(filE i) ≤ dim(filE₁ i) + dim(filE₂ i)` for every `i`.
    let filE₁ : ℕ → Submodule (BmaxFixed (p := p) Γ) E₁ := fun i =>
      { carrier := { x : E₁ | ∀ k : Fin m, x.1 k ∈ TwistedDcris.hodgeFil (p := p) ρ k.1 i }
        add_mem' := fun hx hy k => Submodule.add_mem _ (hx k) (hy k)
        zero_mem' := fun _ => Submodule.zero_mem _
        smul_mem' := fun c _ hx k => Submodule.smul_mem _ c (hx k) }
    have hfil_le : ∀ i : ℕ,
        Module.finrank (BmaxFixed (p := p) Γ) (filE i) ≤
          Module.finrank (BmaxFixed (p := p) Γ) (filE₁ i) +
          Module.finrank (BmaxFixed (p := p) Γ) ((TwistedDcris.hodgeFil (p := p) ρ m i).submoduleOf E₂) := by
      intro i
      let Fi : Submodule (BmaxFixed (p := p) Γ) (∀ k : Fin (m + 1), TwistedDcris (p := p) ρ k.1) :=
        (filE i).map E.subtype
      have hFi_eq : Module.finrank (BmaxFixed (p := p) Γ) Fi =
          Module.finrank (BmaxFixed (p := p) Γ) (filE i) :=
        (Submodule.equivMapOfInjective E.subtype Subtype.val_injective (filE i)).symm.finrank_eq
      let πi : Fi →ₗ[BmaxFixed (p := p) Γ] TwistedDcris (p := p) ρ m :=
        { toFun := fun x => x.1 (Fin.last m)
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have hadd := LinearMap.finrank_range_add_finrank_ker πi
      have hker_le : Module.finrank (BmaxFixed (p := p) Γ) (LinearMap.ker πi) ≤
          Module.finrank (BmaxFixed (p := p) Γ) (filE₁ i) := by
        let fKer : LinearMap.ker πi →ₗ[BmaxFixed (p := p) Γ] filE₁ i :=
          { toFun := fun x =>
              have hxE : x.1.1 ∈ E := by rcases x.1.2 with ⟨y, _, hyx⟩; rw [← hyx]; exact y.2
              have hxF : ∀ k : Fin (m + 1), x.1.1 k ∈ TwistedDcris.hodgeFil (p := p) ρ k.1 i := by
                rcases x.1.2 with ⟨y, hy, hyx⟩; rw [← hyx]; exact hy
              ⟨eKer ⟨⟨x.1.1, hxE⟩, x.2⟩, fun k => hxF k.castSucc⟩
            map_add' := fun _ _ => Subtype.ext (Subtype.ext (funext fun _ => rfl))
            map_smul' := fun _ _ => Subtype.ext (Subtype.ext (funext fun _ => rfl)) }
        have hfKer_inj : Function.Injective fKer := fun x₁ x₂ h => by
          have h1 : eKer ⟨⟨x₁.1.1, by rcases x₁.1.2 with ⟨y, _, hyx⟩; rw [← hyx]; exact y.2⟩, x₁.2⟩ =
              eKer ⟨⟨x₂.1.1, by rcases x₂.1.2 with ⟨y, _, hyx⟩; rw [← hyx]; exact y.2⟩, x₂.2⟩ :=
            congrArg (fun u : filE₁ i => u.1) h
          exact Subtype.ext (Subtype.ext (congrArg (fun z : LinearMap.ker π => z.1.1) (eKer.injective h1)))
        exact LinearMap.finrank_le_finrank_of_injective hfKer_inj
      have hrange_le : Module.finrank (BmaxFixed (p := p) Γ) (LinearMap.range πi) ≤
          Module.finrank (BmaxFixed (p := p) Γ) ((TwistedDcris.hodgeFil (p := p) ρ m i).submoduleOf E₂) := by
        let fRan : LinearMap.range πi →ₗ[BmaxFixed (p := p) Γ]
            ((TwistedDcris.hodgeFil (p := p) ρ m i).submoduleOf E₂) :=
          { toFun := fun y =>
              ⟨⟨y.1, by
                rcases y.2 with ⟨x, hxy⟩
                rcases x.2 with ⟨z, _, hzx⟩
                exact ⟨z, by rw [← hxy]; change z.1 (Fin.last m) = x.1 (Fin.last m); rw [← hzx]; rfl⟩⟩, by
                show y.1 ∈ TwistedDcris.hodgeFil (p := p) ρ m i
                rcases y.2 with ⟨x, hxy⟩
                rcases x.2 with ⟨z, hz, hzx⟩
                rw [← hxy]; change x.1 (Fin.last m) ∈ TwistedDcris.hodgeFil (p := p) ρ m i
                rw [← hzx]; exact hz (Fin.last m)⟩
            map_add' := fun _ _ => Subtype.ext (Subtype.ext rfl)
            map_smul' := fun _ _ => Subtype.ext (Subtype.ext rfl) }
        have hfRan_inj : Function.Injective fRan := fun y₁ y₂ h =>
          Subtype.ext (congrArg (fun z => z.1.1) h)
        exact LinearMap.finrank_le_finrank_of_injective hfRan_inj
      omega
    refine ⟨hAdet_ne, ?_⟩
    have hnorm₁_ne : Algebra.norm ℚ_[p] A₁.det ≠ 0 := bmaxFixed_norm_ne_zero hdet₁_ne
    have hnorm₂_ne : Algebra.norm ℚ_[p] A₂.det ≠ 0 := bmaxFixed_norm_ne_zero hdet₂_ne
    rw [hnorm_A_eq, Padic.valuation_mul hnorm₁_ne hnorm₂_ne]
    have hsum_le : ∑ i ∈ Finset.Ico 1 (p - 1), Module.finrank (BmaxFixed (p := p) Γ) (filE i) ≤
        (∑ i ∈ Finset.Ico 1 (p - 1), Module.finrank (BmaxFixed (p := p) Γ) (filE₁ i)) +
        ∑ i ∈ Finset.Ico 1 (p - 1),
          Module.finrank (BmaxFixed (p := p) Γ) ((TwistedDcris.hodgeFil (p := p) ρ m i).submoduleOf E₂) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ => hfil_le i
    have hmul_le : Module.finrank ℚ_[p] (BmaxFixed (p := p) Γ) *
        ∑ i ∈ Finset.Ico 1 (p - 1), Module.finrank (BmaxFixed (p := p) Γ) (filE i) ≤
        Module.finrank ℚ_[p] (BmaxFixed (p := p) Γ) *
          (∑ i ∈ Finset.Ico 1 (p - 1), Module.finrank (BmaxFixed (p := p) Γ) (filE₁ i)) +
        Module.finrank ℚ_[p] (BmaxFixed (p := p) Γ) *
          ∑ i ∈ Finset.Ico 1 (p - 1),
            Module.finrank (BmaxFixed (p := p) Γ) ((TwistedDcris.hodgeFil (p := p) ρ m i).submoduleOf E₂) := by
      rw [← mul_add]
      exact Nat.mul_le_mul_left _ hsum_le
    have hle₁' : ((Module.finrank ℚ_[p] (BmaxFixed (p := p) Γ) *
        ∑ i ∈ Finset.Ico 1 (p - 1), Module.finrank (BmaxFixed (p := p) Γ) (filE₁ i) : ℕ) : ℤ) ≤
        Padic.valuation (Algebra.norm ℚ_[p] A₁.det) := hle₁
    have hle₂' : ((Module.finrank ℚ_[p] (BmaxFixed (p := p) Γ) *
        ∑ i ∈ Finset.Ico 1 (p - 1),
          Module.finrank (BmaxFixed (p := p) Γ) ((TwistedDcris.hodgeFil (p := p) ρ m i).submoduleOf E₂) : ℕ) : ℤ) ≤
        Padic.valuation (Algebra.norm ℚ_[p] A₂.det) := hle₂
    have hmul_le' : ((Module.finrank ℚ_[p] (BmaxFixed (p := p) Γ) *
        ∑ i ∈ Finset.Ico 1 (p - 1), Module.finrank (BmaxFixed (p := p) Γ) (filE i) : ℕ) : ℤ) ≤
        ((Module.finrank ℚ_[p] (BmaxFixed (p := p) Γ) *
          ∑ i ∈ Finset.Ico 1 (p - 1), Module.finrank (BmaxFixed (p := p) Γ) (filE₁ i) : ℕ) : ℤ) +
        ((Module.finrank ℚ_[p] (BmaxFixed (p := p) Γ) *
          ∑ i ∈ Finset.Ico 1 (p - 1),
            Module.finrank (BmaxFixed (p := p) Γ) ((TwistedDcris.hodgeFil (p := p) ρ m i).submoduleOf E₂) : ℕ) : ℤ) := by
      exact_mod_cast hmul_le
    linarith

set_option maxHeartbeats 800000 in
/-- **Subobject Inequality (`t_H(W) ≤ t_N(W)` for all `φ`-stable `ℚ_[p]`-subspaces)**:
Holds for every crystalline representation `ρ` and every `[OverGp Γ p]` (arbitrary finite rank `d`
and arbitrary residue degree `f ≥ 1`, even ramified `K / ℚ_p`). -/
theorem Dcris.tH_le_tN_of_Qp_submodule
    (ρ : Representation ℤ_[p] Γ T) (hcris : IsCrystalline (p := p) ρ)
    (hunram : O5ChartFree.IsUnramifiedBaseCF (p := p) Γ)
    (hfil_zero : Dcris.hodgeFil (p := p) ρ 0 = ⊤)
    (hfil_top : Dcris.hodgeFil (p := p) ρ ((p - 1 : ℕ) : ℤ) = ⊥)
    [FiniteDimensional ℚ_[p] (Dcris (p := p) ρ)]
    (W : Submodule ℚ_[p] (Dcris.toFilteredPhiModule (p := p) ρ hfil_zero hfil_top).Carrier)
    (hW : Submodule.map (Dcris.toFilteredPhiModule (p := p) ρ hfil_zero hfil_top).frob W ≤ W) :
    (((Dcris.toFilteredPhiModule (p := p) ρ hfil_zero hfil_top).restrict W hW).tH : ℤ) ≤
      ((Dcris.toFilteredPhiModule (p := p) ρ hfil_zero hfil_top).restrict W hW).tN := by
  let D := Dcris.toFilteredPhiModule (p := p) ρ hfil_zero hfil_top
  change ((D.restrict W hW).tH : ℤ) ≤ (D.restrict W hW).tN
  by_cases hsub : Subsingleton (Dcris (p := p) ρ)
  · have hWsub : Subsingleton (D.restrict W hW).Carrier :=
      ⟨fun x y => Subtype.ext (Subsingleton.elim x.1 y.1)⟩
    have htH0 : (D.restrict W hW).tH = 0 := by
      rw [FilteredPhiModule.tH]
      refine Finset.sum_eq_zero fun i _ => ?_
      have : Subsingleton ((D.restrict W hW).gr i) := inferInstance
      rw [Module.finrank_zero_of_subsingleton, mul_zero]
    have htN0 : (D.restrict W hW).tN = 0 := by
      rw [FilteredPhiModule.tN, LinearMap.det_eq_one_of_subsingleton, Padic.valuation_one]
    omega
  · have : Nontrivial (Dcris (p := p) ρ) := not_subsingleton_iff_nontrivial.mp hsub
    have : FiniteDimensional ℚ_[p] (BmaxFixed (p := p) Γ) :=
      BmaxFixed.finiteDimensional_of_nontrivial ρ
    have : FiniteDimensional (BmaxFixed (p := p) Γ) (Dcris (p := p) ρ) :=
      Module.Finite.of_restrictScalars_finite ℚ_[p] (BmaxFixed (p := p) Γ) (Dcris (p := p) ρ)
    let f := Module.finrank ℚ_[p] (BmaxFixed (p := p) Γ)
    let σ := BmaxFixed.frobEquiv (p := p) (Γ := Γ)
    have ⟨hgal, hH_top, _, hcard_H⟩ := BmaxFixed.isGalois_and_zpowers (p := p) (Γ := Γ)
    -- Step 1: The Galois evaluation map `Φ : K₀ ⊗[ℚ_p] D →ₗ[K₀] (∀ k : Fin f, TwistedDcris ρ k.1)`
    -- sending `c ⊗ d ↦ fun k => (σ^k c) • d` is injective.
    let Φ : (BmaxFixed (p := p) Γ ⊗[ℚ_[p]] Dcris (p := p) ρ) →ₗ[BmaxFixed (p := p) Γ]
        (∀ k : Fin f, TwistedDcris (p := p) ρ k.1) :=
      AlgebraTensorModule.lift
        { toFun := fun c =>
            { toFun := fun d k => ⟨(σ ^ k.1) c • d⟩
              map_add' := fun d₁ d₂ => funext fun k => TwistedDcris.ext ρ (by
                rw [Pi.add_apply, TwistedDcris.add_val]
                exact smul_add _ d₁ d₂)
              map_smul' := fun q d => funext fun k => TwistedDcris.ext ρ (by
                simp only [RingHom.id_apply, Pi.smul_apply, TwistedDcris.smul_qp_val]
                exact smul_comm _ _ _) }
          map_add' := fun c₁ c₂ => LinearMap.ext fun d => funext fun k => TwistedDcris.ext ρ (by
            change (σ ^ k.1) (c₁ + c₂) • d = (σ ^ k.1) c₁ • d + (σ ^ k.1) c₂ • d
            rw [map_add, add_smul])
          map_smul' := fun a c => LinearMap.ext fun d => funext fun k => TwistedDcris.ext ρ (by
            change (σ ^ k.1) (a * c) • d = (σ ^ k.1) a • ((σ ^ k.1) c • d)
            rw [map_mul, mul_smul]) }
    have hΦ_inj : Function.Injective Φ := by
      -- Express in a `K₀`-basis `bD` of `Dcris ρ` and a `ℚ_[p]`-basis `bK` of `K₀`.
      let bD := finBasisOfField (K := BmaxFixed (p := p) Γ) (M := Dcris (p := p) ρ)
      let bK := Module.finBasis ℚ_[p] (BmaxFixed (p := p) Γ)
      -- First prove `S k j = (σ ^ k.1) (bK j)` is invertible in `M_f(K₀)` by Dedekind's lemma.
      let S : Matrix (Fin f) (Fin f) (BmaxFixed (p := p) Γ) := fun k j => (σ ^ k.1) (bK j)
      have hord : orderOf σ = f := by
        rw [← Nat.card_zpowers, hcard_H]
      have hpow_inj : Function.Injective (fun k : Fin f =>
          ((σ ^ k.1 : BmaxFixed (p := p) Γ ≃ₐ[ℚ_[p]] BmaxFixed (p := p) Γ) :
            BmaxFixed (p := p) Γ →ₐ[ℚ_[p]] BmaxFixed (p := p) Γ)) := by
        intro k₁ k₂ heq
        have heq' : σ ^ k₁.1 = σ ^ k₂.1 := AlgEquiv.ext fun x => AlgHom.congr_fun heq x
        by_contra hne
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
        · have hpow : σ ^ (k₂.1 - k₁.1) = 1 := by
            have h1 : σ ^ k₁.1 * σ ^ (k₂.1 - k₁.1) = σ ^ k₁.1 * 1 := by
              rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hlt), mul_one]; exact heq'.symm
            exact mul_left_cancel h1
          have hle := orderOf_le_of_pow_eq_one (by omega : 0 < k₂.1 - k₁.1) hpow
          have := k₂.2; omega
        · have hpow : σ ^ (k₁.1 - k₂.1) = 1 := by
            have h1 : σ ^ k₂.1 * σ ^ (k₁.1 - k₂.1) = σ ^ k₂.1 * 1 := by
              rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hlt), mul_one]; exact heq'
            exact mul_left_cancel h1
          have hle := orderOf_le_of_pow_eq_one (by omega : 0 < k₁.1 - k₂.1) hpow
          have := k₁.2; omega
      have hS_rows_li : LinearIndependent (BmaxFixed (p := p) Γ) S.row := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        have hlin_alg : LinearIndependent (BmaxFixed (p := p) Γ)
            (fun k : Fin f =>
              ((σ ^ k.1 : BmaxFixed (p := p) Γ ≃ₐ[ℚ_[p]] BmaxFixed (p := p) Γ) :
                BmaxFixed (p := p) Γ →ₐ[ℚ_[p]] BmaxFixed (p := p) Γ).toLinearMap) :=
          (linearIndependent_algHom_toLinearMap ℚ_[p] (BmaxFixed (p := p) Γ) (BmaxFixed (p := p) Γ)).comp
            _ hpow_inj
        have hzero : ∑ k : Fin f, c k •
            ((σ ^ k.1 : BmaxFixed (p := p) Γ ≃ₐ[ℚ_[p]] BmaxFixed (p := p) Γ) :
              BmaxFixed (p := p) Γ →ₐ[ℚ_[p]] BmaxFixed (p := p) Γ).toLinearMap = 0 := by
          apply LinearMap.ext
          intro x
          rw [← bK.sum_repr x]
          have hstep : (∑ k : Fin f, c k •
              ((σ ^ k.1 : BmaxFixed (p := p) Γ ≃ₐ[ℚ_[p]] BmaxFixed (p := p) Γ) :
                BmaxFixed (p := p) Γ →ₐ[ℚ_[p]] BmaxFixed (p := p) Γ).toLinearMap)
              (∑ j : Fin f, bK.repr x j • bK j) =
              ∑ j : Fin f, bK.repr x j • (∑ k : Fin f, c k * S k j) := by
            rw [LinearMap.sum_apply]
            have h1 : ∀ k : Fin f,
                (c k • ((σ ^ k.1 : BmaxFixed (p := p) Γ ≃ₐ[ℚ_[p]] BmaxFixed (p := p) Γ) :
                  BmaxFixed (p := p) Γ →ₐ[ℚ_[p]] BmaxFixed (p := p) Γ).toLinearMap)
                  (∑ j : Fin f, bK.repr x j • bK j) =
                ∑ j : Fin f, bK.repr x j • (c k * S k j) := fun k => by
              rw [LinearMap.smul_apply, AlgHom.toLinearMap_apply, AlgEquiv.coe_toAlgHom,
                map_sum, smul_eq_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [map_smul, Algebra.smul_def, Algebra.smul_def]
              change c k * (algebraMap ℚ_[p] (BmaxFixed (p := p) Γ) (bK.repr x j) * S k j) =
                algebraMap ℚ_[p] (BmaxFixed (p := p) Γ) (bK.repr x j) * (c k * S k j)
              ring
            simp_rw [h1]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => (Finset.smul_sum).symm
          rw [hstep, LinearMap.zero_apply]
          refine Finset.sum_eq_zero fun j _ => ?_
          have hcj := congrFun hc j
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row_apply, Pi.zero_apply] at hcj
          rw [hcj, smul_zero]
        exact Fintype.linearIndependent_iff.mp hlin_alg c hzero
      have hS_unit : IsUnit S := Matrix.linearIndependent_row_iff_isUnit.mp hS_rows_li
      -- Show `Φ z = 0 → z = 0` by expanding `z` in the `K₀`-basis `1 ⊗ (bK j • bD l)` of `K₀ ⊗ D`.
      rw [injective_iff_map_eq_zero]
      intro z hz
      let bDQp : Module.Basis (Fin f × Fin (Module.finrank (BmaxFixed (p := p) Γ) (Dcris (p := p) ρ))) ℚ_[p]
          (Dcris (p := p) ρ) := bK.smulTower bD
      let bT : Module.Basis _ (BmaxFixed (p := p) Γ) (BmaxFixed (p := p) Γ ⊗[ℚ_[p]] Dcris (p := p) ρ) :=
        bDQp.baseChange (BmaxFixed (p := p) Γ)
      rw [← bT.sum_repr z]
      refine Finset.sum_eq_zero fun ⟨j, l⟩ _ => ?_
      have hzero_coeff : bT.repr z (j, l) = 0 := by
        -- For each `k : Fin f`, look at the `l`-th `bD`-coordinate of `(Φ z k).val = 0`.
        have hzk : ∀ k : Fin f, bD.repr (Φ z k).val l = 0 := fun k => by
          have := congrArg TwistedDcris.val (congrFun hz k)
          rw [this]
          change bD.repr 0 l = 0
          rw [map_zero, Finsupp.zero_apply]
        have hcoord : ∀ k : Fin f,
            ∑ j' : Fin f, (σ ^ k.1) (bT.repr z (j', l)) * bK j' = 0 := by
          intro k
          have h1 := hzk k
          conv_lhs at h1 => rw [← bT.sum_repr z]
          have hval_sum : (Φ (∑ x, bT.repr z x • bT x) k).val =
              ∑ x, (Φ (bT.repr z x • bT x) k).val := by
            rw [map_sum, Finset.sum_apply]
            have : ∀ (s : Finset (Fin f × Fin (Module.finrank (BmaxFixed (p := p) Γ) (Dcris (p := p) ρ))))
                (g : _ → TwistedDcris (p := p) ρ k.1), (∑ x ∈ s, g x).val = ∑ x ∈ s, (g x).val := by
              intro s g; classical
              induction s using Finset.induction_on with
              | empty => rfl
              | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl
            exact this _ _
          rw [hval_sum, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply] at h1
          have hterm : ∀ p_idx : Fin f × Fin _,
              bD.repr (Φ (bT.repr z p_idx • bT p_idx) k).val l =
                if p_idx.2 = l then (σ ^ k.1) (bT.repr z p_idx) * bK p_idx.1 else 0 := by
            rintro ⟨j', l'⟩
            have hΦ_term : (Φ (bT.repr z (j', l') • bT (j', l')) k).val =
                ((σ ^ k.1) (bT.repr z (j', l')) * bK j') • bD l' := by
              rw [map_smul, Pi.smul_apply, TwistedDcris.smul_val]
              have hbase : (Φ (bT (j', l')) k).val = bK j' • bD l' := by
                simp only [bT, Module.Basis.baseChange_apply, bDQp, Module.Basis.smulTower_apply]
                change (σ ^ k.1) 1 • (bK j' • bD l') = bK j' • bD l'
                rw [map_one, one_smul]
              rw [hbase, smul_smul]
            rw [hΦ_term, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, bD.repr_self,
              Finsupp.single_apply]
            split_ifs <;> simp
          simp_rw [hterm] at h1
          rw [Fintype.sum_prod_type] at h1
          simpa using h1
        have hmul0 : S.mulVec (fun j' : Fin f => bT.repr z (j', l)) = 0 := by
          funext k
          simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, S]
          let k' : Fin f := ⟨(f - k.1) % f, Nat.mod_lt _ Module.finrank_pos⟩
          have hk'_inv : (σ ^ k'.1) * (σ ^ k.1) = 1 := by
            rw [← pow_add]
            have hmod : (k'.1 + k.1) % f = 0 := by
              dsimp only [k']
              have hk_lt : k.1 < f := k.2
              by_cases hk0 : k.1 = 0
              · simp [hk0]
              · rw [Nat.mod_eq_of_lt (by omega : f - k.1 < f), Nat.sub_add_cancel (le_of_lt hk_lt),
                  Nat.mod_self]
            have hdvd : orderOf σ ∣ (k'.1 + k.1) := by
              rw [hord]; exact Nat.dvd_of_mod_eq_zero hmod
            rcases hdvd with ⟨q, hq⟩
            rw [hq, pow_mul, pow_orderOf_eq_one, one_pow]
          have hck' := congrArg (σ ^ k.1) (hcoord k')
          rw [map_zero, map_sum] at hck'
          rw [← hck']
          refine Finset.sum_congr rfl fun j' _ => ?_
          rw [map_mul, mul_comm]
          congr 1
          have hk'_inv' : (σ ^ k.1) * (σ ^ k'.1) = 1 :=
            ((Commute.refl σ).pow_pow k.1 k'.1).trans hk'_inv
          exact (AlgEquiv.congr_fun hk'_inv' (bT.repr z (j', l))).symm
        have hvec0 : (fun j' : Fin f => bT.repr z (j', l)) = 0 := by
          rcases hS_unit.exists_left_inv with ⟨Sinv, hSinv⟩
          have h1 := congrArg Sinv.mulVec hmul0
          rw [Matrix.mulVec_mulVec, hSinv, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
          exact h1
        exact congrFun hvec0 j
      rw [hzero_coeff, zero_smul]
    -- Step 2: Embed `K₀ ⊗[ℚ_p] W` into `∀ k : Fin f, TwistedDcris ρ k.1` via `Φ`.
    let inclW : (BmaxFixed (p := p) Γ ⊗[ℚ_[p]] W) →ₗ[BmaxFixed (p := p) Γ]
        (BmaxFixed (p := p) Γ ⊗[ℚ_[p]] Dcris (p := p) ρ) :=
      LinearMap.baseChange (BmaxFixed (p := p) Γ) W.subtype
    have hinclW_inj : Function.Injective inclW :=
      Module.Flat.lTensor_preserves_injective_linearMap W.subtype Subtype.val_injective
    let embW : (BmaxFixed (p := p) Γ ⊗[ℚ_[p]] W) →ₗ[BmaxFixed (p := p) Γ]
        (∀ k : Fin f, TwistedDcris (p := p) ρ k.1) :=
      Φ.comp inclW
    have hembW_inj : Function.Injective embW := hΦ_inj.comp hinclW_inj
    let E : Submodule (BmaxFixed (p := p) Γ) (∀ k : Fin f, TwistedDcris (p := p) ρ k.1) :=
      LinearMap.range embW
    let eEW : (BmaxFixed (p := p) Γ ⊗[ℚ_[p]] W) ≃ₗ[BmaxFixed (p := p) Γ] E :=
      LinearEquiv.ofInjective embW hembW_inj
    -- `E` is stable under `frobProd`.
    have hE_frob : ∀ x ∈ E, (fun k : Fin f => TwistedDcris.frob (p := p) ρ k.1 (x k)) ∈ E := by
      rintro _ ⟨z, rfl⟩
      -- Map `c ⊗ w ↦ σ(c) ⊗ frob(w)`.
      let frobW_tens : (BmaxFixed (p := p) Γ ⊗[ℚ_[p]] W) → (BmaxFixed (p := p) Γ ⊗[ℚ_[p]] W) :=
        TensorProduct.map (BmaxFixed.frob (p := p) Γ).toLinearMap (D.restrict W hW).frob
      refine ⟨frobW_tens z, ?_⟩
      induction z using TensorProduct.inductionOn with
      | tmul c w =>
        funext k
        apply TwistedDcris.ext
        change (σ ^ k.1) (BmaxFixed.frob (p := p) Γ c) • Dcris.frob (p := p) ρ w.1 =
          Dcris.frob (p := p) ρ ((σ ^ k.1) c • w.1)
        rw [map_smulₛₗ]
        congr 1
        have hcomm : σ ^ k.1 * σ = σ * σ ^ k.1 := (Commute.refl σ).pow_left k.1
        exact AlgEquiv.congr_fun hcomm c
      | add z₁ z₂ hz₁ hz₂ =>
        funext k
        have h1 := congrFun hz₁ k
        have h2 := congrFun hz₂ k
        simp only [frobW_tens, map_add, Pi.add_apply] at h1 h2 ⊢
        rw [h1, h2]
    -- Choose a `ℚ_[p]`-basis `bW` of `W`, giving a `K₀`-basis `bE` of `E`.
    let _ : AddCommGroup D.Carrier := D.addCommGroup
    let _ : Module ℚ_[p] D.Carrier := D.moduleQp
    have _ : FiniteDimensional ℚ_[p] W := FiniteDimensional.finiteDimensional_submodule W
    let r := Module.finrank ℚ_[p] W
    let bW : Module.Basis (Fin r) ℚ_[p] W := Module.finBasis ℚ_[p] W
    let bE : Module.Basis (Fin r) (BmaxFixed (p := p) Γ) E :=
      (bW.baseChange (BmaxFixed (p := p) Γ)).map eEW
    -- Apply `TwistedDcris.tH_le_tN_pi_submodule` to `(E, bE)`.
    obtain ⟨hdetE_ne, hleE⟩ :=
      TwistedDcris.tH_le_tN_pi_submodule ρ hcris hunram hfil_zero hfil_top f E hE_frob bE
    -- Step 3: Compare `A_E` with the `ℚ_[p]`-matrix `A_W` of `(D.restrict W hW).frob` in `bW`.
    let AW : Matrix (Fin r) (Fin r) ℚ_[p] := LinearMap.toMatrix bW bW (D.restrict W hW).frob
    let AE : Matrix (Fin r) (Fin r) (BmaxFixed (p := p) Γ) :=
      fun i j => bE.repr
        ⟨fun k : Fin f => TwistedDcris.frob (p := p) ρ k.1 ((bE j).1 k), hE_frob (bE j).1 (bE j).2⟩ i
    have hAE_eq : AE = AW.map (algebraMap ℚ_[p] (BmaxFixed (p := p) Γ)) := by
      funext i j
      simp only [AE, Matrix.map_apply, AW, LinearMap.toMatrix_apply]
      have h1 : (⟨fun k : Fin f => TwistedDcris.frob (p := p) ρ k.1 ((bE j).1 k), hE_frob (bE j).1 (bE j).2⟩ : E) =
          eEW ((1 : BmaxFixed (p := p) Γ) ⊗ₜ[ℚ_[p]] (D.restrict W hW).frob (bW j)) := by
        apply Subtype.ext
        funext k
        apply TwistedDcris.ext
        simp only [bE, Module.Basis.map_apply, Module.Basis.baseChange_apply]
        change Dcris.frob (p := p) ρ ((σ ^ k.1) 1 • (bW j).1) = (σ ^ k.1) 1 • Dcris.frob (p := p) ρ (bW j).1
        simp
      rw [h1]
      have h2 : eEW ((1 : BmaxFixed (p := p) Γ) ⊗ₜ[ℚ_[p]] (D.restrict W hW).frob (bW j)) =
          ∑ l : Fin r, (algebraMap ℚ_[p] (BmaxFixed (p := p) Γ) (bW.repr ((D.restrict W hW).frob (bW j)) l)) • bE l := by
        conv_lhs => rw [← bW.sum_repr ((D.restrict W hW).frob (bW j))]
        rw [tmul_sum, map_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        have hbl : eEW ((1 : BmaxFixed (p := p) Γ) ⊗ₜ[ℚ_[p]] bW l) = bE l := by
          simp [bE, Module.Basis.baseChange_apply]
        have htmul : ((1 : BmaxFixed (p := p) Γ) ⊗ₜ[ℚ_[p]] (bW.repr ((D.restrict W hW).frob (bW j)) l • bW l)) =
            (algebraMap ℚ_[p] (BmaxFixed (p := p) Γ) (bW.repr ((D.restrict W hW).frob (bW j)) l)) •
              ((1 : BmaxFixed (p := p) Γ) ⊗ₜ[ℚ_[p]] bW l) := by
          rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def, mul_one]
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rw [htmul, map_smul, hbl]
      rw [h2, basis_repr_sum_smul]
    have hdetE_eq : AE.det =
        algebraMap ℚ_[p] (BmaxFixed (p := p) Γ) (LinearMap.det (D.restrict W hW).frob) := by
      rw [hAE_eq, ← LinearMap.det_toMatrix bW]
      change ((algebraMap ℚ_[p] (BmaxFixed (p := p) Γ)).mapMatrix AW).det = _
      exact (RingHom.map_det _ AW).symm
    have hnormE_eq : Padic.valuation (Algebra.norm ℚ_[p] AE.det) =
        (f : ℤ) * (D.restrict W hW).tN := by
      rw [hdetE_eq, Algebra.norm_algebraMap, Padic.valuation_pow _ _, FilteredPhiModule.tN]
    -- Step 4: Compare `filE i` with `K₀ ⊗[ℚ_p] ((D.restrict W hW).fil i)`.
    let filE : ℕ → Submodule (BmaxFixed (p := p) Γ) E := fun i =>
      { carrier := { x : E | ∀ k : Fin f, x.1 k ∈ TwistedDcris.hodgeFil (p := p) ρ k.1 i }
        add_mem' := fun hx hy k => Submodule.add_mem _ (hx k) (hy k)
        zero_mem' := fun _ => Submodule.zero_mem _
        smul_mem' := fun c _ hx k => Submodule.smul_mem _ c (hx k) }
    have hfil_ge : ∀ i : ℕ,
        Module.finrank ℚ_[p] ((D.restrict W hW).fil i) ≤
          Module.finrank (BmaxFixed (p := p) Γ) (filE i) := by
      intro i
      let Fi : Submodule ℚ_[p] W := (D.fil i).submoduleOf W
      have _ : FiniteDimensional ℚ_[p] Fi := FiniteDimensional.finiteDimensional_submodule Fi
      let bFi := finBasisOfField (K := ℚ_[p]) (M := ↥Fi)
      -- The vectors `v l := ⟨eEW (1 ⊗ₜ (bFi l).1), ...⟩ ∈ filE i` are `K₀`-linearly independent.
      let v : Fin _ → filE i := fun l =>
        ⟨eEW ((1 : BmaxFixed (p := p) Γ) ⊗ₜ[ℚ_[p]] (bFi l).1), fun k => by
          have hw : (bFi l).1.1 ∈ Dcris.hodgeFil (p := p) ρ (i : ℤ) := by
            have hmem : W.subtype (bFi l).1 ∈ D.fil i := Submodule.mem_comap.mp (bFi l).2
            exact hmem
          change (σ ^ k.1) 1 • (bFi l).1.1 ∈ Dcris.hodgeFil (p := p) ρ (i : ℤ)
          rw [map_one, one_smul]
          exact hw⟩
      have hv_li : LinearIndependent (BmaxFixed (p := p) Γ) v := by
        refine LinearIndependent.of_comp (filE i).subtype ?_
        rw [Fintype.linearIndependent_iff]
        intro c hc
        have h1 : eEW (∑ l, c l • ((1 : BmaxFixed (p := p) Γ) ⊗ₜ[ℚ_[p]] (bFi l).1)) = 0 := by
          rw [map_sum]
          convert hc using 1
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [map_smul]; rfl
        have h2 : (∑ l, c l • ((1 : BmaxFixed (p := p) Γ) ⊗ₜ[ℚ_[p]] (bFi l).1)) = 0 :=
          eEW.injective (h1.trans (map_zero eEW).symm)
        -- Apply `LinearMap.baseChange K₀ Fi.subtype` in reverse: `(bFi.baseChange K₀)` is a basis of `K₀ ⊗ Fi`.
        have h3 : LinearMap.baseChange (BmaxFixed (p := p) Γ) Fi.subtype
            (∑ l, c l • ((1 : BmaxFixed (p := p) Γ) ⊗ₜ[ℚ_[p]] bFi l)) = 0 := by
          rw [map_sum]
          convert h2 using 1
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [map_smul, LinearMap.baseChange_tmul]; rfl
        have h4 : (∑ l, c l • ((1 : BmaxFixed (p := p) Γ) ⊗ₜ[ℚ_[p]] bFi l)) = 0 :=
          Module.Flat.lTensor_preserves_injective_linearMap Fi.subtype Subtype.val_injective
            (h3.trans (map_zero _).symm)
        have h5 : ∑ l, c l • (bFi.baseChange (BmaxFixed (p := p) Γ)) l = 0 := by
          simpa [Module.Basis.baseChange_apply] using h4
        exact Fintype.linearIndependent_iff.mp (bFi.baseChange (BmaxFixed (p := p) Γ)).linearIndependent c h5
      have hcard := hv_li.fintype_card_le_finrank
      rw [Fintype.card_fin] at hcard
      exact hcard
    -- Combine: `f * tH(W) ≤ f * ∑ dim(filE i) ≤ f * tN(W)`, divide by `f > 0`.
    have htH_le_sum : (D.restrict W hW).tH ≤
        ∑ i ∈ Finset.Ico 1 (p - 1), Module.finrank (BmaxFixed (p := p) Γ) (filE i) := by
      rw [FilteredPhiModule.tH,
        sum_mul_finrank_gr_eq_sum_finrank_fil (D.restrict W hW).fil
          (D.restrict W hW).fil_antitone (D.restrict W hW).fil_top]
      exact Finset.sum_le_sum fun i _ => hfil_ge i
    have hleE' : ((f * ∑ i ∈ Finset.Ico 1 (p - 1), Module.finrank (BmaxFixed (p := p) Γ) (filE i) : ℕ) : ℤ) ≤
        Padic.valuation (Algebra.norm ℚ_[p] AE.det) := hleE
    have hmul_le : (f : ℤ) * ((D.restrict W hW).tH : ℤ) ≤ (f : ℤ) * (D.restrict W hW).tN := by
      rw [← hnormE_eq]
      have h1 : (f : ℤ) * ((D.restrict W hW).tH : ℤ) ≤
          ((f * ∑ i ∈ Finset.Ico 1 (p - 1), Module.finrank (BmaxFixed (p := p) Γ) (filE i) : ℕ) : ℤ) := by
        exact_mod_cast Nat.mul_le_mul_left f htH_le_sum
      exact le_trans h1 hleE'
    have hf_pos : (0 : ℤ) < (f : ℤ) := Int.natCast_pos.mpr Module.finrank_pos
    nlinarith

end QpSubspaceInequality

/-! ============================================================================================
## Section 5: Unramified Base `K = K₀` and Full Equality `t_N(D) = t_H(D)`
============================================================================================ -/

section FullEquality

variable {p : ℕ} [hp : ThePrime p] {Γ : Type*} [Group Γ] [OverGp Γ p]
variable {T : Type*} [AddCommGroup T] [Module ℤ_[p] T]

/-- `Γ` has an unramified base field `K = K₀`: every element of `K = localFieldOf Γ ⊆ ℚ̄_p`
is already in the image of `K₀ = BmaxFixed Γ` inside `B_dR`.
This holds for `Γ = Gp p` (more generally whenever `toGp` is surjective, since
`K = ℚ_p = K₀`), and for all unramified finite extensions `K / ℚ_p`. -/
def IsUnramifiedBase (Γ : Type*) [Group Γ] [OverGp Γ p] : Prop :=
  ∀ a ∈ localFieldOf (p := p) Γ,
    ∃ b : BmaxFixed (p := p) Γ,
      algebraMap (Bmax (p := p)) (BdR (p := p)) b.1 =
        algebraMap (PadicAlgCl p) (BdR (p := p)) a

/-- Whenever `toGp : Γ →* Gp p` is surjective (in particular for `Γ = Gp p`), `localFieldOf Γ = ℚ_p`,
so `IsUnramifiedBase Γ` holds. -/
theorem isUnramifiedBase_of_surjective_toGp
    (hsurj : Function.Surjective (OverGp.toGp (Γ := Γ) (p := p))) :
    IsUnramifiedBase (p := p) Γ := by
  intro a ha
  have hfix : ∀ g : Gp p, g a = a := fun g => by
    obtain ⟨γ, rfl⟩ := hsurj g
    exact (mem_localFieldOf (Γ := Γ)).mp ha γ
  have hmem_bot : a ∈ (⊥ : IntermediateField ℚ_[p] (PadicAlgCl p)) :=
    (fixedFieldOf_fixingSubgroup (Γ := Gp p) (⊥ : IntermediateField ℚ_[p] (PadicAlgCl p))).le
      fun ⟨g, _⟩ => hfix g
  rw [IntermediateField.mem_bot] at hmem_bot
  rcases hmem_bot with ⟨q, rfl⟩
  refine ⟨algebraMap ℚ_[p] (BmaxFixed (p := p) Γ) q, ?_⟩
  change algebraMap (Bmax (p := p)) (BdR (p := p)) (algebraMap ℚ_[p] (Bmax (p := p)) q) =
    algebraMap (PadicAlgCl p) (BdR (p := p)) (algebraMap ℚ_[p] (PadicAlgCl p) q)
  rw [← IsScalarTower.algebraMap_apply ℚ_[p] (Bmax (p := p)) (BdR (p := p)),
    ← IsScalarTower.algebraMap_apply ℚ_[p] (PadicAlgCl p) (BdR (p := p))]

/-- Helper: `g • (tUnit ^ n).val = (cyclotomicGp g ^ n).val • (tUnit ^ n).val` in `B_dR`. -/
private lemma smul_tUnit_zpow (g : Gp p) (n : ℤ) :
    g • ((tUnit (p := p) ^ n : (BdR (p := p))ˣ) : BdR (p := p)) =
      ((cyclotomicGp g ^ n : ℤ_[p]ˣ) : ℤ_[p]) • ((tUnit (p := p) ^ n : (BdR (p := p))ˣ) : BdR (p := p)) := by
  have h1 : g • ((tUnit (p := p) : BdR (p := p))) =
      ((cyclotomicGp g : ℤ_[p]ˣ) : ℤ_[p]) • (tUnit (p := p) : BdR (p := p)) := by
    change g • algebraMap (BdRPlus (p := p)) (BdR (p := p)) (tPeriod (p := p)) = _
    rw [smul_algebraMap_eq_algebraMap_smul, smul_tPeriod, Algebra.smul_def, Algebra.smul_def,
      algebraMap.coe_mul]
    simp [← IsScalarTower.algebraMap_apply ℤ_[p] (BdRPlus (p := p)) (BdR (p := p))]
    rfl
  have hpow : ∀ k : ℕ,
      g • ((tUnit (p := p) : BdR (p := p)) ^ k) =
        (((cyclotomicGp g : ℤ_[p]ˣ) ^ k : ℤ_[p]ˣ) : ℤ_[p]) • ((tUnit (p := p) : BdR (p := p)) ^ k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, smul_mul', ih, h1, pow_succ, Units.val_mul, smul_mul_smul_comm]
  cases n with
  | ofNat k =>
    simpa only [Int.ofNat_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val] using hpow k
  | negSucc k =>
    have hmul : g • (((tUnit (p := p) ^ Int.negSucc k : (BdR (p := p))ˣ) : BdR (p := p)) *
        ((tUnit (p := p) : BdR (p := p)) ^ (k + 1))) = 1 := by
      have hprod : ((tUnit (p := p) ^ Int.negSucc k : (BdR (p := p))ˣ) : BdR (p := p)) *
          ((tUnit (p := p) : BdR (p := p)) ^ (k + 1)) = 1 := by
        rw [zpow_negSucc, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val]
        exact inv_mul_cancel₀ (pow_ne_zero _ (tUnit (p := p)).ne_zero)
      rw [hprod, smul_one]
    rw [smul_mul', hpow (k + 1)] at hmul
    have hinv_eq : (((cyclotomicGp g ^ Int.negSucc k : ℤ_[p]ˣ) : ℤ_[p]) •
        ((tUnit (p := p) ^ Int.negSucc k : (BdR (p := p))ˣ) : BdR (p := p))) *
        ((((cyclotomicGp g : ℤ_[p]ˣ) ^ (k + 1) : ℤ_[p]ˣ) : ℤ_[p]) •
          ((tUnit (p := p) : BdR (p := p)) ^ (k + 1))) = 1 := by
      rw [smul_mul_smul_comm]
      have hc : (((cyclotomicGp g ^ Int.negSucc k : ℤ_[p]ˣ) : ℤ_[p]) *
          (((cyclotomicGp g : ℤ_[p]ˣ) ^ (k + 1) : ℤ_[p]ˣ) : ℤ_[p])) = 1 := by
        rw [← Units.val_mul, zpow_negSucc, inv_mul_cancel, Units.val_one]
      have ht : ((tUnit (p := p) ^ Int.negSucc k : (BdR (p := p))ˣ) : BdR (p := p)) *
          ((tUnit (p := p) : BdR (p := p)) ^ (k + 1)) = 1 := by
        rw [zpow_negSucc, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val]
        exact inv_mul_cancel₀ (pow_ne_zero _ (tUnit (p := p)).ne_zero)
      rw [hc, ht, one_smul]
    have hnz : ((((cyclotomicGp g : ℤ_[p]ˣ) ^ (k + 1) : ℤ_[p]ˣ) : ℤ_[p]) •
        ((tUnit (p := p) : BdR (p := p)) ^ (k + 1))) ≠ 0 := by
      rw [Algebra.smul_def]
      refine mul_ne_zero ?_ (pow_ne_zero _ (tUnit (p := p)).ne_zero)
      intro h0
      have h1' : (((cyclotomicGp g : ℤ_[p]ˣ) ^ (k + 1) : ℤ_[p]ˣ) : ℤ_[p]) = 0 := by
        rw [IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (BdR (p := p))] at h0
        have hq : algebraMap ℤ_[p] ℚ_[p] (((cyclotomicGp g : ℤ_[p]ˣ) ^ (k + 1) : ℤ_[p]ˣ) : ℤ_[p]) = 0 :=
          (algebraMap ℚ_[p] (BdR (p := p))).injective (by rw [h0, map_zero])
        exact PadicInt.coe_eq_zero.mp hq
      exact Units.ne_zero _ h1'
    exact mul_right_cancel₀ hnz (hmul.trans hinv_eq.symm)

set_option maxHeartbeats 600000 in
/-- Helper for `Dcris.tN_eq_tH_of_isCrystalline`: the leading `B_dR⁺`-period matrix `Ptilde`
of an adapted `K₀`-basis `B` over an unramified base `K = K₀` has unit determinant in `B_dR⁺`,
proved via `New.Period.le_of_hodgeTate_stable` and `IsHodgeTateFrame.mulVec_twist`. -/
private lemma isUnit_det_Ptilde_of_isUnramifiedBase
    (ρ : Representation ℤ_[p] Γ T) (hunram : IsUnramifiedBase (p := p) Γ)
    {d : ℕ} (B : FieldAdaptedBasis (K := BmaxFixed (p := p) Γ) (V := Dcris (p := p) ρ) p
      (fun i : ℕ => Dcris.hodgeFil (p := p) ρ (i : ℤ)))
    (hBrank : B.rank = d)
    (eT : Module.Basis (Fin d) ℚ_[p] (ℚ_[p] ⊗[ℤ_[p]] T))
    (eB : Module.Basis (Fin d) (Bmax (p := p)) (Bmax (p := p) ⊗[ℤ_[p]] T))
    (heB_eq : ∀ i, eB i = (AlgebraTensorModule.cancelBaseChange ℤ_[p] ℚ_[p] (Bmax (p := p)) (Bmax (p := p)) T)
      ((1 : Bmax (p := p)) ⊗ₜ[ℚ_[p]] eT i))
    (heB_fil : ∀ (x : Bmax (p := p) ⊗[ℤ_[p]] T) (n : ℤ),
      periodTensorMap (Bmax (p := p)) (BdR (p := p)) LinearMap.id x ∈ BdRHodgeFil (p := p) (T := T) n ↔
        ∀ i : Fin d, algebraMap (Bmax (p := p)) (BdR (p := p)) (eB.repr x i) ∈ New.Period.hodgeFil (p := p) n)
    (Ptilde : Matrix (Fin d) (Fin d) (BdRPlus (p := p)))
    (hPtilde : ∀ i j : Fin d,
      algebraMap (Bmax (p := p)) (BdR (p := p))
        (eB.repr (((B.basis.reindex (finCongr hBrank)) j : Dcris (p := p) ρ).1) i) =
        algebraMap (BdRPlus (p := p)) (BdR (p := p)) (Ptilde i j) *
          ((tUnit (p := p) ^ (B.weight ((finCongr hBrank).symm j) : ℤ) : (BdR (p := p))ˣ) : BdR (p := p))) :
    IsUnit Ptilde.det := by
  let bD : Module.Basis (Fin d) (BmaxFixed (p := p) Γ) (Dcris (p := p) ρ) :=
    B.basis.reindex (finCongr hBrank)
  let w : Fin d → ℕ := fun j => B.weight ((finCongr hBrank).symm j)
  let P : Matrix (Fin d) (Fin d) (Bmax (p := p)) := fun i j => eB.repr (bD j).1 i
  -- Compute the `Γ`-action on `P`: `N g * (toGp g • P) = P` where `N g` is the matrix of `1 ⊗ ρ g` in `eT`.
  let N : Γ → Matrix (Fin d) (Fin d) ℚ_[p] :=
    fun g => LinearMap.toMatrix eT eT (LinearMap.baseChange ℚ_[p] (ρ g))
  have hP_gal : ∀ (g : Γ) (i j : Fin d),
      P i j = ∑ k : Fin d, algebraMap ℚ_[p] (Bmax (p := p)) (N g i k) * (OverGp.toGp (p := p) g • P k j) := by
    intro g i j
    let eCancelB := AlgebraTensorModule.cancelBaseChange ℤ_[p] ℚ_[p] (Bmax (p := p)) (Bmax (p := p)) T
    have heB_gal : ∀ k : Fin d,
        tensorAction (R := ℤ_[p]) (Bmax (p := p)) (OverGp.toGp (p := p) g) (ρ g) (eB k) =
          ∑ l : Fin d, algebraMap ℚ_[p] (Bmax (p := p)) (N g l k) • eB l := by
      intro k
      have hact_cancel : ∀ z : ℚ_[p] ⊗[ℤ_[p]] T,
          tensorAction (R := ℤ_[p]) (Bmax (p := p)) (OverGp.toGp (p := p) g) (ρ g)
            (eCancelB ((1 : Bmax (p := p)) ⊗ₜ[ℚ_[p]] z)) =
          eCancelB ((1 : Bmax (p := p)) ⊗ₜ[ℚ_[p]] LinearMap.baseChange ℚ_[p] (ρ g) z) := by
        intro z
        induction z using TensorProduct.inductionOn with
        | tmul q t =>
          have hL : eCancelB ((1 : Bmax (p := p)) ⊗ₜ[ℚ_[p]] (q ⊗ₜ[ℤ_[p]] t)) =
              (algebraMap ℚ_[p] (Bmax (p := p)) q) ⊗ₜ[ℤ_[p]] t := by
            simp [eCancelB, Algebra.smul_def]
          have hR : eCancelB ((1 : Bmax (p := p)) ⊗ₜ[ℚ_[p]] (q ⊗ₜ[ℤ_[p]] ρ g t)) =
              (algebraMap ℚ_[p] (Bmax (p := p)) q) ⊗ₜ[ℤ_[p]] ρ g t := by
            simp [eCancelB, Algebra.smul_def]
          rw [hL, LinearMap.baseChange_tmul, hR]
          change (OverGp.toGp (p := p) g • algebraMap ℚ_[p] (Bmax (p := p)) q) ⊗ₜ[ℤ_[p]] ρ g t = _
          congr 1
          rw [Algebra.algebraMap_eq_smul_one, smul_comm, smul_one]
        | add z₁ z₂ hz₁ hz₂ => rw [tmul_add, map_add, map_add, map_add, tmul_add, map_add, hz₁, hz₂]
      rw [heB_eq k, hact_cancel (eT k)]
      conv_lhs => rw [← eT.sum_repr (LinearMap.baseChange ℚ_[p] (ρ g) (eT k))]
      rw [tmul_sum, map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def, mul_one]
      have h1 : (algebraMap ℚ_[p] (Bmax (p := p)) ((eT.repr ((LinearMap.baseChange ℚ_[p] (ρ g)) (eT k))) l)) ⊗ₜ[ℚ_[p]] eT l =
          (algebraMap ℚ_[p] (Bmax (p := p)) (N g l k)) • ((1 : Bmax (p := p)) ⊗ₜ[ℚ_[p]] eT l) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        congr 2
        exact (LinearMap.toMatrix_apply eT eT (LinearMap.baseChange ℚ_[p] (ρ g)) l k).symm
      rw [h1, map_smul, ← heB_eq l]
    have hfix : tensorAction (R := ℤ_[p]) (Bmax (p := p)) (OverGp.toGp (p := p) g) (ρ g) (bD j).1 = (bD j).1 :=
      (bD j).2 g
    have hact_smul : ∀ (b : Bmax (p := p)) (x : Bmax (p := p) ⊗[ℤ_[p]] T),
        tensorAction (R := ℤ_[p]) (Bmax (p := p)) (OverGp.toGp (p := p) g) (ρ g) (b • x) =
          (OverGp.toGp (p := p) g • b) • tensorAction (R := ℤ_[p]) (Bmax (p := p)) (OverGp.toGp (p := p) g) (ρ g) x := by
      intro b x
      induction x using TensorProduct.inductionOn with
      | tmul c t =>
        change (OverGp.toGp (p := p) g • (b * c)) ⊗ₜ[ℤ_[p]] ρ g t =
          (OverGp.toGp (p := p) g • b) • ((OverGp.toGp (p := p) g • c) ⊗ₜ[ℤ_[p]] ρ g t)
        rw [smul_mul', TensorProduct.smul_tmul', smul_eq_mul]
      | add x₁ x₂ hx₁ hx₂ => rw [smul_add, map_add, map_add, smul_add, hx₁, hx₂]
    have hexpand : (bD j).1 = ∑ k : Fin d, (OverGp.toGp (p := p) g • P k j) •
        (∑ l : Fin d, algebraMap ℚ_[p] (Bmax (p := p)) (N g l k) • eB l) := by
      conv_lhs => rw [← hfix, ← eB.sum_repr (bD j).1]
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hact_smul, heB_gal k]
    have hrepr := congrArg (fun x => eB.repr x i) hexpand
    change P i j = _ at hrepr
    rw [hrepr, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, basis_repr_sum_smul, mul_comm]
  -- Deduce `IsHodgeTateFrame (N_Cp g) (Ptilde.map thetaBdR) (fun j => (w j : ℤ)) (toGp g)`.
  have hHT_frame : ∀ g : Γ,
      IsHodgeTateFrame ((N g).map (algebraMap ℚ_[p] ℂ_[p]))
        (Ptilde.map (thetaBdR (p := p))) (fun j : Fin d => (w j : ℤ)) (OverGp.toGp (p := p) g) := by
    intro g j
    funext i
    simp only [Matrix.mulVec, dotProduct, Matrix.col_apply, Pi.smul_apply, Matrix.map_apply]
    have h1 := congrArg (algebraMap (Bmax (p := p)) (BdR (p := p))) (hP_gal g i j)
    rw [map_sum] at h1
    rw [hPtilde i j] at h1
    have h2 : ∑ k : Fin d, algebraMap (Bmax (p := p)) (BdR (p := p))
        (algebraMap ℚ_[p] (Bmax (p := p)) (N g i k) * (OverGp.toGp (p := p) g • P k j)) =
        (∑ k : Fin d, algebraMap (BdRPlus (p := p)) (BdR (p := p))
          (algebraMap ℚ_[p] (BdRPlus (p := p)) (N g i k) * (OverGp.toGp (p := p) g • Ptilde k j))) *
          (((cyclotomicGp (OverGp.toGp (p := p) g) ^ (w j : ℤ) : ℤ_[p]ˣ) : ℤ_[p]) •
            ((tUnit (p := p) ^ (w j : ℤ) : (BdR (p := p))ˣ) : BdR (p := p))) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hsmul_P : algebraMap (Bmax (p := p)) (BdR (p := p)) (OverGp.toGp (p := p) g • P k j) =
          OverGp.toGp (p := p) g • algebraMap (Bmax (p := p)) (BdR (p := p)) (P k j) :=
        (smul_algebraMap_eq_algebraMap_smul (OverGp.toGp (p := p) g) (P k j)).symm
      have hsmul_Pt : OverGp.toGp (p := p) g • algebraMap (BdRPlus (p := p)) (BdR (p := p)) (Ptilde k j) =
          algebraMap (BdRPlus (p := p)) (BdR (p := p)) (OverGp.toGp (p := p) g • Ptilde k j) :=
        smul_algebraMap_eq_algebraMap_smul (OverGp.toGp (p := p) g) (Ptilde k j)
      rw [map_mul, ← IsScalarTower.algebraMap_apply ℚ_[p] (Bmax (p := p)) (BdR (p := p)),
        IsScalarTower.algebraMap_apply ℚ_[p] (BdRPlus (p := p)) (BdR (p := p)),
        hsmul_P, hPtilde k j, smul_mul', hsmul_Pt, smul_tUnit_zpow, map_mul, mul_assoc]
    rw [h2] at h1
    have h3 : algebraMap (BdRPlus (p := p)) (BdR (p := p)) (Ptilde i j) =
        algebraMap (BdRPlus (p := p)) (BdR (p := p))
          (((cyclotomicGp (OverGp.toGp (p := p) g) ^ (w j : ℤ) : ℤ_[p]ˣ) : ℤ_[p]) •
            ∑ k : Fin d, algebraMap ℚ_[p] (BdRPlus (p := p)) (N g i k) *
              (OverGp.toGp (p := p) g • Ptilde k j)) := by
      have hsmul_map : ∀ (c : ℤ_[p]) (x : BdRPlus (p := p)),
          algebraMap (BdRPlus (p := p)) (BdR (p := p)) (c • x) =
            c • algebraMap (BdRPlus (p := p)) (BdR (p := p)) x := fun c x => by
        rw [Algebra.smul_def, Algebra.smul_def, map_mul,
          ← IsScalarTower.algebraMap_apply ℤ_[p] (BdRPlus (p := p)) (BdR (p := p))]
      rw [hsmul_map, map_sum]
      have hnz : ((tUnit (p := p) ^ (w j : ℤ) : (BdR (p := p))ˣ) : BdR (p := p)) ≠ 0 :=
        (tUnit (p := p) ^ (w j : ℤ)).ne_zero
      apply mul_right_cancel₀ hnz
      rw [smul_mul_assoc, h1, mul_smul_comm]
    have h4 : Ptilde i j =
        ((cyclotomicGp (OverGp.toGp (p := p) g) ^ (w j : ℤ) : ℤ_[p]ˣ) : ℤ_[p]) •
          ∑ k : Fin d, algebraMap ℚ_[p] (BdRPlus (p := p)) (N g i k) *
            (OverGp.toGp (p := p) g • Ptilde k j) :=
      IsFractionRing.injective (BdRPlus (p := p)) (BdR (p := p)) h3
    have h5 := congrArg (fun x => ((cyclotomicGp (OverGp.toGp (p := p) g) ^ (-(w j : ℤ)) : ℤ_[p]ˣ) : ℤ_[p]) • x) h4
    rw [smul_smul, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one, one_smul] at h5
    have h6 := congrArg (thetaBdR (p := p)) h5
    have htheta_zsmul : ∀ (c : ℤ_[p]) (x : BdRPlus (p := p)),
        thetaBdR (p := p) (c • x) = c • thetaBdR (p := p) x := fun c x => by
      rw [Algebra.smul_def, Algebra.smul_def, map_mul,
        IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (BdRPlus (p := p)), AlgHom.commutes,
        ← IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] ℂ_[p]]
    rw [htheta_zsmul, map_sum] at h6
    rw [h6]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, thetaBdR_smul]
    congr 1
    exact (AlgHom.commutes (thetaBdR (p := p)) (N g i k)).symm
  -- Apply `New.Period.le_of_hodgeTate_stable` to `W := ker (Ptilde.map thetaBdR).mulVecLin` and `W' := ⊥`.
  let Q : Matrix (Fin d) (Fin d) ℂ_[p] := Ptilde.map (thetaBdR (p := p))
  have hker_bot : LinearMap.ker Q.mulVecLin ≤ ⊥ := by
    let F : Filter (Gp p) := Filter.map (OverGp.toGp (Γ := Γ) (p := p)) ⊤
    have hF : nhds (1 : Gp p) ≤ F := by
      intro s hs
      simp only [F, Filter.mem_map, Filter.mem_top, Set.preimage_eq_univ_iff] at hs
      exact Filter.mem_of_superset (OverGp.isOpen_range.out.mem_nhds (one_mem _))
        (by rintro _ ⟨g, rfl⟩; exact hs ⟨g, rfl⟩)
    refine New.Period.le_of_hodgeTate_stable hF (fun j : Fin d => -(w j : ℤ))
      (LinearMap.ker Q.mulVecLin) ⊥ ?_ ?_
    · intro a ha
      rw [Filter.eventually_map]
      filter_upwards with g
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at ha ⊢
      rw [(hHT_frame g).mulVec_twist a, ha, smul_zero, Matrix.mulVec_zero]
    · intro a k ha_mem _ ha_wt hak ha_fix
      exfalso
      have ha_loc : ∀ j : Fin d, a j ∈ localFieldOf (p := p) Γ := fun j => by
        rw [mem_localFieldOf]
        intro g
        have hf := ha_fix j
        rw [Filter.eventually_map] at hf
        exact Filter.eventually_top.mp hf g
      choose b hb using fun j : Fin d => hunram (a j) (ha_loc j)
      have hbk : b k = 1 := by
        apply Subtype.ext
        apply FaithfulSMul.algebraMap_injective (Bmax (p := p)) (BdR (p := p))
        rw [hb k, hak, map_one, OneMemClass.coe_one, map_one]
      let v : Dcris (p := p) ρ := ∑ j : Fin d, b j • bD j
      have hv_fil : v ∈ Dcris.hodgeFil (p := p) ρ ((w k + 1 : ℕ) : ℤ) := by
        show periodTensorMap (Bmax (p := p)) (BdR (p := p)) LinearMap.id v.1 ∈
          BdRHodgeFil (p := p) (T := T) ((w k + 1 : ℕ) : ℤ)
        rw [heB_fil v.1 ((w k + 1 : ℕ) : ℤ)]
        intro i
        have hrepr : eB.repr v.1 i = ∑ j : Fin d, (b j).1 * P i j := by
          have hv1 : v.1 = ∑ j : Fin d, (b j).1 • (bD j).1 := by
            rw [AddSubmonoidClass.coe_finsetSum]; rfl
          rw [hv1, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
        rw [hrepr, map_sum]
        let yi : BdRPlus (p := p) := ∑ j : Fin d, algebraMap (PadicAlgCl p) (BdRPlus (p := p)) (a j) * Ptilde i j
        have hsum_eq : ∑ j : Fin d, algebraMap (Bmax (p := p)) (BdR (p := p)) ((b j).1 * P i j) =
            algebraMap (BdRPlus (p := p)) (BdR (p := p)) yi *
              ((tUnit (p := p) ^ (w k : ℤ) : (BdR (p := p))ˣ) : BdR (p := p)) := by
          rw [map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_mul, hb j, hPtilde i j, map_mul,
            ← IsScalarTower.algebraMap_apply (PadicAlgCl p) (BdRPlus (p := p)) (BdR (p := p)), mul_assoc]
          rcases ha_wt j with hwk | ha0
          · have hwk' : B.weight ((finCongr hBrank).symm j) = w k := by
              change w j = w k; omega
            rw [hwk']
          · rw [ha0, map_zero, zero_mul, zero_mul]
        rw [hsum_eq]
        have hyi_theta : thetaBdR (p := p) yi = 0 := by
          simp only [yi, map_sum, map_mul, thetaBdR_algebraMap_padicAlgCl]
          have hqa := congrFun ha_mem i
          simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
            Pi.zero_apply, Q, Matrix.map_apply, Function.comp_apply] at hqa
          rw [← hqa]
          refine Finset.sum_congr rfl fun j _ => mul_comm _ _
        have hyi_fil1 : algebraMap (BdRPlus (p := p)) (BdR (p := p)) yi ∈ New.Period.hodgeFil (p := p) 1 :=
          New.Period.algebraMap_mem_hodgeFil_one_iff.mpr hyi_theta
        have ht_fil : ((tUnit (p := p) ^ (w k : ℤ) : (BdR (p := p))ˣ) : BdR (p := p)) ∈
            New.Period.hodgeFil (p := p) (w k : ℤ) := by
          rw [New.Period.mem_hodgeFil]; exact ⟨1, by simp⟩
        have hmul := New.Period.mul_mem_hodgeFil hyi_fil1 ht_fil
        have hexp : (1 : ℤ) + (w k : ℤ) = ((w k + 1 : ℕ) : ℤ) := by omega
        rw [hexp] at hmul
        exact hmul
      have hv_span : v ∈ Submodule.span (BmaxFixed (p := p) Γ)
          (B.basis '' { l : Fin B.rank | w k + 1 ≤ B.weight l }) := by
        rw [← B.fil_eq_span (w k + 1)]
        exact hv_fil
      have hcoord_zero : bD.repr v k = 0 := by
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hv_span
        · rintro _ ⟨l, hl, rfl⟩
          have hl_eq : B.basis l = bD (finCongr hBrank l) := by
            simp [bD, Module.Basis.reindex_apply]
          rw [hl_eq, bD.repr_self, Finsupp.single_apply]
          split_ifs with hlk
          · exfalso
            have hw_eq : w k = B.weight l := by
              simp [w, ← hlk]
            have hle : w k + 1 ≤ B.weight l := hl
            omega
          · rfl
        · rw [map_zero, Finsupp.zero_apply]
        · intro x y _ _ hx hy; rw [map_add, Finsupp.add_apply, hx, hy, add_zero]
        · intro c x _ hx; rw [map_smul, Finsupp.smul_apply, hx, smul_zero]
      have hcoord_one : bD.repr v k = 1 := by
        simp only [v, basis_repr_sum_smul, hbk]
      exact one_ne_zero (hcoord_one.symm.trans hcoord_zero)
  have hQ_det_ne : Q.det ≠ 0 := by
    intro h0
    obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have hmem : v ∈ LinearMap.ker Q.mulVecLin := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]; exact hv0
    exact hv_ne ((Submodule.mem_bot ℂ_[p]).mp (hker_bot hmem))
  rw [BdRPlus.isUnit_iff]
  have hmap : thetaBdR (p := p) Ptilde.det = Q.det :=
    RingHom.map_det (thetaBdR (p := p)).toRingHom Ptilde
  rw [hmap]
  exact hQ_det_ne

private lemma Dcris.tH_eq_finrank_mul_sum_weight
    (ρ : Representation ℤ_[p] Γ T)
    (hfil_zero : Dcris.hodgeFil (p := p) ρ 0 = ⊤)
    (hfil_top : Dcris.hodgeFil (p := p) ρ ((p - 1 : ℕ) : ℤ) = ⊥)
    [FiniteDimensional ℚ_[p] (Dcris (p := p) ρ)]
    [FiniteDimensional ℚ_[p] (BmaxFixed (p := p) Γ)]
    {d : ℕ}
    (B : FieldAdaptedBasis (K := BmaxFixed (p := p) Γ) (V := Dcris (p := p) ρ) p
      (fun i : ℕ => Dcris.hodgeFil (p := p) ρ (i : ℤ)))
    (hBrank : B.rank = d) :
    (Dcris.toFilteredPhiModule (p := p) ρ hfil_zero hfil_top).tH =
      Module.finrank ℚ_[p] (BmaxFixed (p := p) Γ) *
        ∑ j : Fin d, B.weight ((finCongr hBrank).symm j) := by
  let D := Dcris.toFilteredPhiModule (p := p) ρ hfil_zero hfil_top
  let f := Module.finrank ℚ_[p] (BmaxFixed (p := p) Γ)
  let filD : ℕ → Submodule (BmaxFixed (p := p) Γ) (Dcris (p := p) ρ) :=
    fun i => Dcris.hodgeFil (p := p) ρ (i : ℤ)
  have hanti_fil : Antitone filD :=
    fun _ _ hij => Dcris.hodgeFil_antitone (p := p) ρ (Int.ofNat_le.mpr hij)
  have hsum_w : ∑ j : Fin d, B.weight ((finCongr hBrank).symm j) = ∑ j : Fin B.rank, B.weight j :=
    Fintype.sum_equiv (finCongr hBrank).symm _ _ (fun _ => rfl)
  have hcard_sum : ∑ i ∈ Finset.Ico 1 (p - 1), (Finset.univ.filter fun j : Fin B.rank => i ≤ B.weight j).card =
      ∑ j : Fin B.rank, B.weight j := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hlt : B.weight j < p - 1 := B.weight_lt j
    have hfilt : (Finset.Ico 1 (p - 1)).filter (fun i => i ≤ B.weight j) = Finset.Ico 1 (B.weight j + 1) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_Ico]; omega
    rw [← Finset.card_filter, hfilt, Nat.card_Ico]; omega
  change D.tH = f * ∑ j : Fin d, B.weight ((finCongr hBrank).symm j)
  rw [hsum_w, ← hcard_sum, FilteredPhiModule.tH,
    sum_mul_finrank_gr_eq_sum_finrank_fil D.fil D.fil_antitone D.fil_top, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  let bK : Module.Basis (Fin f) ℚ_[p] (BmaxFixed (p := p) Γ) :=
    Module.finBasis ℚ_[p] (BmaxFixed (p := p) Γ)
  let bTower := bK.smulTower B.basis
  let S := { j : Fin B.rank // i ≤ B.weight j }
  let v : Fin f × S → D.fil i := fun ⟨a, j⟩ =>
    ⟨bK a • B.basis j.1, Submodule.smul_mem (filD i) (bK a) (hanti_fil j.2 (B.mem_fil j.1))⟩
  have hv_li : LinearIndependent ℚ_[p] v := by
    refine LinearIndependent.of_comp (D.fil i).subtype ?_
    have hcomp : ((D.fil i).subtype ∘ v) = fun p_idx : Fin f × S => bTower (p_idx.1, p_idx.2.1) := by
      funext ⟨a, j⟩; simp [v, bTower, Module.Basis.smulTower_apply]
    rw [hcomp]
    exact bTower.linearIndependent.comp _ (fun ⟨a₁, j₁⟩ ⟨a₂, j₂⟩ h =>
      Prod.ext (Prod.mk.inj h).1 (Subtype.ext (Prod.mk.inj h).2))
  have hv_span : ⊤ ≤ Submodule.span ℚ_[p] (Set.range v) := by
    intro x _
    have hx_span : x.1 ∈ Submodule.span (BmaxFixed (p := p) Γ)
        (B.basis '' { l : Fin B.rank | i ≤ B.weight l }) := by
      rw [← B.fil_eq_span i]; exact x.2
    have hx_eq : x = ∑ l : S, ∑ a : Fin f, bK.repr (B.basis.repr x.1 l.1) a • v (a, l) := by
      apply Subtype.ext
      rw [AddSubmonoidClass.coe_finsetSum]
      have hx_repr : x.1 = ∑ l : S, B.basis.repr x.1 l.1 • B.basis l.1 := by
        conv_lhs => rw [← B.basis.sum_repr x.1]
        rw [← Finset.sum_subtype (Finset.univ.filter fun l : Fin B.rank => i ≤ B.weight l)
          (by simp) (fun l => B.basis.repr x.1 l • B.basis l)]
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun l _ hl => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
        have h0 : B.basis.repr x.1 l = 0 := by
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hx_span
          · rintro _ ⟨l', hl', rfl⟩
            rw [B.basis.repr_self, Finsupp.single_apply]
            split_ifs with hll
            · subst hll; exact absurd hl' hl
            · rfl
          · simp
          · intro _ _ _ _ h1 h2; rw [map_add, Finsupp.add_apply, h1, h2, add_zero]
          · intro _ _ _ h1; rw [map_smul, Finsupp.smul_apply, h1, smul_zero]
        rw [h0, zero_smul]
      conv_lhs => rw [hx_repr]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [AddSubmonoidClass.coe_finsetSum]
      conv_lhs => rw [← bK.sum_repr (B.basis.repr x.1 l.1), Finset.sum_smul]
      refine Finset.sum_congr rfl fun a _ => ?_
      change (bK.repr (B.basis.repr x.1 l.1) a • bK a) • B.basis l.1 =
        bK.repr (B.basis.repr x.1 l.1) a • (bK a • B.basis l.1)
      rw [smul_assoc]
    rw [hx_eq]
    exact Submodule.sum_mem _ fun l _ => Submodule.sum_mem _ fun a _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨(a, l), rfl⟩)
  let bFi : Module.Basis (Fin f × S) ℚ_[p] (D.fil i) := Module.Basis.mk hv_li hv_span
  rw [Module.finrank_eq_card_basis bFi, Fintype.card_prod, Fintype.card_fin, Fintype.card_subtype]

private lemma periodMatrix_det_unit_and_frob
    (ρ : Representation ℤ_[p] Γ T) (hcris : IsCrystalline (p := p) ρ)
    (hunram : O5ChartFree.IsUnramifiedBaseCF (p := p) Γ)
    (hfil_zero : Dcris.hodgeFil (p := p) ρ 0 = ⊤)
    (hfil_top : Dcris.hodgeFil (p := p) ρ ((p - 1 : ℕ) : ℤ) = ⊥)
    [FiniteDimensional ℚ_[p] (Dcris (p := p) ρ)]
    [FiniteDimensional ℚ_[p] (BmaxFixed (p := p) Γ)]
    [FiniteDimensional (BmaxFixed (p := p) Γ) (Dcris (p := p) ρ)]
    {d : ℕ} (bD : Module.Basis (Fin d) (BmaxFixed (p := p) Γ) (Dcris (p := p) ρ))
    (eB : Module.Basis (Fin d) (Bmax (p := p)) (Bmax (p := p) ⊗[ℤ_[p]] T))
    (heB_frob : ∀ i, tensorAction (R := ℤ_[p]) (Bmax (p := p)) ((Multiplicative.ofAdd 1, 1) : FrobGal (p := p)) 1 (eB i) = eB i) :
    let P : Matrix (Fin d) (Fin d) (Bmax (p := p)) := fun i j => eB.repr (bD j).1 i
    ∃ a : BmaxFixed (p := p) Γ,
      IsUnit P.det ∧
      frobEnd P.det = a.1 * P.det ∧
      LinearMap.det (Dcris.toFilteredPhiModule (p := p) ρ hfil_zero hfil_top).frob =
        (LinearMap.det (BmaxFixed.frob (p := p) Γ).toLinearMap) ^ d * Algebra.norm ℚ_[p] a := by
  intro P
  let A : Matrix (Fin d) (Fin d) (BmaxFixed (p := p) Γ) :=
    fun i j => bD.repr (Dcris.frob (p := p) ρ (bD j)) i
  let eComp := Dcris.compEquiv_of_isCrystalline (p := p) ρ hcris hunram
  let bD_Bmax : Module.Basis (Fin d) (Bmax (p := p)) (Bmax (p := p) ⊗[ℤ_[p]] T) :=
    (bD.baseChange (Bmax (p := p))).map eComp
  have hbD_Bmax_apply : ∀ j : Fin d, bD_Bmax j = (bD j).1 := fun j => by
    simp [bD_Bmax, eComp, Dcris.compEquiv_of_isCrystalline, Module.Basis.baseChange_apply,
      Dcris.compMap, one_smul]
  have hP_unit : IsUnit P := by
    have hP_toMat : P = LinearMap.toMatrix bD_Bmax eB LinearMap.id := by
      funext i j; simp [P, LinearMap.toMatrix_apply, hbD_Bmax_apply]
    rw [hP_toMat]
    exact isUnit_iff_exists_inv.mpr ⟨LinearMap.toMatrix eB bD_Bmax LinearMap.id, by
      rw [← LinearMap.toMatrix_comp, LinearMap.comp_id, LinearMap.toMatrix_id]⟩
  have hδ_unit : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP_unit
  have hP_frob : P.map frobEnd = P * A.map Subtype.val := by
    funext i j
    simp only [Matrix.map_apply, Matrix.mul_apply]
    have h1 : tensorAction (R := ℤ_[p]) (Bmax (p := p)) ((Multiplicative.ofAdd 1, 1) : FrobGal (p := p)) 1 (bD j).1 =
        (Dcris.frob (p := p) ρ (bD j)).1 := rfl
    have h2 : (Dcris.frob (p := p) ρ (bD j)).1 = ∑ k : Fin d, (A k j).1 • (bD k).1 := by
      conv_lhs => rw [← bD.sum_repr (Dcris.frob (p := p) ρ (bD j))]
      rw [AddSubmonoidClass.coe_finsetSum]
      refine Finset.sum_congr rfl fun k _ => rfl
    have h3 : tensorAction (R := ℤ_[p]) (Bmax (p := p)) ((Multiplicative.ofAdd 1, 1) : FrobGal (p := p)) 1 (bD j).1 =
        ∑ l : Fin d, frobEnd (P l j) • eB l := by
      conv_lhs => rw [← eB.sum_repr (bD j).1]
      rw [map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      have hact_smul : ∀ (b : Bmax (p := p)) (x : Bmax (p := p) ⊗[ℤ_[p]] T),
          tensorAction (R := ℤ_[p]) (Bmax (p := p)) ((Multiplicative.ofAdd 1, 1) : FrobGal (p := p)) 1 (b • x) =
            frobEnd b • tensorAction (R := ℤ_[p]) (Bmax (p := p)) ((Multiplicative.ofAdd 1, 1) : FrobGal (p := p)) 1 x := by
        intro b x
        induction x using TensorProduct.inductionOn with
        | tmul c t =>
          change (frobEnd (b * c)) ⊗ₜ[ℤ_[p]] t = frobEnd b • (frobEnd c ⊗ₜ[ℤ_[p]] t)
          rw [map_mul, TensorProduct.smul_tmul', smul_eq_mul]
        | add x₁ x₂ hx₁ hx₂ => rw [smul_add, map_add, map_add, smul_add, hx₁, hx₂]
      rw [hact_smul, heB_frob l]
    have h4 : ∑ l : Fin d, frobEnd (P l j) • eB l = ∑ k : Fin d, (A k j).1 • (bD k).1 :=
      h3.symm.trans (h1.trans h2)
    have h5 := congrArg (fun x => eB.repr x i) h4
    rw [basis_repr_sum_smul] at h5
    rw [h5, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  refine ⟨A.det, hδ_unit, ?_, ?_⟩
  · have h1 := congrArg Matrix.det hP_frob
    rw [Matrix.det_mul] at h1
    have hL : (P.map frobEnd).det = frobEnd P.det := by
      change (frobEnd.mapMatrix P).det = _
      exact (RingHom.map_det _ P).symm
    have hR : (A.map Subtype.val).det = A.det.1 := by
      change ((BmaxFixed (p := p) Γ).val.toRingHom.mapMatrix A).det = _
      exact (RingHom.map_det _ A).symm
    rw [hL, hR, mul_comm] at h1
    exact h1
  · exact det_semilinear_frob_eq (p := p) (Γ := Γ) (V := Dcris (p := p) ρ)
      bD (Dcris.frob (p := p) ρ) (Dcris.frobQp (p := p) ρ) (fun _ => rfl)

set_option maxHeartbeats 400000 in
private lemma Dcris.tN_eq_tH_of_isCrystalline_nontrivial
    (ρ : Representation ℤ_[p] Γ T) (hcris : IsCrystalline (p := p) ρ)
    (hfil_zero : Dcris.hodgeFil (p := p) ρ 0 = ⊤)
    (hfil_top : Dcris.hodgeFil (p := p) ρ ((p - 1 : ℕ) : ℤ) = ⊥)
    (hunram : IsUnramifiedBase (p := p) Γ)
    [FiniteDimensional ℚ_[p] (Dcris (p := p) ρ)]
    [FiniteDimensional ℚ_[p] (BmaxFixed (p := p) Γ)]
    [FiniteDimensional (BmaxFixed (p := p) Γ) (Dcris (p := p) ρ)] :
    (Dcris.toFilteredPhiModule (p := p) ρ hfil_zero hfil_top).tN =
      ((Dcris.toFilteredPhiModule (p := p) ρ hfil_zero hfil_top).tH : ℤ) := by
  let D := Dcris.toFilteredPhiModule (p := p) ρ hfil_zero hfil_top
  let f := Module.finrank ℚ_[p] (BmaxFixed (p := p) Γ)
  let d := Module.finrank (BmaxFixed (p := p) Γ) (Dcris (p := p) ρ)
  -- Step 1: Adapted `K₀`-basis `B` of `Dcris ρ`, and rational basis `(eT, eB)`.
  obtain ⟨B⟩ := exists_fieldAdaptedBasis (p := p) (K := BmaxFixed (p := p) Γ) (V := Dcris (p := p) ρ)
    (fun i : ℕ => Dcris.hodgeFil (p := p) ρ (i : ℤ))
    hfil_zero hfil_top
    (fun _ _ hij => Dcris.hodgeFil_antitone (p := p) ρ (Int.ofNat_le.mpr hij))
  have hBrank : B.rank = d := by
    have := Module.finrank_eq_card_basis B.basis
    rw [Fintype.card_fin] at this
    exact this.symm
  let bD : Module.Basis (Fin d) (BmaxFixed (p := p) Γ) (Dcris (p := p) ρ) :=
    B.basis.reindex (finCongr hBrank)
  let w : Fin d → ℕ := fun j => B.weight ((finCongr hBrank).symm j)
  have hbD_fil : ∀ j : Fin d, bD j ∈ Dcris.hodgeFil (p := p) ρ (w j : ℤ) := fun j => by
    simpa [bD, w, Module.Basis.reindex_apply] using B.mem_fil ((finCongr hBrank).symm j)
  -- Express `D.tH = f * ∑ j, w j` via `Dcris.tH_eq_finrank_mul_sum_weight`.
  have htH_eq : D.tH = f * ∑ j : Fin d, w j :=
    Dcris.tH_eq_finrank_mul_sum_weight ρ hfil_zero hfil_top B hBrank
  -- Step 2: Rational basis `(eT, eB)` and period matrix `P : Matrix (Fin d) (Fin d) Bmax`.
  obtain ⟨eT, eB, heB_eq, heB_frob, heB_fil⟩ := Dcris.exists_rational_basis_of_isCrystalline (p := p) ρ hcris hunram
  let P : Matrix (Fin d) (Fin d) (Bmax (p := p)) := fun i j => eB.repr (bD j).1 i
  obtain ⟨a, hδ_unit, hδ_frob, hdetQp⟩ :=
    periodMatrix_det_unit_and_frob ρ hcris hunram hfil_zero hfil_top bD eB heB_frob
  let δ : Bmax (p := p) := P.det
  obtain ⟨δ_inv, hδ_mul_inv⟩ : ∃ δ_inv : Bmax (p := p), δ * δ_inv = 1 :=
    hδ_unit.exists_right_inv
  have hδ_inv_ne : δ_inv ≠ 0 := fun h0 => one_ne_zero (by rw [← hδ_mul_inv, h0, mul_zero])
  have ha_ne : a ≠ 0 := by
    intro h0
    have h1 : frobEnd δ = 0 := by rw [hδ_frob, h0, ZeroMemClass.coe_zero, zero_mul]
    have h2 : frobEnd (δ * δ_inv) = 0 := by rw [map_mul, h1, zero_mul]
    rw [hδ_mul_inv, map_one] at h2
    exact one_ne_zero h2
  have hδ_inv_frob : frobEnd δ_inv = (a⁻¹).1 * δ_inv := by
    have h1 : frobEnd (δ * δ_inv) = 1 := by rw [hδ_mul_inv, map_one]
    rw [map_mul, hδ_frob] at h1
    have h2 : a.1 * (δ * frobEnd δ_inv) = 1 := by rw [← mul_assoc]; exact h1
    have h3 : (a⁻¹).1 * (a.1 * (δ * frobEnd δ_inv)) = (a⁻¹).1 := by
      rw [h2, mul_one]
    have hinv : (a⁻¹).1 * a.1 = 1 := by
      change (a⁻¹ * a).1 = 1
      rw [inv_mul_cancel₀ ha_ne]; rfl
    rw [← mul_assoc, hinv, one_mul] at h3
    have h4 : δ_inv * (δ * frobEnd δ_inv) = δ_inv * (a⁻¹).1 := congrArg (δ_inv * ·) h3
    rw [← mul_assoc, mul_comm δ_inv δ, hδ_mul_inv, one_mul, mul_comm] at h4
    exact h4
  -- `D.tN = val(Norm(a))`.
  have htN_eq : D.tN = Padic.valuation (Algebra.norm ℚ_[p] a) := by
    have hnorm_ne : Algebra.norm ℚ_[p] a ≠ 0 := bmaxFixed_norm_ne_zero ha_ne
    have hpow_ne : (LinearMap.det (BmaxFixed.frob (p := p) Γ).toLinearMap) ^ d ≠ 0 :=
      pow_ne_zero d (BmaxFixed.det_frob_ne_zero (p := p) (Γ := Γ))
    rw [FilteredPhiModule.tN, hdetQp, Padic.valuation_mul hpow_ne hnorm_ne,
      Padic.valuation_pow _ _, BmaxFixed.padic_val_det_frob_eq_zero, mul_zero, zero_add]
  -- Step 3: Lift `P i j` to `P̃ i j : BdRPlus` via `P i j = P̃ i j * t^{w j}`.
  have hP_fil : ∀ i j : Fin d,
      algebraMap (Bmax (p := p)) (BdR (p := p)) (P i j) ∈ New.Period.hodgeFil (p := p) (w j : ℤ) := by
    intro i j
    exact (heB_fil (bD j).1 (w j : ℤ)).mp (hbD_fil j) i
  have hP_lift : ∀ i j : Fin d, ∃ y : BdRPlus (p := p),
      algebraMap (Bmax (p := p)) (BdR (p := p)) (P i j) =
        algebraMap (BdRPlus (p := p)) (BdR (p := p)) y *
          ((tUnit (p := p) ^ (w j : ℤ) : (BdR (p := p))ˣ) : BdR (p := p)) := by
    intro i j
    have hmem := hP_fil i j
    rw [New.Period.mem_hodgeFil] at hmem
    rcases hmem with ⟨y, hy⟩
    exact ⟨y, hy.symm⟩
  obtain ⟨Ptilde, hPtilde⟩ : ∃ Ptilde : Matrix (Fin d) (Fin d) (BdRPlus (p := p)),
      ∀ i j : Fin d,
        algebraMap (Bmax (p := p)) (BdR (p := p)) (P i j) =
          algebraMap (BdRPlus (p := p)) (BdR (p := p)) (Ptilde i j) *
            ((tUnit (p := p) ^ (w j : ℤ) : (BdR (p := p))ˣ) : BdR (p := p)) :=
    ⟨fun i j => (hP_lift i j).choose, fun i j => (hP_lift i j).choose_spec⟩
  -- Shared determinant identity `δ = Ptilde.det * t^{∑ w j}` in `B_dR`.
  have hdet_eq : algebraMap (Bmax (p := p)) (BdR (p := p)) δ =
      algebraMap (BdRPlus (p := p)) (BdR (p := p)) Ptilde.det *
        ((tUnit (p := p) ^ ((∑ j : Fin d, w j : ℕ) : ℤ) : (BdR (p := p))ˣ) : BdR (p := p)) := by
    have hmat : P.map (algebraMap (Bmax (p := p)) (BdR (p := p))) =
        Ptilde.map (algebraMap (BdRPlus (p := p)) (BdR (p := p))) *
          Matrix.diagonal (fun j : Fin d => ((tUnit (p := p) ^ (w j : ℤ) : (BdR (p := p))ˣ) : BdR (p := p))) := by
      funext i j
      simp only [Matrix.map_apply, Matrix.mul_diagonal, hPtilde i j]
    have hdet := congrArg Matrix.det hmat
    rw [Matrix.det_mul, Matrix.det_diagonal] at hdet
    have hL : (P.map (algebraMap (Bmax (p := p)) (BdR (p := p)))).det =
        algebraMap (Bmax (p := p)) (BdR (p := p)) δ :=
      (RingHom.map_det (algebraMap (Bmax (p := p)) (BdR (p := p))) P).symm
    have hR1 : (Ptilde.map (algebraMap (BdRPlus (p := p)) (BdR (p := p)))).det =
        algebraMap (BdRPlus (p := p)) (BdR (p := p)) Ptilde.det :=
      (RingHom.map_det (algebraMap (BdRPlus (p := p)) (BdR (p := p))) Ptilde).symm
    have hR2 : ∏ j : Fin d, ((tUnit (p := p) ^ (w j : ℤ) : (BdR (p := p))ˣ) : BdR (p := p)) =
        ((tUnit (p := p) ^ ((∑ j : Fin d, w j : ℕ) : ℤ) : (BdR (p := p))ˣ) : BdR (p := p)) := by
      simp only [zpow_natCast, Units.val_pow_eq_pow_val, Finset.prod_pow_eq_pow_sum]
    rw [hL, hR1, hR2] at hdet
    exact hdet
  -- Step 4: `t_H(D) ≤ t_N(D)` directly from `δ ∈ hodgeFil (∑ w j)`.
  have hδ_fil : algebraMap (Bmax (p := p)) (BdR (p := p)) δ ∈
      New.Period.hodgeFil (p := p) ((∑ j : Fin d, w j : ℕ) : ℤ) := by
    rw [hdet_eq, New.Period.mem_hodgeFil]
    exact ⟨Ptilde.det, rfl⟩
  have hle_tN' : (D.tH : ℤ) ≤ D.tN := by
    rw [htH_eq, htN_eq]
    by_contra hlt
    push Not at hlt
    have hlt' : Padic.valuation (Algebra.norm ℚ_[p] a) <
        (Module.finrank ℚ_[p] (BmaxFixed (p := p) Γ) : ℤ) * ((∑ j : Fin d, w j : ℕ) : ℤ) := by
      simpa [f, Nat.cast_mul] using hlt
    exact hδ_unit.ne_zero
      (Bmax.eq_zero_of_frobEnd_eq_bmaxFixed_mul_of_mem_hodgeFil ha_ne hlt' hδ_frob hδ_fil)
  -- Step 5: `IsUnit Ptilde.det` in `BdRPlus` via `isUnit_det_Ptilde_of_isUnramifiedBase`.
  have hPtilde_det_unit : IsUnit Ptilde.det :=
    isUnit_det_Ptilde_of_isUnramifiedBase ρ hunram B hBrank eT eB heB_eq heB_fil Ptilde hPtilde
  -- Step 6: Deduce `δ_inv ∈ hodgeFil (-∑ w j)` and hence `D.tN ≤ D.tH`.
  have hδ_inv_fil : algebraMap (Bmax (p := p)) (BdR (p := p)) δ_inv ∈
      New.Period.hodgeFil (p := p) (-((∑ j : Fin d, w j : ℕ) : ℤ)) := by
    obtain ⟨u_inv, hu_mul_inv⟩ : ∃ u_inv : BdRPlus (p := p), Ptilde.det * u_inv = 1 :=
      hPtilde_det_unit.exists_right_inv
    have hinv_eq : algebraMap (Bmax (p := p)) (BdR (p := p)) δ_inv =
        algebraMap (BdRPlus (p := p)) (BdR (p := p)) u_inv *
          ((tUnit (p := p) ^ (-((∑ j : Fin d, w j : ℕ) : ℤ)) : (BdR (p := p))ˣ) : BdR (p := p)) := by
      have hnz : algebraMap (Bmax (p := p)) (BdR (p := p)) δ ≠ 0 := by
        intro h0
        exact hδ_unit.ne_zero
          (FaithfulSMul.algebraMap_injective (Bmax (p := p)) (BdR (p := p)) (by rw [h0, map_zero]))
      apply mul_left_cancel₀ hnz
      rw [← map_mul, hδ_mul_inv, map_one, hdet_eq]
      have hu : algebraMap (BdRPlus (p := p)) (BdR (p := p)) Ptilde.det *
          algebraMap (BdRPlus (p := p)) (BdR (p := p)) u_inv = 1 := by
        rw [← map_mul, hu_mul_inv, map_one]
      have ht : ((tUnit (p := p) ^ ((∑ j : Fin d, w j : ℕ) : ℤ) : (BdR (p := p))ˣ) : BdR (p := p)) *
          ((tUnit (p := p) ^ (-((∑ j : Fin d, w j : ℕ) : ℤ)) : (BdR (p := p))ˣ) : BdR (p := p)) = 1 := by
        rw [← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one]
      rw [mul_mul_mul_comm, hu, ht, mul_one]
    rw [hinv_eq, New.Period.mem_hodgeFil]
    exact ⟨u_inv, rfl⟩
  have hge_tN : D.tN ≤ (D.tH : ℤ) := by
    rw [htH_eq, htN_eq]
    by_contra hgt
    push Not at hgt
    have hnorm_inv : Padic.valuation (Algebra.norm ℚ_[p] a⁻¹) =
        -Padic.valuation (Algebra.norm ℚ_[p] a) := by
      have h1 : Algebra.norm ℚ_[p] a⁻¹ * Algebra.norm ℚ_[p] a = 1 := by
        rw [← map_mul, inv_mul_cancel₀ ha_ne, map_one]
      have hne1 : Algebra.norm ℚ_[p] a⁻¹ ≠ 0 := bmaxFixed_norm_ne_zero (inv_ne_zero ha_ne)
      have hne2 : Algebra.norm ℚ_[p] a ≠ 0 := bmaxFixed_norm_ne_zero ha_ne
      have hval := congrArg Padic.valuation h1
      rw [Padic.valuation_mul hne1 hne2, Padic.valuation_one] at hval
      omega
    have hlt' : Padic.valuation (Algebra.norm ℚ_[p] a⁻¹) <
        (Module.finrank ℚ_[p] (BmaxFixed (p := p) Γ) : ℤ) * (-((∑ j : Fin d, w j : ℕ) : ℤ)) := by
      rw [hnorm_inv, mul_neg]
      have : ((f * ∑ j : Fin d, w j : ℕ) : ℤ) =
          (Module.finrank ℚ_[p] (BmaxFixed (p := p) Γ) : ℤ) * ((∑ j : Fin d, w j : ℕ) : ℤ) := by
        simp [f, Nat.cast_mul]
      linarith
    exact hδ_inv_ne
      (Bmax.eq_zero_of_frobEnd_eq_bmaxFixed_mul_of_mem_hodgeFil (inv_ne_zero ha_ne) hlt' hδ_inv_frob hδ_inv_fil)
  exact le_antisymm hge_tN hle_tN'

private lemma FilteredPhiModule.tN_eq_tH_of_subsingleton
    (D : FilteredPhiModule p) [Subsingleton D.Carrier] :
    D.tN = (D.tH : ℤ) := by
  have hdet1 : LinearMap.det D.frob = 1 := LinearMap.det_eq_one_of_subsingleton D.frob
  have htN0 : D.tN = 0 := by rw [FilteredPhiModule.tN, hdet1, Padic.valuation_one]
  have htH0 : D.tH = 0 := by
    rw [FilteredPhiModule.tH]
    apply Finset.sum_eq_zero
    intro i _
    have _ : Subsingleton (D.gr i) := (Submodule.Quotient.mk_surjective _).subsingleton
    rw [Module.finrank_zero_of_subsingleton, mul_zero]
  rw [htN0, htH0]; rfl

/-- **Full Newton–Hodge Equality (`t_N(D) = t_H(D)`) for Crystalline Representations over
Unramified Base Fields `K = K₀`**:
Uses an adapted `K₀`-basis `B`, the rational `ℚ_[p]`-basis `(eT, eB)`, and
`New.Period.le_of_hodgeTate_stable` to show that the leading `B_dR⁺`-period matrix `P̃` is
invertible over `B_dR⁺`, hence `δ⁻¹ ∈ Fil^{-t_H} B_dR`, yielding `t_N(D) ≤ t_H(D)` and thus
`t_N(D) = t_H(D)`. -/
theorem Dcris.tN_eq_tH_of_isCrystalline
    (ρ : Representation ℤ_[p] Γ T) (hcris : IsCrystalline (p := p) ρ)
    (hfil_zero : Dcris.hodgeFil (p := p) ρ 0 = ⊤)
    (hfil_top : Dcris.hodgeFil (p := p) ρ ((p - 1 : ℕ) : ℤ) = ⊥)
    (hunram : IsUnramifiedBase (p := p) Γ)
    [FiniteDimensional ℚ_[p] (Dcris (p := p) ρ)] :
    (Dcris.toFilteredPhiModule (p := p) ρ hfil_zero hfil_top).tN =
      ((Dcris.toFilteredPhiModule (p := p) ρ hfil_zero hfil_top).tH : ℤ) := by
  by_cases hsub : Subsingleton (Dcris (p := p) ρ)
  · exact @FilteredPhiModule.tN_eq_tH_of_subsingleton p hp
      (Dcris.toFilteredPhiModule (p := p) ρ hfil_zero hfil_top) hsub
  · have _ : Nontrivial (Dcris (p := p) ρ) := not_subsingleton_iff_nontrivial.mp hsub
    have _ : FiniteDimensional ℚ_[p] (BmaxFixed (p := p) Γ) :=
      BmaxFixed.finiteDimensional_of_nontrivial (p := p) ρ
    have _ : FiniteDimensional (BmaxFixed (p := p) Γ) (Dcris (p := p) ρ) :=
      Module.Finite.of_restrictScalars_finite ℚ_[p] (BmaxFixed (p := p) Γ) (Dcris (p := p) ρ)
    exact Dcris.tN_eq_tH_of_isCrystalline_nontrivial ρ hcris hfil_zero hfil_top hunram

end FullEquality

/-! ============================================================================================
## Section 6: Main Theorems
============================================================================================ -/

section MainTheorems

variable {p : ℕ} [hp : ThePrime p] {Γ : Type*} [Group Γ] [OverGp Γ p]
variable {T : Type*} [AddCommGroup T] [Module ℤ_[p] T]

/-- **Fontaine's Weak Admissibility Theorem (`IsCrystalline ρ → IsWeaklyAdmissible (D_cris ρ)`)**:
Holds for every crystalline representation `ρ` of arbitrary finite rank `d` over any unramified
base field `K = K₀` (`IsUnramifiedBase Γ`) with Hodge–Tate weights in `[0, p - 2]`. -/
theorem Dcris.isWeaklyAdmissible_of_isCrystalline
    (ρ : Representation ℤ_[p] Γ T) (hcris : IsCrystalline (p := p) ρ)
    (hfil_zero : Dcris.hodgeFil (p := p) ρ 0 = ⊤)
    (hfil_top : Dcris.hodgeFil (p := p) ρ ((p - 1 : ℕ) : ℤ) = ⊥)
    (hunram : IsUnramifiedBase (p := p) Γ)
    [FiniteDimensional ℚ_[p] (Dcris (p := p) ρ)] :
    (Dcris.toFilteredPhiModule (p := p) ρ hfil_zero hfil_top).IsWeaklyAdmissible := by
  refine ⟨?_, ?_, ?_⟩
  · exact Dcris.det_frobQp_ne_zero_of_isCrystalline ρ hcris hunram
  · exact Dcris.tN_eq_tH_of_isCrystalline ρ hcris hfil_zero hfil_top hunram
  · intro W hW
    exact Dcris.tH_le_tN_of_Qp_submodule ρ hcris hunram hfil_zero hfil_top W hW

/-- **Fontaine Weak Admissibility over `ℚ_[p]`** (whenever `toGp` is surjective,
in particular for `Γ = Gp p`). -/
theorem Dcris.isWeaklyAdmissible_of_isCrystalline_of_surjective_toGp
    (ρ : Representation ℤ_[p] Γ T) (hcris : IsCrystalline (p := p) ρ)
    (hfil_zero : Dcris.hodgeFil (p := p) ρ 0 = ⊤)
    (hfil_top : Dcris.hodgeFil (p := p) ρ ((p - 1 : ℕ) : ℤ) = ⊥)
    (hsurj : Function.Surjective (OverGp.toGp (Γ := Γ) (p := p)))
    [FiniteDimensional ℚ_[p] (Dcris (p := p) ρ)] :
    (Dcris.toFilteredPhiModule (p := p) ρ hfil_zero hfil_top).IsWeaklyAdmissible :=
  Dcris.isWeaklyAdmissible_of_isCrystalline ρ hcris hfil_zero hfil_top
    (isUnramifiedBase_of_surjective_toGp hsurj)

/-- **Existence of Strongly Divisible Lattices in `D_cris(ρ)`**:
Combines Fontaine's Weak Admissibility Theorem (`Dcris.isWeaklyAdmissible_of_isCrystalline`)
with Laffaille's theorem (`LaffailleBoundedness.Dcris.exists_isStronglyDivisible_of_isWeaklyAdmissible`). -/
theorem Dcris.exists_isStronglyDivisible_of_isCrystalline
    (ρ : Representation ℤ_[p] Γ T) (hcris : IsCrystalline (p := p) ρ)
    (hfil_zero : Dcris.hodgeFil (p := p) ρ 0 = ⊤)
    (hfil_top : Dcris.hodgeFil (p := p) ρ ((p - 1 : ℕ) : ℤ) = ⊥)
    (hunram : IsUnramifiedBase (p := p) Γ)
    [FiniteDimensional ℚ_[p] (Dcris (p := p) ρ)] :
    ∃ M : Submodule ℤ_[p] (Dcris (p := p) ρ),
      IsStronglyDivisible (p := p) ρ (Dcris.toCoeffSubmodule (p := p) ρ M) ∧ M.FG :=
  Dcris.exists_isStronglyDivisible_of_isWeaklyAdmissible ρ hfil_zero hfil_top
    (Dcris.isWeaklyAdmissible_of_isCrystalline ρ hcris hfil_zero hfil_top hunram)

/-- **Strongly Divisible Lattice Existence over `ℚ_[p]`** (surjective `toGp`). -/
theorem Dcris.exists_isStronglyDivisible_of_isCrystalline_of_surjective_toGp
    (ρ : Representation ℤ_[p] Γ T) (hcris : IsCrystalline (p := p) ρ)
    (hfil_zero : Dcris.hodgeFil (p := p) ρ 0 = ⊤)
    (hfil_top : Dcris.hodgeFil (p := p) ρ ((p - 1 : ℕ) : ℤ) = ⊥)
    (hsurj : Function.Surjective (OverGp.toGp (Γ := Γ) (p := p)))
    [FiniteDimensional ℚ_[p] (Dcris (p := p) ρ)] :
    ∃ M : Submodule ℤ_[p] (Dcris (p := p) ρ),
      IsStronglyDivisible (p := p) ρ (Dcris.toCoeffSubmodule (p := p) ρ M) ∧ M.FG :=
  Dcris.exists_isStronglyDivisible_of_isCrystalline ρ hcris hfil_zero hfil_top
    (isUnramifiedBase_of_surjective_toGp hsurj)

/-- **`IsCrystalline ρ ⟹ Projective gr^i(M / p^n M)`**. -/
theorem Dcris.exists_modPow_gr_projective_of_isCrystalline
    (ρ : Representation ℤ_[p] Γ T) (hcris : IsCrystalline (p := p) ρ)
    (hfil_zero : Dcris.hodgeFil (p := p) ρ 0 = ⊤)
    (hfil_top : Dcris.hodgeFil (p := p) ρ ((p - 1 : ℕ) : ℤ) = ⊥)
    (hunram : IsUnramifiedBase (p := p) Γ)
    [FiniteDimensional ℚ_[p] (Dcris (p := p) ρ)] :
    ∃ (M : Submodule ℤ_[p] (Dcris (p := p) ρ))
      (hL : (Dcris.toFilteredPhiModule (p := p) ρ hfil_zero hfil_top).laffailleOp M = M),
      M.FG ∧
      ∀ (n i : ℕ),
        let hM := Dcris.isStronglyDivisible_of_laffailleOp_eq ρ hfil_zero hfil_top M hL
        Module.Projective (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ n})
          (((hM.toFLModule).modPow
            (fun j x hx => hM.isSaturated_of_isIntegral j (p : ℤ_[p]) x
              (Nat.cast_ne_zero.mpr hp.out.ne_zero) hx) n).gr i) :=
  Dcris.exists_modPow_gr_projective_of_isWeaklyAdmissible ρ hfil_zero hfil_top
    (Dcris.isWeaklyAdmissible_of_isCrystalline ρ hcris hfil_zero hfil_top hunram)

end MainTheorems

/-! ============================================================================================
## Section 7: Examples (Rank 1 and Rank 2 over `Gp p`)
============================================================================================ -/

section ConcreteRegressions

variable {p : ℕ} [hp : ThePrime p]

/-- Canonical `OverGp (Gp p) p` instance via `MonoidHom.id (Gp p)` for the examples. -/
local instance instOverGpSelfWeakAdm : OverGp (Gp p) p where
  toGp := MonoidHom.id (Gp p)
  isOpen_range := ⟨by simp⟩

set_option maxHeartbeats 400000 in
/-- For any finite rank `d`, the trivial `Gp p`-representation on `Fin d → ℤ_[p]` is crystalline,
has Hodge–Tate weights all `0` (`hfil_zero`, `hfil_top`), has `dim_{ℚ_p} D_cris = d`, and is
weakly admissible with a finitely generated strongly divisible lattice. -/
theorem regression_trivial_fin_weaklyAdmissible (d : ℕ) :
    let ρ : Representation ℤ_[p] (Gp p) (Fin d → ℤ_[p]) := Representation.trivial ℤ_[p] (Gp p) (Fin d → ℤ_[p])
    ∃ (_ : IsCrystalline (p := p) ρ)
      (hfil_zero : Dcris.hodgeFil (p := p) ρ 0 = ⊤)
      (hfil_top : Dcris.hodgeFil (p := p) ρ ((p - 1 : ℕ) : ℤ) = ⊥)
      (_ : FiniteDimensional ℚ_[p] (Dcris (p := p) ρ)),
      Module.finrank ℚ_[p] (Dcris (p := p) ρ) = d ∧
      (Dcris.toFilteredPhiModule (p := p) ρ hfil_zero hfil_top).IsWeaklyAdmissible ∧
      ∃ M : Submodule ℤ_[p] (Dcris (p := p) ρ),
        IsStronglyDivisible (p := p) ρ (Dcris.toCoeffSubmodule (p := p) ρ M) ∧ M.FG := by
  intro ρ
  -- Standard `ℤ_[p]`-basis `eStd` of `Fin d → ℤ_[p]`, base-changed to `Bmax ⊗ (Fin d → ℤ_[p])`.
  let eStd : Module.Basis (Fin d) ℤ_[p] (Fin d → ℤ_[p]) := Pi.basisFun ℤ_[p] (Fin d)
  let eB : Module.Basis (Fin d) (Bmax (p := p)) (Bmax (p := p) ⊗[ℤ_[p]] (Fin d → ℤ_[p])) :=
    eStd.baseChange (Bmax (p := p))
  have heB_fix : ∀ (i : Fin d) (g : Gp p),
      tensorAction (R := ℤ_[p]) (Bmax (p := p)) g (ρ g) (eB i) = eB i := fun i g => by
    simp only [eB, Module.Basis.baseChange_apply]
    change (g • (1 : Bmax (p := p))) ⊗ₜ[ℤ_[p]] (eStd i) = (1 : Bmax (p := p)) ⊗ₜ[ℤ_[p]] (eStd i)
    rw [smul_one]
  -- 1. `IsCrystalline ρ`: every `eB i` is in `fixedPeriods ρ Bmax ⊤`.
  have hcris : IsCrystalline (p := p) ρ := by
    rw [IsCrystalline, IsAdmissible, eq_top_iff]
    intro x _
    rw [← eB.sum_repr x]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    refine Submodule.subset_span ?_
    exact Filter.eventually_top.mpr (heB_fix i)
  -- 2. Characterize `Dcris ρ`: `x ∈ Dcris ρ` iff every `eB.repr x i ∈ BmaxFixed (Gp p) = ℚ_[p]`.
  have hBmaxFixed_eq_Qp : ∀ b : Bmax (p := p), (∀ g : Gp p, g • b = b) →
      ∃ q : ℚ_[p], algebraMap ℚ_[p] (Bmax (p := p)) q = b := by
    intro b hb
    -- Let `b' : BmaxFixed (Gp p) := ⟨b, hb⟩`; it lies in `BdRPlus` by `BmaxFixed.mem_BdRPlus`.
    -- Since `θ(b')` is fixed by `Gp p` in `ℂ_p`, `θ(b') ∈ ℚ_p`.
    let b' : BmaxFixed (p := p) (Gp p) := ⟨b, hb⟩
    rcases BmaxFixed.mem_BdRPlus (p := p) (Γ := Gp p) b' with ⟨y, hy⟩
    -- `thetaBdR y ∈ ℂ_[p]` is fixed by all `g : Gp p`, hence in `localFieldOf (Gp p) = ℚ_[p]`.
    have htheta_fix : ∀ g : Gp p, g • thetaBdR (p := p) y = thetaBdR (p := p) y := fun g => by
      rw [← thetaBdR_smul]
      congr 1
      apply IsFractionRing.injective (BdRPlus (p := p)) (BdR (p := p))
      rw [show algebraMap (BdRPlus (p := p)) (BdR (p := p)) (g • y) =
            g • algebraMap (BdRPlus (p := p)) (BdR (p := p)) y from
          (smul_algebraMap_eq_algebraMap_smul g y).symm,
        hy, smul_algebraMap_eq_algebraMap_smul, hb g]
    obtain ⟨a, ha_loc, hya⟩ := (forall_smul_eq_iff_mem_localFieldOf (Gp p)).mp htheta_fix
    obtain ⟨q, rfl⟩ : ∃ q : ℚ_[p], algebraMap ℚ_[p] (PadicAlgCl p) q = a := by
      have hmem_bot : a ∈ (⊥ : IntermediateField ℚ_[p] (PadicAlgCl p)) :=
        (fixedFieldOf_fixingSubgroup (Γ := Gp p) (⊥ : IntermediateField ℚ_[p] (PadicAlgCl p))).le
          fun ⟨g, _⟩ => (mem_localFieldOf (Γ := Gp p)).mp ha_loc g
      exact IntermediateField.mem_bot.mp hmem_bot
    -- `b' - q ∈ BmaxFixed (Gp p)` has `thetaBdR = 0`, so it is not a unit in `BdRPlus`, hence `0`.
    refine ⟨q, ?_⟩
    by_contra hne
    have hdiff_ne : (b' - algebraMap ℚ_[p] (BmaxFixed (p := p) (Gp p)) q) ≠ 0 := by
      intro h0
      apply hne
      have := congrArg Subtype.val h0
      exact (sub_eq_zero.mp this).symm
    -- `b' - q` is a unit in the field `BmaxFixed (Gp p)`, so its image in `BdRPlus` is a unit.
    have hdiff_unit : IsUnit (y - algebraMap ℚ_[p] (BdRPlus (p := p)) q) := by
      rcases BmaxFixed.mem_BdRPlus (p := p) (Γ := Gp p)
        (b' - algebraMap ℚ_[p] (BmaxFixed (p := p) (Gp p)) q)⁻¹ with ⟨z, hz⟩
      refine isUnit_iff_exists_inv.mpr ⟨z, ?_⟩
      apply IsFractionRing.injective (BdRPlus (p := p)) (BdR (p := p))
      rw [map_mul, map_sub, map_one, hy, hz,
        ← IsScalarTower.algebraMap_apply ℚ_[p] (BdRPlus (p := p)) (BdR (p := p)),
        IsScalarTower.algebraMap_apply ℚ_[p] (Bmax (p := p)) (BdR (p := p)),
        ← map_sub, ← map_mul]
      change algebraMap (Bmax (p := p)) (BdR (p := p))
        ((b' - algebraMap ℚ_[p] (BmaxFixed (p := p) (Gp p)) q) *
          (b' - algebraMap ℚ_[p] (BmaxFixed (p := p) (Gp p)) q)⁻¹).1 = 1
      rw [mul_inv_cancel₀ hdiff_ne]; exact map_one _
    have htheta_ne : thetaBdR (p := p) (y - algebraMap ℚ_[p] (BdRPlus (p := p)) q) ≠ 0 :=
      BdRPlus.isUnit_iff.mp hdiff_unit
    apply htheta_ne
    rw [map_sub, hya, AlgHom.commutes (thetaBdR (p := p)) q]
    change algebraMap (PadicAlgCl p) ℂ_[p] (algebraMap ℚ_[p] (PadicAlgCl p) q) - algebraMap ℚ_[p] ℂ_[p] q = 0
    rw [← IsScalarTower.algebraMap_apply ℚ_[p] (PadicAlgCl p) ℂ_[p], sub_self]
  -- Equivalence `Dcris ρ ≃ₗ[ℚ_[p]] (Fin d → ℚ_[p])`.
  have hD_coord : ∀ x : Dcris (p := p) ρ, ∀ i : Fin d,
      ∃ q : ℚ_[p], algebraMap ℚ_[p] (Bmax (p := p)) q = eB.repr x.1 i := by
    intro x i
    apply hBmaxFixed_eq_Qp
    intro g
    have hfix := x.2 g
    have hact_smul : ∀ (b : Bmax (p := p)) (z : Bmax (p := p) ⊗[ℤ_[p]] (Fin d → ℤ_[p])),
        tensorAction (R := ℤ_[p]) (Bmax (p := p)) g (ρ g) (b • z) =
          (g • b) • tensorAction (R := ℤ_[p]) (Bmax (p := p)) g (ρ g) z := by
      intro b z
      induction z using TensorProduct.inductionOn with
      | tmul c t =>
        change (g • (b * c)) ⊗ₜ[ℤ_[p]] t = (g • b) • ((g • c) ⊗ₜ[ℤ_[p]] t)
        rw [smul_mul', TensorProduct.smul_tmul', smul_eq_mul]
      | add z₁ z₂ hz₁ hz₂ => rw [smul_add, map_add, map_add, smul_add, hz₁, hz₂]
    have h1 : x.1 = ∑ j : Fin d, (g • eB.repr x.1 j) • eB j := by
      conv_lhs => rw [← hfix, ← eB.sum_repr x.1]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      change tensorAction (R := ℤ_[p]) (Bmax (p := p)) g (ρ g) (eB.repr x.1 j • eB j) = _
      rw [hact_smul, heB_fix j g]
    have h2 := congrArg (fun z => eB.repr z i) h1
    rw [basis_repr_sum_smul] at h2
    exact h2.symm
  let eD : Dcris (p := p) ρ ≃ₗ[ℚ_[p]] (Fin d → ℚ_[p]) :=
    LinearEquiv.ofBijective
      { toFun := fun x i => (hD_coord x i).choose
        map_add' := fun x y => by
          funext i
          rw [Pi.add_apply]
          apply (algebraMap ℚ_[p] (Bmax (p := p))).injective
          rw [map_add, (hD_coord (x + y) i).choose_spec, (hD_coord x i).choose_spec,
            (hD_coord y i).choose_spec]
          change eB.repr (x.1 + y.1) i = eB.repr x.1 i + eB.repr y.1 i
          rw [map_add, Finsupp.add_apply]
        map_smul' := fun c x => by
          funext i
          rw [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
          apply (algebraMap ℚ_[p] (Bmax (p := p))).injective
          rw [map_mul, (hD_coord (c • x) i).choose_spec, (hD_coord x i).choose_spec]
          have hsmul : (c • x).1 = algebraMap ℚ_[p] (Bmax (p := p)) c • x.1 :=
            (IsScalarTower.algebraMap_smul (Bmax (p := p)) c x.1).symm
          rw [hsmul, map_smul, Finsupp.smul_apply, smul_eq_mul] }
      ⟨fun x y hxy => by
          apply Subtype.ext
          rw [← eB.sum_repr x.1, ← eB.sum_repr y.1]
          refine Finset.sum_congr rfl fun i _ => ?_
          congr 1
          rw [← (hD_coord x i).choose_spec, ← (hD_coord y i).choose_spec]
          exact congrArg (algebraMap ℚ_[p] (Bmax (p := p))) (congrFun hxy i),
       fun v => by
          have hx_mem : ∀ g : Gp p,
              tensorAction (R := ℤ_[p]) (Bmax (p := p)) (OverGp.toGp (p := p) g) (ρ g)
                (∑ i : Fin d, algebraMap ℚ_[p] (Bmax (p := p)) (v i) • eB i) =
              ∑ i : Fin d, algebraMap ℚ_[p] (Bmax (p := p)) (v i) • eB i := fun g => by
            rw [map_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            have hterm : algebraMap ℚ_[p] (Bmax (p := p)) (v i) • eB i =
                algebraMap ℚ_[p] (Bmax (p := p)) (v i) ⊗ₜ[ℤ_[p]] eStd i := by
              simp only [eB, Module.Basis.baseChange_apply]
              rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
            rw [hterm]
            change (g • algebraMap ℚ_[p] (Bmax (p := p)) (v i)) ⊗ₜ[ℤ_[p]] eStd i =
              (algebraMap ℚ_[p] (Bmax (p := p)) (v i)) ⊗ₜ[ℤ_[p]] eStd i
            congr 1
            rw [Algebra.algebraMap_eq_smul_one, smul_comm, smul_one]
          let x : Dcris (p := p) ρ := ⟨∑ i : Fin d, algebraMap ℚ_[p] (Bmax (p := p)) (v i) • eB i, hx_mem⟩
          refine ⟨x, ?_⟩
          funext i
          dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
          apply (algebraMap ℚ_[p] (Bmax (p := p))).injective
          rw [(hD_coord x i).choose_spec, basis_repr_sum_smul]⟩
  have hfd : FiniteDimensional ℚ_[p] (Dcris (p := p) ρ) := eD.symm.finiteDimensional
  have hdim : Module.finrank ℚ_[p] (Dcris (p := p) ρ) = d := by
    rw [eD.finrank_eq, Module.finrank_fin_fun]
  -- 3. `hfil_zero` and `hfil_top`.
  have hfil_zero : Dcris.hodgeFil (p := p) ρ 0 = ⊤ := by
    rw [eq_top_iff]
    intro x _
    show periodTensorMap (Bmax (p := p)) (BdR (p := p)) LinearMap.id x.1 ∈ BdRHodgeFil (p := p) 0
    have hx : x.1 = ∑ i : Fin d, algebraMap ℚ_[p] (Bmax (p := p)) (eD x i) • eB i := by
      conv_lhs => rw [← eB.sum_repr x.1]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← (hD_coord x i).choose_spec]; rfl
    refine ⟨∑ i : Fin d, (algebraMap ℚ_[p] (BdRPlus (p := p)) (eD x i)) ⊗ₜ[ℤ_[p]] eStd i, trivial, ?_⟩
    rw [hx, map_sum, map_sum, zpow_zero, Units.val_one, one_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [eB, Module.Basis.baseChange_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    change (algebraMap (BdRPlus (p := p)) (BdR (p := p)) (algebraMap ℚ_[p] (BdRPlus (p := p)) (eD x i))) ⊗ₜ[ℤ_[p]] eStd i =
      (algebraMap (Bmax (p := p)) (BdR (p := p)) (algebraMap ℚ_[p] (Bmax (p := p)) (eD x i))) ⊗ₜ[ℤ_[p]] eStd i
    rw [← IsScalarTower.algebraMap_apply ℚ_[p] (BdRPlus (p := p)) (BdR (p := p)),
      ← IsScalarTower.algebraMap_apply ℚ_[p] (Bmax (p := p)) (BdR (p := p))]
  have hfil_top : Dcris.hodgeFil (p := p) ρ ((p - 1 : ℕ) : ℤ) = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_bot]
    apply eD.injective
    funext i
    rw [map_zero, Pi.zero_apply]
    -- Project onto the `i`-th coordinate in `BdR`: `algebraMap ℚ_[p] BdR (eD x i) ∈ hodgeFil 1`.
    have hmem1 : periodTensorMap (Bmax (p := p)) (BdR (p := p)) LinearMap.id x.1 ∈
        BdRHodgeFil (p := p) (T := Fin d → ℤ_[p]) 1 :=
      Dcris.hodgeFil_antitone (p := p) ρ (by have := hp.out.two_le; omega : (1 : ℤ) ≤ ((p - 1 : ℕ) : ℤ)) hx
    let proj_i : (BdR (p := p) ⊗[ℤ_[p]] (Fin d → ℤ_[p])) →ₗ[BdRPlus (p := p)] BdR (p := p) :=
      AlgebraTensorModule.lift
        { toFun := fun b =>
            { toFun := fun t => (t i : ℤ_[p]) • b
              map_add' := fun t₁ t₂ => by rw [Pi.add_apply, add_smul]
              map_smul' := fun c t => by rw [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, mul_smul] }
          map_add' := fun b₁ b₂ => LinearMap.ext fun t => smul_add _ _ _
          map_smul' := fun c b => LinearMap.ext fun t => by
            change (t i : ℤ_[p]) • (c • b) = c • ((t i : ℤ_[p]) • b)
            rw [smul_comm] }
    let proj_plus : (BdRPlus (p := p) ⊗[ℤ_[p]] (Fin d → ℤ_[p])) →ₗ[BdRPlus (p := p)] BdRPlus (p := p) :=
      AlgebraTensorModule.lift
        { toFun := fun b =>
            { toFun := fun t => (t i : ℤ_[p]) • b
              map_add' := fun t₁ t₂ => by rw [Pi.add_apply, add_smul]
              map_smul' := fun c t => by rw [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, mul_smul] }
          map_add' := fun b₁ b₂ => LinearMap.ext fun t => smul_add _ _ _
          map_smul' := fun c b => LinearMap.ext fun t => by
            change (t i : ℤ_[p]) • (c • b) = c • ((t i : ℤ_[p]) • b)
            rw [smul_comm] }
    have hproj_comm : ∀ z : BdRPlus (p := p) ⊗[ℤ_[p]] (Fin d → ℤ_[p]),
        proj_i (periodTensorMap (BdRPlus (p := p)) (BdR (p := p)) LinearMap.id z) =
          algebraMap (BdRPlus (p := p)) (BdR (p := p)) (proj_plus z) := fun z => by
      induction z using TensorProduct.inductionOn with
      | tmul b t =>
        change (t i : ℤ_[p]) • algebraMap (BdRPlus (p := p)) (BdR (p := p)) b =
          algebraMap (BdRPlus (p := p)) (BdR (p := p)) ((t i : ℤ_[p]) • b)
        rw [Algebra.smul_def, Algebra.smul_def, map_mul,
          ← IsScalarTower.algebraMap_apply ℤ_[p] (BdRPlus (p := p)) (BdR (p := p))]
      | add z₁ z₂ hz₁ hz₂ => rw [map_add, map_add, map_add, map_add, hz₁, hz₂]
    have hproj_mem : proj_i (periodTensorMap (Bmax (p := p)) (BdR (p := p)) LinearMap.id x.1) ∈
        New.Period.hodgeFil (p := p) 1 := by
      rcases hmem1 with ⟨z, -, hz⟩
      rw [← hz, LinearMap.smul_apply]
      have hsmul_t : proj_i (((tUnit (p := p) ^ (1 : ℤ) : (BdR (p := p))ˣ) : BdR (p := p)) •
          periodTensorMap (BdRPlus (p := p)) (BdR (p := p)) LinearMap.id z) =
          algebraMap (BdRPlus (p := p)) (BdR (p := p)) (proj_plus z) *
            ((tUnit (p := p) ^ (1 : ℤ) : (BdR (p := p))ˣ) : BdR (p := p)) := by
        have hlin : ∀ w : BdR (p := p) ⊗[ℤ_[p]] (Fin d → ℤ_[p]),
            proj_i (((tUnit (p := p) ^ (1 : ℤ) : (BdR (p := p))ˣ) : BdR (p := p)) • w) =
              proj_i w * ((tUnit (p := p) ^ (1 : ℤ) : (BdR (p := p))ˣ) : BdR (p := p)) := fun w => by
          induction w using TensorProduct.inductionOn with
          | tmul b t =>
            rw [TensorProduct.smul_tmul', smul_eq_mul]
            change (t i : ℤ_[p]) • (((tUnit (p := p) ^ (1 : ℤ) : (BdR (p := p))ˣ) : BdR (p := p)) * b) =
              ((t i : ℤ_[p]) • b) * ((tUnit (p := p) ^ (1 : ℤ) : (BdR (p := p))ˣ) : BdR (p := p))
            rw [Algebra.smul_def, Algebra.smul_def]; ring
          | add w₁ w₂ hw₁ hw₂ => rw [smul_add, map_add, map_add, add_mul, hw₁, hw₂]
        rw [hlin, hproj_comm]
      rw [hsmul_t, New.Period.mem_hodgeFil]
      exact ⟨proj_plus z, rfl⟩
    have hproj_val : proj_i (periodTensorMap (Bmax (p := p)) (BdR (p := p)) LinearMap.id x.1) =
        algebraMap ℚ_[p] (BdR (p := p)) (eD x i) := by
      have hx' : x.1 = ∑ j : Fin d, algebraMap ℚ_[p] (Bmax (p := p)) (eD x j) • eB j := by
        conv_lhs => rw [← eB.sum_repr x.1]
        refine Finset.sum_congr rfl fun j _ => by rw [← (hD_coord x j).choose_spec]; rfl
      rw [hx', map_sum, map_sum]
      have hterm : ∀ j : Fin d,
          proj_i (periodTensorMap (Bmax (p := p)) (BdR (p := p)) LinearMap.id
            (algebraMap ℚ_[p] (Bmax (p := p)) (eD x j) • eB j)) =
          if j = i then algebraMap ℚ_[p] (BdR (p := p)) (eD x j) else 0 := fun j => by
        have htmul : algebraMap ℚ_[p] (Bmax (p := p)) (eD x j) • eB j =
            algebraMap ℚ_[p] (Bmax (p := p)) (eD x j) ⊗ₜ[ℤ_[p]] eStd j := by
          simp only [eB, Module.Basis.baseChange_apply]
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rw [htmul]
        change (eStd j i : ℤ_[p]) •
            algebraMap (Bmax (p := p)) (BdR (p := p)) (algebraMap ℚ_[p] (Bmax (p := p)) (eD x j)) = _
        rw [← IsScalarTower.algebraMap_apply ℚ_[p] (Bmax (p := p)) (BdR (p := p))]
        by_cases hji : j = i
        · subst hji
          simp [eStd, Pi.basisFun_apply]
        · simp [eStd, Pi.basisFun_apply, hji, Ne.symm hji]
      simp_rw [hterm]
      rw [Finset.sum_ite_eq']
      simp
    rw [hproj_val, IsScalarTower.algebraMap_apply ℚ_[p] (BdRPlus (p := p)) (BdR (p := p)),
      New.Period.algebraMap_mem_hodgeFil_one_iff] at hproj_mem
    have htheta : thetaBdR (p := p) (algebraMap ℚ_[p] (BdRPlus (p := p)) (eD x i)) =
        algebraMap ℚ_[p] ℂ_[p] (eD x i) := AlgHom.commutes (thetaBdR (p := p)) (eD x i)
    rw [htheta] at hproj_mem
    exact (algebraMap ℚ_[p] ℂ_[p]).injective (hproj_mem.trans (map_zero _).symm)
  -- 4. Combine with `Dcris.isWeaklyAdmissible_of_isCrystalline_of_surjective_toGp`.
  have hwa := Dcris.isWeaklyAdmissible_of_isCrystalline_of_surjective_toGp
    ρ hcris hfil_zero hfil_top Function.surjective_id
  obtain ⟨M, hM_sd, hM_fg⟩ := Dcris.exists_isStronglyDivisible_of_isCrystalline_of_surjective_toGp
    ρ hcris hfil_zero hfil_top Function.surjective_id
  exact ⟨hcris, hfil_zero, hfil_top, hfd, hdim, hwa, M, hM_sd, hM_fg⟩

/-- Rank-1 example (`d = 1`, `dim_{ℚ_p} D_cris = 1`). -/
theorem regression_rank1_trivial_weaklyAdmissible :
    let ρ : Representation ℤ_[p] (Gp p) (Fin 1 → ℤ_[p]) := Representation.trivial ℤ_[p] (Gp p) (Fin 1 → ℤ_[p])
    ∃ (_ : IsCrystalline (p := p) ρ)
      (hfil_zero : Dcris.hodgeFil (p := p) ρ 0 = ⊤)
      (hfil_top : Dcris.hodgeFil (p := p) ρ ((p - 1 : ℕ) : ℤ) = ⊥)
      (_ : FiniteDimensional ℚ_[p] (Dcris (p := p) ρ)),
      Module.finrank ℚ_[p] (Dcris (p := p) ρ) = 1 ∧
      (Dcris.toFilteredPhiModule (p := p) ρ hfil_zero hfil_top).IsWeaklyAdmissible ∧
      ∃ M : Submodule ℤ_[p] (Dcris (p := p) ρ),
        IsStronglyDivisible (p := p) ρ (Dcris.toCoeffSubmodule (p := p) ρ M) ∧ M.FG :=
  regression_trivial_fin_weaklyAdmissible 1

/-- Rank-2 example (`d = 2`, `dim_{ℚ_p} D_cris = 2`). -/
theorem regression_rank2_trivial_weaklyAdmissible :
    let ρ : Representation ℤ_[p] (Gp p) (Fin 2 → ℤ_[p]) := Representation.trivial ℤ_[p] (Gp p) (Fin 2 → ℤ_[p])
    ∃ (_ : IsCrystalline (p := p) ρ)
      (hfil_zero : Dcris.hodgeFil (p := p) ρ 0 = ⊤)
      (hfil_top : Dcris.hodgeFil (p := p) ρ ((p - 1 : ℕ) : ℤ) = ⊥)
      (_ : FiniteDimensional ℚ_[p] (Dcris (p := p) ρ)),
      Module.finrank ℚ_[p] (Dcris (p := p) ρ) = 2 ∧
      (Dcris.toFilteredPhiModule (p := p) ρ hfil_zero hfil_top).IsWeaklyAdmissible ∧
      ∃ M : Submodule ℤ_[p] (Dcris (p := p) ρ),
        IsStronglyDivisible (p := p) ρ (Dcris.toCoeffSubmodule (p := p) ρ M) ∧ M.FG :=
  regression_trivial_fin_weaklyAdmissible 2

end ConcreteRegressions

end New.Congruences.FontaineLaffaille
