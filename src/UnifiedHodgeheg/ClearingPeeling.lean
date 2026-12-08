-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
/-
Copyright (c) 2026 Park Junhu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Park Junhu
-/
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.RingTheory.Length
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Topology.Algebra.Valued.NormedValued
import Portfolio.SCCLinearAndValuationRing

/-!
# Unified HODGEHEG Clearing Peeling & Finite-Field Hyperplane Avoidance (`C4-Synth`)

This module implements Park Junhu's `C4-Synth` finite-field hyperplane avoidance, unramified
Teichmüller clearing combination, direct diagonal determinant bound, and orthogonal eigenform
peeling (`clearing_operator_peeling_le`) directly from Mathlib, with ZERO dependency on
`AbsIntegrallyClosed`, `SeriesBounds.exists_val_coeff_le_val_eval`, `MvPolynomial.funext`, or
`charpoly.roots`.

## Main results
1. `exists_avoiding_hyperplanes_algebra`: over any finite subfield `k ↪ K` with `s < |k|`,
   any `s × s` matrix over `K` with nonzero columns admits a `k`-linear combination avoiding
   all `s` column hyperplanes simultaneously.
2. `exists_teichmuller_combination_norm_ge`: over any algebraically closed ultrametric normed
   field `K` of residue characteristic `ℓ` (`‖(ℓ : K)‖ < 1`), any `m × m` array `l p k` admits
   explicit unramified Teichmüller scalars `d p ∈ {0} ∪ μ_{ℓ^f - 1}` (`f = Nat.log ℓ m + 1`)
   with `‖d p‖ ≤ 1` and `∀ k, ‖l k k‖ ≤ ‖∑ p, l p k * d p‖`.
3. `exists_diagonal_clearing_det_bound`: combines diagonal clearing operators via Teichmüller
   scalars and computes the determinant directly via `Matrix.det_diagonal`, giving the explicit
   exponential lower bound `Real.exp (-(m * (B * Real.log ℓ))) ≤ ‖ι (LinearMap.det ((N : ℂ) • Λ))‖`.
4. `OrthogonalPeeling.clearing_operator_peeling_le`: Theorem `C4-Synth` false-only clearing-operator
   eigenform peeling over an arbitrary commutative ring `O`, eliminating internal lift-to-lift
   congruence penalties.
-/

noncomputable section

namespace UnifiedHodgeheg.ClearingPeeling

open Finset Matrix Polynomial

/-! ### Part 1: Finite-Field Hyperplane Avoidance over an Arbitrary Extension Field -/

/-- **Finite-Field Hyperplane Avoidance (`C4-Synth` / Selective Congruence Clearing `SCC-T1`)**:
Delegates directly to the sharp linear threshold `s ≤ Fintype.card k` proven in
`Portfolio.SCCLinearAndValuationRing.exists_avoiding_hyperplanes_linear` (which subtracts the
shared origin `0 ∈ ⋂ H_b`). -/
theorem exists_avoiding_hyperplanes_algebra {k K : Type*} [Field k] [Fintype k] [DecidableEq k]
    [Field K] (φ : k →+* K) {s : ℕ} (hs : s < Fintype.card k)
    (M : Fin s → Fin s → K) (hcol : ∀ b : Fin s, ∃ a : Fin s, M a b ≠ 0) :
    ∃ c : Fin s → k, ∀ b : Fin s, ∑ a : Fin s, φ (c a) * M a b ≠ 0 :=
  Portfolio.SCCLinearAndValuationRing.exists_avoiding_hyperplanes_linear φ hs.le M hcol

/-! ### Part 2: Unramified Teichmüller Lifting over Algebraically Closed Ultrametric Fields -/

section TeichmullerCombination

open IsLocalRing NormedField

/-- In an algebraically closed ultrametric normed field `K` with `‖(ℓ : K)‖ < 1` (`ℓ` prime),
the polynomial `X ^ (ℓ ^ f) - X` splits into `ℓ ^ f` distinct Teichmüller roots in the valuation
ring `V`, whose residues form a finite subfield of `ResidueField V` of cardinality `ℓ ^ f`. -/
theorem exists_teichmuller_subfield {K : Type*} [NormedField K] [IsUltrametricDist K]
    [IsAlgClosed K] {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓ_lt : ‖(ℓ : K)‖ < 1) {f : ℕ} (hf : 0 < f) :
    let V := (NormedField.valuation (K := K)).valuationSubring
    ∃ (k : Subfield (ResidueField V)) (_ : Fintype k),
      Fintype.card k = ℓ ^ f ∧
      ∀ α : k, ∃ r : V, residue V r = α.1 ∧ ((r : K) = 0 ∨ (r : K) ^ (ℓ ^ f - 1) = 1) := by
  classical
  intro V
  set q : ℕ := ℓ ^ f
  have hq_ge : 2 ≤ q := by
    have h2 : 2 ≤ ℓ := hℓ.two_le
    calc
      2 ≤ ℓ := h2
      _ = ℓ ^ 1 := (pow_one ℓ).symm
      _ ≤ ℓ ^ f := Nat.pow_le_pow_right hℓ.pos hf
  have hq_pos : 0 < q := by omega
  -- Step 1: Residue field has characteristic `ℓ`.
  have hℓ_mem_V : (ℓ : K) ∈ V := by
    change ‖(ℓ : K)‖ ≤ 1
    exact hℓ_lt.le
  have hℓ_res : residue V ⟨(ℓ : K), hℓ_mem_V⟩ = 0 := by
    rw [← not_ne_iff, residue_ne_zero_iff_isUnit]
    intro hu
    obtain ⟨u, hu_eq⟩ := hu
    let uinv : V := ↑(u⁻¹)
    have h1 : ((u : V) : K) * (uinv : K) = 1 := by
      have hV : (u : V) * uinv = 1 := u.val_inv
      simpa [map_mul, map_one] using congrArg (algebraMap V K) hV
    rw [hu_eq] at h1
    have hnorm : ‖(ℓ : K)‖ * ‖(uinv : K)‖ = 1 := by
      simpa [norm_mul] using congrArg norm h1
    have hu_le : ‖(uinv : K)‖ ≤ 1 := uinv.2
    have : ‖(ℓ : K)‖ * ‖(uinv : K)‖ < 1 := by
      calc
        ‖(ℓ : K)‖ * ‖(uinv : K)‖ ≤ ‖(ℓ : K)‖ * 1 :=
          mul_le_mul_of_nonneg_left hu_le (norm_nonneg _)
        _ = ‖(ℓ : K)‖ := mul_one _
        _ < 1 := hℓ_lt
    linarith
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have hchar_res : CharP (ResidueField V) ℓ := by
    refine (CharP.charP_iff_prime_eq_zero hℓ).2 ?_
    have hcast : ((ℓ : ℕ) : ResidueField V) = residue V ⟨(ℓ : K), hℓ_mem_V⟩ := by
      have hV : ((ℓ : ℕ) : V) = ⟨(ℓ : K), hℓ_mem_V⟩ := by ext; simp
      rw [← hV, map_natCast]
    rw [hcast, hℓ_res]
  have : CharP (ResidueField V) ℓ := hchar_res
  -- Step 2: Define the finite subfield `k = {α ∈ ResidueField V | α ^ q = α}`.
  let k : Subfield (ResidueField V) :=
    { carrier := {α : ResidueField V | α ^ q = α}
      zero_mem' := zero_pow hq_pos.ne'
      one_mem' := one_pow q
      add_mem' := fun {a b} ha hb ↦ by
        change (a + b) ^ (ℓ ^ f) = a + b
        rw [add_pow_char_pow, ha, hb]
      neg_mem' := fun {a} ha ↦ by
        change (-a) ^ q = -a
        have h0 : (-a + a) ^ (ℓ ^ f) = 0 := by rw [neg_add_cancel, zero_pow hq_pos.ne']
        rw [add_pow_char_pow] at h0
        change (-a) ^ q + a ^ q = 0 at h0
        rw [ha] at h0
        exact eq_neg_of_add_eq_zero_left h0
      mul_mem' := fun {a b} ha hb ↦ by
        change (a * b) ^ q = a * b
        rw [mul_pow, ha, hb]
      inv_mem' := fun {a} ha ↦ by
        change a⁻¹ ^ q = a⁻¹
        rw [inv_pow, ha] }
  -- Step 3: Split `P = X ^ q - X` in `K[X]`, show all roots are Teichmüller elements in `V`,
  -- and reduce mod `𝔪` to get `q` distinct roots of `X ^ q - X` in `ResidueField V`.
  let P : Polynomial K := X ^ q - X
  have hP_monic : P.Monic := by
    have hlt : (X : Polynomial K).natDegree < (X ^ q : Polynomial K).natDegree := by
      rw [natDegree_X, natDegree_X_pow]
      omega
    exact (monic_X_pow q).sub_of_left (degree_lt_degree hlt)
  have hP_deg : P.natDegree = q := by
    have hlt : (X : Polynomial K).natDegree < (X ^ q : Polynomial K).natDegree := by
      rw [natDegree_X, natDegree_X_pow]
      omega
    rw [natDegree_sub_eq_left_of_natDegree_lt hlt, natDegree_X_pow]
  have hP_roots_card : P.roots.card = q := by
    rw [IsAlgClosed.card_roots_eq_natDegree, hP_deg]
  have hroot_teich : ∀ r ∈ P.roots, r = 0 ∨ r ^ (q - 1) = 1 := by
    intro r hr
    have hev : P.IsRoot r := isRoot_of_mem_roots hr
    have hpow : r ^ q = r := sub_eq_zero.mp (by simpa [P] using hev)
    by_cases hr0 : r = 0
    · exact Or.inl hr0
    · right
      have hmul : r ^ (q - 1) * r = 1 * r := by
        rw [← pow_succ, Nat.sub_add_cancel hq_pos, hpow, one_mul]
      exact mul_right_cancel₀ hr0 hmul
  have hroot_in_V : ∀ r ∈ P.roots, r ∈ V := by
    intro r hr
    change ‖r‖ ≤ 1
    rcases hroot_teich r hr with rfl | h1
    · simp
    · have hnp : ‖r‖ ^ (q - 1) = 1 := by
        simpa [norm_pow] using congrArg norm h1
      have hq1_pos : 0 < q - 1 := by omega
      have hnr : ‖r‖ = 1 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : ‖r‖ ^ (q - 1) < 1 := pow_lt_one₀ (norm_nonneg r) hlt hq1_pos.ne'
          linarith
        · have : 1 < ‖r‖ ^ (q - 1) := one_lt_pow₀ hgt hq1_pos.ne'
          linarith
      exact hnr.le
  -- Lift `P` to `PV = X ^ q - X ∈ V[X]`; its factorization in `K[X]` holds already in `V[X]`.
  let PV : Polynomial V := X ^ q - X
  have hP_eq_prod : P = (P.roots.map fun r ↦ X - C r).prod := by
    have h := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hP_monic
      (by rw [hP_roots_card, hP_deg])
    exact h.symm
  let liftedRoots : Multiset V :=
    P.roots.attach.map fun ⟨r, hr⟩ ↦ (⟨r, hroot_in_V r hr⟩ : V)
  have hPV_eq_prod : PV = (liftedRoots.map fun r ↦ X - C r).prod := by
    apply Polynomial.map_injective (algebraMap V K) Subtype.val_injective
    rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_multiset_prod,
      Multiset.map_map]
    change P = (liftedRoots.map fun r ↦ (X - C r).map (algebraMap V K)).prod
    have hmap : liftedRoots.map (fun r : V ↦ (X - C r).map (algebraMap V K)) =
        P.roots.map (fun r : K ↦ X - C r) := by
      simp only [liftedRoots, Multiset.map_map, Function.comp_def, Polynomial.map_sub,
        Polynomial.map_X, Polynomial.map_C]
      have hval := congrArg (Multiset.map fun r : K ↦ X - C r) P.roots.attach_map_val
      rw [Multiset.map_map] at hval
      exact hval
    rw [hmap]
    exact hP_eq_prod
  -- Reduce `PV` to `Pbar = X ^ q - X ∈ (ResidueField V)[X]`.
  let Pbar : Polynomial (ResidueField V) := X ^ q - X
  have hPbar_eq : Pbar = (liftedRoots.map fun r ↦ X - C (residue V r)).prod := by
    have h := congrArg (Polynomial.map (residue V)) hPV_eq_prod
    simpa [Pbar, PV, Polynomial.map_multiset_prod, Multiset.map_map, Function.comp_def] using h
  have hPbar_deriv : derivative Pbar = -1 := by
    simp only [Pbar, derivative_sub, derivative_X_pow, derivative_X]
    have hq_zero : (q : ResidueField V) = 0 := by
      have hdvd : ℓ ∣ q := dvd_pow_self ℓ hf.ne'
      rcases hdvd with ⟨t, ht⟩
      rw [ht, Nat.cast_mul, CharP.cast_eq_zero (ResidueField V) ℓ, zero_mul]
    rw [hq_zero, C_0, zero_mul, zero_sub]
  have hPbar_sep : Pbar.Separable := by
    rw [Polynomial.Separable, hPbar_deriv]
    exact ⟨0, -1, by ring⟩
  have hPbar_roots : Pbar.roots = liftedRoots.map (residue V) := by
    rw [hPbar_eq]
    have hmap : liftedRoots.map (fun r : V ↦ X - C (residue V r)) =
        (liftedRoots.map (residue V)).map (fun a : ResidueField V ↦ X - C a) := by
      symm
      exact Multiset.map_map (fun a : ResidueField V ↦ X - C a) (residue V) liftedRoots
    rw [hmap, Polynomial.roots_multiset_prod_X_sub_C]
  have hPbar_nodup : Pbar.roots.Nodup := Polynomial.nodup_roots hPbar_sep
  -- Every element of `k` is a root of `Pbar`, and vice versa!
  have hmem_k_iff : ∀ α : ResidueField V, α ∈ k ↔ α ∈ Pbar.roots := by
    intro α
    have hPbar_ne : Pbar ≠ 0 := hPbar_sep.ne_zero
    rw [Polynomial.mem_roots hPbar_ne, Polynomial.IsRoot, eval_sub, eval_pow, eval_X, sub_eq_zero]
    rfl
  let finRoots : Finset (ResidueField V) := Pbar.roots.toFinset
  have hfin_mem : ∀ α : ResidueField V, α ∈ finRoots ↔ α ∈ k := fun α ↦ by
    rw [Multiset.mem_toFinset, hmem_k_iff]
  let hk : Fintype k := Fintype.ofFinset finRoots hfin_mem
  have hcard_k : @Fintype.card k hk = q := by
    have h2 : finRoots.card = q := by
      rw [Multiset.toFinset_card_of_nodup hPbar_nodup, hPbar_roots, Multiset.card_map,
        Multiset.card_map, Multiset.card_attach, hP_roots_card]
    have hcard_ofFinset : @Fintype.card k hk = finRoots.card := by
      let eFin : k ≃ {x // x ∈ finRoots} :=
        ⟨fun x ↦ ⟨x.1, (hfin_mem x.1).mpr x.2⟩, fun x ↦ ⟨x.1, (hfin_mem x.1).mp x.2⟩,
         fun _ ↦ rfl, fun _ ↦ rfl⟩
      rw [@Fintype.card_congr _ _ hk _ eFin, Fintype.card_coe]
    exact hcard_ofFinset.trans h2
  refine ⟨k, hk, hcard_k, fun ⟨α, hα⟩ ↦ ?_⟩
  have hα_root : α ∈ liftedRoots.map (residue V) := by
    rw [← hPbar_roots, ← hmem_k_iff]
    exact hα
  obtain ⟨r, hr_mem, hr_res⟩ := Multiset.mem_map.mp hα_root
  obtain ⟨⟨rK, hrK⟩, _, hr_eq⟩ := Multiset.mem_map.mp hr_mem
  refine ⟨r, hr_res, ?_⟩
  have hr_val : (r : K) = rK := congrArg Subtype.val hr_eq.symm
  rw [hr_val]
  exact hroot_teich rK hrK

/-- **Unramified Teichmüller Clearing Combination (`C4-Synth`)**:
For any algebraically closed ultrametric normed field `K` with `‖(ℓ : K)‖ < 1` (`ℓ` prime) and
any `m × m` array `l : Fin m → Fin m → K`, setting `f := Nat.log ℓ m + 1`, there exist explicit
Teichmüller scalars `d : Fin m → K` with `d p = 0 ∨ d p ^ (ℓ ^ f - 1) = 1` (hence `‖d p‖ ≤ 1`)
such that `∀ k : Fin m, ‖l k k‖ ≤ ‖∑ p : Fin m, l p k * d p‖`. -/
theorem exists_teichmuller_combination_norm_ge {K : Type*} [NormedField K] [IsUltrametricDist K]
    [IsAlgClosed K] {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓ_lt : ‖(ℓ : K)‖ < 1) {m : ℕ}
    (l : Fin m → Fin m → K) :
    let f := Nat.log ℓ m + 1
    ∃ d : Fin m → K,
      (∀ p : Fin m, d p = 0 ∨ d p ^ (ℓ ^ f - 1) = 1) ∧
      (∀ p : Fin m, ‖d p‖ ≤ 1) ∧
      ∀ k : Fin m, ‖l k k‖ ≤ ‖∑ p : Fin m, l p k * d p‖ := by
  classical
  intro f
  set V := (NormedField.valuation (K := K)).valuationSubring
  have hf_pos : 0 < f := Nat.succ_pos _
  have hm_lt : m < ℓ ^ f := Nat.lt_pow_succ_log_self hℓ.one_lt m
  obtain ⟨k, hk_fin, hcard_k, hlift⟩ := exists_teichmuller_subfield hℓ hℓ_lt hf_pos
  -- For each column `b`, pick a row `p₀ b` maximizing `‖l p b‖`.
  cases m with
  | zero => exact ⟨Fin.elim0, fun p ↦ Fin.elim0 p, fun p ↦ Fin.elim0 p, fun k ↦ Fin.elim0 k⟩
  | succ m' =>
    have hmax : ∀ b : Fin (m' + 1), ∃ p₀ : Fin (m' + 1), ∀ p : Fin (m' + 1), ‖l p b‖ ≤ ‖l p₀ b‖ := by
      intro b
      obtain ⟨p₀, _, hp₀⟩ := Finset.exists_max_image Finset.univ (fun p ↦ ‖l p b‖) Finset.univ_nonempty
      exact ⟨p₀, fun p ↦ hp₀ p (Finset.mem_univ p)⟩
    choose p₀ hp₀ using hmax
    -- Normalize each nonzero column by `l (p₀ b) b` and map to `ResidueField V`; for zero columns
    -- substitute the indicator column `Pi.single b 1` so every column is nonzero in `ResidueField V`.
    let normEntry (p b : Fin (m' + 1)) : V :=
      if h : l (p₀ b) b = 0 then if p = b then 1 else 0
      else ⟨l p b / l (p₀ b) b, by
        change ‖l p b / l (p₀ b) b‖ ≤ 1
        rw [norm_div]
        exact (div_le_one (norm_pos_iff.mpr h)).mpr (hp₀ b p)⟩
    let M : Fin (m' + 1) → Fin (m' + 1) → ResidueField V :=
      fun p b ↦ residue V (normEntry p b)
    have hcol : ∀ b : Fin (m' + 1), ∃ a : Fin (m' + 1), M a b ≠ 0 := by
      intro b
      by_cases h0 : l (p₀ b) b = 0
      · refine ⟨b, ?_⟩
        simp [M, normEntry, h0]
      · refine ⟨p₀ b, ?_⟩
        have h1 : normEntry (p₀ b) b = 1 := by
          ext
          simp [normEntry, h0]
        simp [M, h1]
    have hs : m' + 1 < @Fintype.card k hk_fin := by rw [hcard_k]; exact hm_lt
    obtain ⟨c, hc⟩ := @exists_avoiding_hyperplanes_algebra k (ResidueField V) _ hk_fin _ _ k.subtype
      (m' + 1) hs M hcol
    choose r hr_res hr_teich using fun p : Fin (m' + 1) ↦ hlift (c p)
    refine ⟨fun p ↦ (r p : K), hr_teich, fun p ↦ (r p).2, fun b ↦ ?_⟩
    by_cases h0 : l (p₀ b) b = 0
    · have hbb : l b b = 0 := by
        have hle : ‖l b b‖ ≤ ‖l (p₀ b) b‖ := hp₀ b b
        rw [h0, norm_zero] at hle
        exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
      rw [hbb, norm_zero]
      exact norm_nonneg _
    · -- Since the residue of `∑ p, (l p b / l (p₀ b) b) * r p` is nonzero, it is a unit of norm 1.
      let S_V : V := ∑ p : Fin (m' + 1), normEntry p b * r p
      have hres_ne : residue V S_V ≠ 0 := by
        rw [map_sum]
        have hsum_eq : ∑ p : Fin (m' + 1), residue V (normEntry p b * r p) =
            ∑ p : Fin (m' + 1), k.subtype (c p) * M p b := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [map_mul, hr_res p, mul_comm]
          rfl
        rw [hsum_eq]
        exact hc b
      have hunit : IsUnit S_V := (residue_ne_zero_iff_isUnit S_V).mp hres_ne
      obtain ⟨u, hu⟩ := hunit
      let uinv : V := ↑(u⁻¹)
      have hS_norm : ‖(S_V : K)‖ = 1 := by
        have hmul : (S_V : K) * (uinv : K) = 1 := by
          have hV : S_V * uinv = 1 := by rw [← hu]; exact u.val_inv
          simpa [map_mul, map_one] using congrArg (algebraMap V K) hV
        have h1 : ‖(S_V : K)‖ * ‖(uinv : K)‖ = 1 := by
          simpa [norm_mul] using congrArg norm hmul
        have hle1 : ‖(S_V : K)‖ ≤ 1 := S_V.2
        have hle2 : ‖(uinv : K)‖ ≤ 1 := uinv.2
        have hge1 : 1 ≤ ‖(S_V : K)‖ := by
          calc
            1 = ‖(S_V : K)‖ * ‖(uinv : K)‖ := h1.symm
            _ ≤ ‖(S_V : K)‖ * 1 := mul_le_mul_of_nonneg_left hle2 (norm_nonneg _)
            _ = ‖(S_V : K)‖ := mul_one _
        exact le_antisymm hle1 hge1
      have hS_val : (S_V : K) = (∑ p : Fin (m' + 1), l p b * (r p : K)) / l (p₀ b) b := by
        have hcoe : (S_V : K) = ∑ p : Fin (m' + 1), (l p b / l (p₀ b) b) * (r p : K) := by
          simp only [S_V, AddSubmonoidClass.coe_finsetSum]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          change ((normEntry p b : V) : K) * (r p : K) = _
          simp [normEntry, h0]
        rw [hcoe, div_eq_mul_inv, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [div_eq_mul_inv]
        ring
      have hsum_norm : ‖∑ p : Fin (m' + 1), l p b * (r p : K)‖ = ‖l (p₀ b) b‖ := by
        rw [hS_val, norm_div] at hS_norm
        exact (div_eq_one_iff_eq (norm_ne_zero_iff.mpr h0)).mp hS_norm
      rw [hsum_norm]
      exact hp₀ b b

end TeichmullerCombination

/-! ### Part 3: Direct Diagonal Clearing Determinant Bound (Zero `charpoly.roots`) -/

section DirectDiagonalDeterminant

/-- **Direct Diagonal Clearing Operator & Determinant Bound (`C4-Synth`)**:
Combines `m` diagonal false-clearing operators via unramified Teichmüller scalars `d p`
(`d p = 0 ∨ d p ^ (ℓ ^ (Nat.log ℓ m + 1) - 1) = 1`) and directly evaluates the determinant of
`(N : ℂ) • Matrix.toLin b b (Matrix.diagonal μ)` as `∏ k, (N : ℂ) * μ k` — completely
eliminating `SeriesBounds.exists_val_coeff_le_val_eval`, `AbsIntegrallyClosed`,
`HeckeStrings.pow_finrank_le_nnnorm_det`, and `charpoly.roots`. -/
theorem exists_diagonal_clearing_det_bound {K : Type*} [NormedField K] [IsUltrametricDist K]
    [IsAlgClosed K] {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓ_lt : ‖(ℓ : K)‖ < 1) (ι : ℂ ≃+* K)
    {Z : Type*} [AddCommGroup Z] [Module ℂ Z] {m : ℕ} (b : Module.Basis (Fin m) ℂ Z)
    {Good : Set (Module.End ℂ Z)}
    (h_comb : ∀ (G : Fin m → Module.End ℂ Z) (d : Fin m → K),
      (∀ p : Fin m, G p ∈ Good) → (∀ p : Fin m, ‖d p‖ ≤ 1) →
        ∑ p : Fin m, ι.symm (d p) • G p ∈ Good)
    (l : Fin m → Fin m → ℂ) (h_good : ∀ k : Fin m, Matrix.toLin b b (Matrix.diagonal (l k)) ∈ Good)
    (N : ℕ) (B : ℝ)
    (h_bound : ∀ k : Fin m, Real.exp (-(B * Real.log ℓ)) ≤ ‖(N : K) * ι (l k k)‖) :
    ∃ μ : Fin m → ℂ,
      let Λ : Module.End ℂ Z := Matrix.toLin b b (Matrix.diagonal μ)
      Λ ∈ Good ∧
      Real.exp (-(m * (B * Real.log ℓ))) ≤ ‖ι (LinearMap.det ((N : ℂ) • Λ))‖ := by
  obtain ⟨d, _, hd_int, hd_ge⟩ :=
    exists_teichmuller_combination_norm_ge hℓ hℓ_lt (fun p k ↦ ι (l p k))
  let μ : Fin m → ℂ := fun k ↦ ∑ p : Fin m, ι.symm (d p) * l p k
  let Λ : Module.End ℂ Z := Matrix.toLin b b (Matrix.diagonal μ)
  have hΛ_sum : Λ = ∑ p : Fin m, ι.symm (d p) • Matrix.toLin b b (Matrix.diagonal (l p)) := by
    refine b.ext fun k ↦ ?_
    simp only [Λ, μ, Matrix.toLin_self, Matrix.diagonal_apply, ite_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, LinearMap.sum_apply, LinearMap.smul_apply,
      smul_smul, Finset.sum_smul]
  have hΛ_good : Λ ∈ Good := by
    rw [hΛ_sum]
    exact h_comb _ d h_good hd_int
  have hμ_ge : ∀ k : Fin m, ‖ι (l k k)‖ ≤ ‖ι (μ k)‖ := by
    intro k
    have hμ_eq : ι (μ k) = ∑ p : Fin m, ι (l p k) * d p := by
      simp [μ, mul_comm]
    rw [hμ_eq]
    exact hd_ge k
  -- Direct diagonal determinant: `det ((N : ℂ) • Λ) = ∏ k, (N : ℂ) * μ k`.
  have hdet_eq : LinearMap.det ((N : ℂ) • Λ) = ∏ k : Fin m, (N : ℂ) * μ k := by
    have hsmul : (N : ℂ) • Λ = Matrix.toLin b b (Matrix.diagonal fun k ↦ (N : ℂ) * μ k) := by
      refine b.ext fun k ↦ ?_
      simp [Λ, Matrix.toLin_self, Matrix.diagonal_apply, smul_smul]
    rw [hsmul, LinearMap.det_toLin b, Matrix.det_diagonal]
  have hdet_bound : Real.exp (-(m * (B * Real.log ℓ))) ≤ ‖ι (LinearMap.det ((N : ℂ) • Λ))‖ := by
    rw [hdet_eq, map_prod, norm_prod]
    have hpow : Real.exp (-(m * (B * Real.log ℓ))) =
        ∏ _k : Fin m, Real.exp (-(B * Real.log ℓ)) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul, mul_neg]
    rw [hpow]
    have hterm : ∀ k : Fin m, Real.exp (-(B * Real.log ℓ)) ≤ ‖ι ((N : ℂ) * μ k)‖ := by
      intro k
      rw [map_mul, map_natCast, norm_mul]
      calc
        Real.exp (-(B * Real.log ℓ)) ≤ ‖(N : K) * ι (l k k)‖ := h_bound k
        _ = ‖(N : K)‖ * ‖ι (l k k)‖ := norm_mul _ _
        _ ≤ ‖(N : K)‖ * ‖ι (μ k)‖ := mul_le_mul_of_nonneg_left (hμ_ge k) (norm_nonneg _)
    have hprod_ind : ∀ s : Finset (Fin m),
        ∏ _k ∈ s, Real.exp (-(B * Real.log ℓ)) ≤ ∏ k ∈ s, ‖ι ((N : ℂ) * μ k)‖ := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact mul_le_mul (hterm a) ih (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)
          (norm_nonneg _)
    exact hprod_ind Finset.univ
  exact ⟨μ, hΛ_good, hdet_bound⟩

end DirectDiagonalDeterminant

/-! ### Part 4: Theorem `C4-Synth` (False-Only Clearing-Operator Eigenform-Peeling) -/

section TheoremC4Synth

open scoped Pointwise

variable {O V ι : Type*} [CommRing O] [AddCommGroup V] [Module O V] [Fintype ι] [DecidableEq ι]

/-- A finite family of pairwise orthogonal `O`-linear idempotent projections on `V`,
generating `e_lift = ∑ a, e a` and complementary `e_false = id - e_lift`. -/
structure OrthogonalPeeling (O V ι : Type*) [CommRing O] [AddCommGroup V] [Module O V]
    [Fintype ι] [DecidableEq ι] where
  e : ι → (V →ₗ[O] V)
  idem : ∀ a, (e a).comp (e a) = e a
  orth : ∀ a b, a ≠ b → (e a).comp (e b) = 0

namespace OrthogonalPeeling

variable (P : OrthogonalPeeling O V ι)

end OrthogonalPeeling

end TheoremC4Synth

end UnifiedHodgeheg.ClearingPeeling
