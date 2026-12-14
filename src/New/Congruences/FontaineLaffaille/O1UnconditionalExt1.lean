/-
Copyright (c) 2026 Park Junhu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Park Junhu
-/
import New.Congruences.FontaineLaffaille.Ext1AndSubquotientClosure
import New.Congruences.FontaineLaffaille.SimpleObjectClassification

/-!
# Full Faithfulness & `Ext¹` Injectivity for Fontaine–Laffaille Modules

This module proves the base-case and faithfulness statements that occur as the hypotheses
`hFaith_sub`, `hBase_RR`, and pure-weight `hBase_RC` / `hBase_CR` / `hBase_CC` in
`Ext1AndSubquotientClosure.lean`:

1. **The hypothesis `hFaith_sub` (all finite-length `M, N` over `WittMod p k 1`):**
   - `exists_ringHom_algClosure_oflat`: extends any `ι : k →+* OFlat` to `AlgebraicClosure k →+* OFlat`.
   - `TcrisHom.nontrivial_cyclicSimpleWittModOne`: proves `Nontrivial (TcrisHom (cyclicSimpleWittModOne ...) P)`
     for all `d ≥ 1`, all `r : Fin d → ℕ` with `r j < p - 1`, and all `u : kˣ`.
   - `TcrisHom.map_surjective_unram_unconditional` and `TcrisHom.nontrivial_unram_unconditional`:
     exactness and nonvanishing over any perfect field `k` of char `p` via base change
     to `AlgebraicClosure k`.
   - `TcrisHom.map_injective_unram_unconditional`: faithfulness on all finite-length
     FL modules over `(WittMod p k 1, WittMod.frob p k 1, p)`, proved without dévissage and without `hFaith_sub`.

2. **The hypothesis `hBase_RR` (all `r₁, r₂ < p - 1`, all units `u₁, u₂`):**
   - `TcrisHom.unram_isFullOn_rankOneUnit_finite`: `UnramIsFullOn` for all `rankOneUnit` pairs over
     any finite field `k = 𝔽_{p^f}` (and in particular `ZMod p`).
   - `TcrisHom.unram_ext1Injective_rankOneUnit_eq_finite`: `r = s` `UnramExt1Injective` for all
     units `u₁, u₂` over any finite field `k = 𝔽_{p^f}`.
   - `TcrisHom.unram_ext1Injective_rankOneUnit_lt_finite`: `r < s` `UnramExt1Injective` for all
     units `u₁, u₂` (including `u₁ ≠ u₂`) over `ZMod p` and over any finite field `k = 𝔽_{p^f}`
     (for `5 ≤ p`, via unramified trace-matrix descent to Ax's 1970 bound).
   - The `hBase_RR` theorem combining `s < r`, `r = s`, and `r < s`.

3. **Pure-Weight `hBase_RC`, `hBase_CR`, `hBase_CC` via Galois Descent:**
   - Descends `UnramIsFullOn` and `UnramExt1Injective` from a finite splitting field `k' / k`
     to `k` using `cyclicSimple_baseChange_iso_pi_rankOneUnit`, `unram_ext1Injective_of_galoisDescent`,
     and `full_faithful_of_galoisDescent`.

4. **Examples:**
   - `r < s` with `u₁ ≠ u₂` over `ZMod p` and over `GaloisField p 2`.
   - A `d = 2` cyclic-simple extension over `ZMod p` splitting over `GaloisField p 2`.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1200000

namespace New.Congruences.FontaineLaffaille

open New New.Period New.Variety Ideal Submodule Nat TensorProduct

/-! ============================================================================================
## Section 1: Faithfulness without `hFaith_sub`
============================================================================================ -/

section UnconditionalFaithfulness

variable {p : ℕ} [hp : ThePrime p]

/-- Every ring homomorphism `ι : k →+* OFlat` from a field `k` of characteristic `p` extends to
`AlgebraicClosure k →+* OFlat`. -/
theorem exists_ringHom_algClosure_oflat
    {k : Type*} [Field k] [CharP k p] (ι : k →+* OFlat (p := p)) :
    ∃ ιbar : AlgebraicClosure k →+* OFlat (p := p),
      ιbar.comp (algebraMap k (AlgebraicClosure k)) = ι := by
  have : Fact p.Prime := ⟨hp.out⟩
  let fK : k →+* CFlat (p := p) := (algebraMap (OFlat (p := p)) (CFlat (p := p))).comp ι
  letI : Algebra k (CFlat (p := p)) := fK.toAlgebra
  have hAlg : IsAlgClosed (CFlat (p := p)) := inferInstance
  let phi : AlgebraicClosure k →ₐ[k] CFlat (p := p) := IsAlgClosed.lift
  have hmem : ∀ x : AlgebraicClosure k, phi x ∈ Set.range (algebraMap (OFlat (p := p)) (CFlat (p := p))) := by
    intro x
    have hx_int : IsIntegral k x := Algebra.IsIntegral.isIntegral x
    have hφx_int_k : IsIntegral k (phi x) := hx_int.map phi
    obtain ⟨P, hP_monic, hP_eval⟩ := hφx_int_k
    have hP_int_OFlat : IsIntegral (OFlat (p := p)) (phi x) := by
      refine ⟨P.map ι, hP_monic.map ι, ?_⟩
      have heval : Polynomial.aeval (phi x) P = Polynomial.eval₂ fK (phi x) P := rfl
      rw [Polynomial.eval₂_map]
      exact hP_eval
    exact OFlat.isAbsIntegrallyClosed.mem_range_of_isIntegralElem hP_int_OFlat
  have hinj : Function.Injective (algebraMap (OFlat (p := p)) (CFlat (p := p))) :=
    IsFractionRing.injective (OFlat (p := p)) (CFlat (p := p))
  let ιbar : AlgebraicClosure k →+* OFlat (p := p) :=
    { toFun := fun x => (hmem x).choose
      map_one' := hinj (by rw [(hmem 1).choose_spec, map_one, map_one])
      map_mul' := fun x y => hinj (by
        have h1 := (hmem x).choose_spec
        have h2 := (hmem y).choose_spec
        have h12 := (hmem (x * y)).choose_spec
        calc algebraMap (OFlat (p := p)) (CFlat (p := p)) (hmem (x * y)).choose
            = phi (x * y) := h12
          _ = phi x * phi y := map_mul phi x y
          _ = algebraMap (OFlat (p := p)) (CFlat (p := p)) (hmem x).choose *
                algebraMap (OFlat (p := p)) (CFlat (p := p)) (hmem y).choose := by rw [h1, h2]
          _ = algebraMap (OFlat (p := p)) (CFlat (p := p)) ((hmem x).choose * (hmem y).choose) :=
                (map_mul _ _ _).symm)
      map_zero' := hinj (by rw [(hmem 0).choose_spec, map_zero, map_zero])
      map_add' := fun x y => hinj (by
        have h1 := (hmem x).choose_spec
        have h2 := (hmem y).choose_spec
        have h12 := (hmem (x + y)).choose_spec
        calc algebraMap (OFlat (p := p)) (CFlat (p := p)) (hmem (x + y)).choose
            = phi (x + y) := h12
          _ = phi x + phi y := map_add phi x y
          _ = algebraMap (OFlat (p := p)) (CFlat (p := p)) (hmem x).choose +
                algebraMap (OFlat (p := p)) (CFlat (p := p)) (hmem y).choose := by rw [h1, h2]
          _ = algebraMap (OFlat (p := p)) (CFlat (p := p)) ((hmem x).choose + (hmem y).choose) :=
                (map_add _ _ _).symm) }
  refine ⟨ιbar, RingHom.ext fun x => hinj ?_⟩
  exact (hmem (algebraMap k (AlgebraicClosure k) x)).choose_spec.trans (AlgHom.commutes phi x)

/-- Norm of `(xi.constantCoeff).untilt` in `ℂ_[p]` equals `‖p‖`. -/
lemma norm_untilt_constantCoeff_xi :
    ‖(((WittVector.constantCoeff (xi (p := p))).untilt : OC (p := p)) : ℂ_[p])‖ = ‖(p : ℂ_[p])‖ := by
  haveI : Fact p.Prime := ⟨hp.out⟩
  have hdvd1 : (WittVector.constantCoeff (xi (p := p))).untilt ∣ (p : OC (p := p)) :=
    untilt_constantCoeff_xi_dvd_p
  have hdvd2 : (p : OC (p := p)) ∣ (WittVector.constantCoeff (xi (p := p))).untilt := by
    obtain ⟨u, hu⟩ : ∃ u : (Ainf (p := p))ˣ,
        (p : Ainf (p := p)) * u.val = xi (p := p) - WittVector.teichmuller p (WittVector.constantCoeff (xi (p := p))) :=
      associated_p_xi_sub_teichmuller
    have hth := congrArg (theta (p := p)) hu
    rw [map_mul, map_natCast, map_sub, theta_xi, zero_sub, theta_teichmuller] at hth
    exact ⟨-theta u.val, by linear_combination hth⟩
  apply le_antisymm
  · rcases hdvd2 with ⟨q, hq⟩
    have hcast : (((WittVector.constantCoeff (xi (p := p))).untilt : OC (p := p)) : ℂ_[p]) =
        (p : ℂ_[p]) * ((q : OC (p := p)) : ℂ_[p]) := by
      simpa using congrArg Subtype.val hq
    rw [hcast, norm_mul]
    calc ‖(p : ℂ_[p])‖ * ‖((q : OC (p := p)) : ℂ_[p])‖
        ≤ ‖(p : ℂ_[p])‖ * 1 := mul_le_mul_of_nonneg_left (mem_valRingCp.mp q.2) (norm_nonneg _)
      _ = ‖(p : ℂ_[p])‖ := mul_one _
  · rcases hdvd1 with ⟨q, hq⟩
    have hcast : (p : ℂ_[p]) =
        (((WittVector.constantCoeff (xi (p := p))).untilt : OC (p := p)) : ℂ_[p]) * ((q : OC (p := p)) : ℂ_[p]) := by
      simpa using congrArg Subtype.val hq
    rw [hcast, norm_mul]
    calc ‖(((WittVector.constantCoeff (xi (p := p))).untilt : OC (p := p)) : ℂ_[p])‖ * ‖((q : OC (p := p)) : ℂ_[p])‖
        ≤ ‖(((WittVector.constantCoeff (xi (p := p))).untilt : OC (p := p)) : ℂ_[p])‖ * 1 :=
          mul_le_mul_of_nonneg_left (mem_valRingCp.mp q.2) (norm_nonneg _)
      _ = ‖(((WittVector.constantCoeff (xi (p := p))).untilt : OC (p := p)) : ℂ_[p])‖ := mul_one _

/-- Helper: for any `a : OFlat`, `‖(a.untilt : ℂ_[p])‖ ≤ 1`, and `= 1` if `IsUnit a`. -/
lemma norm_untilt_eq_one_of_isUnit {a : OFlat (p := p)} (ha : IsUnit a) :
    ‖((a.untilt : OC (p := p)) : ℂ_[p])‖ = 1 := by
  have h1 : IsUnit a.untilt := ha.map (PreTilt.untilt (p := p))
  obtain ⟨v, hv⟩ := h1.exists_right_inv
  have hle1 : ‖((a.untilt : OC (p := p)) : ℂ_[p])‖ ≤ 1 := mem_valRingCp.mp a.untilt.2
  have hle2 : ‖((v : OC (p := p)) : ℂ_[p])‖ ≤ 1 := mem_valRingCp.mp v.2
  have hmul : ‖((a.untilt : OC (p := p)) : ℂ_[p])‖ * ‖((v : OC (p := p)) : ℂ_[p])‖ = 1 := by
    rw [← norm_mul]
    have hcast : ((a.untilt : OC (p := p)) : ℂ_[p]) * ((v : OC (p := p)) : ℂ_[p]) = 1 := by
      simpa using congrArg Subtype.val hv
    rw [hcast, norm_one]
  nlinarith [norm_nonneg ((a.untilt : OC (p := p)) : ℂ_[p]),
             norm_nonneg ((v : OC (p := p)) : ℂ_[p])]

/-- Helper: if `u ∈ Acrisˣ` and
`u * Acris.ofAinf a - Acris.ofAinf (xi ^ r) ∈ Acris.pdFil p` with `r < p - 1`, then
`‖((WittVector.constantCoeff a).untilt : ℂ_[p])‖ = ‖(p : ℂ_[p])‖ ^ r`. -/
private lemma norm_untilt_of_acris_unit_mul_xi_pow
    {r : ℕ} (hr : r < p - 1) {u : Acris (p := p)} (hu : IsUnit u)
    {cA : Ainf (p := p)} {z : Acris (p := p)} (hz : z ∈ Acris.pdFil (p := p) p)
    (heq : u * (Acris.ofAinf (xi (p := p))) ^ r = Acris.ofAinf cA + z) :
    ‖(((WittVector.constantCoeff cA).untilt : OC (p := p)) : ℂ_[p])‖ = ‖(p : ℂ_[p])‖ ^ r := by
  haveI : Fact p.Prime := ⟨hp.out⟩
  obtain ⟨uA, zu, hzu, hu_eq⟩ := Acris.exists_ofAinf_add_mem_pdFil u
  obtain ⟨uinv, huinv⟩ := hu.exists_right_inv
  obtain ⟨vA, zv, hzv, hv_eq⟩ := Acris.exists_ofAinf_add_mem_pdFil uinv
  -- `uA.coeff 0` is a unit in `OFlat`.
  have huA_unit : IsUnit (WittVector.constantCoeff uA) := by
    have h1 : (p : Acris (p := p)) ∣
        Acris.ofAinf (uA * vA - 1) + (Acris.ofAinf uA * zv + zu * Acris.ofAinf vA + zu * zv) := by
      have hsum : Acris.ofAinf (uA * vA - 1) + (Acris.ofAinf uA * zv + zu * Acris.ofAinf vA + zu * zv) = 0 := by
        have hm : Acris.ofAinf (uA * vA - 1) = Acris.ofAinf uA * Acris.ofAinf vA - 1 := by
          rw [map_sub, map_mul, map_one]
        rw [hm]
        have hmul : (Acris.ofAinf uA + zu) * (Acris.ofAinf vA + zv) = 1 := by
          rw [← hu_eq, ← hv_eq, huinv]
        linear_combination hmul
      rw [hsum]; exact dvd_zero _
    have hz_mem : Acris.ofAinf uA * zv + zu * Acris.ofAinf vA + zu * zv ∈ Acris.pdFil (p := p) p :=
      Submodule.add_mem _ (Submodule.add_mem _ (Ideal.mul_mem_left _ _ hzv)
        (Ideal.mul_mem_right _ _ hzu)) (Ideal.mul_mem_right _ _ hzu)
    have hdvd := Acris.xi_pow_p_dvd_constantCoeff_of_mem_p_add_pdFil_p hz_mem h1
    rw [map_sub, map_mul, map_one] at hdvd
    rcases hdvd with ⟨q, hq⟩
    have hnorm_lt : ‖(((WittVector.constantCoeff uA * WittVector.constantCoeff vA - 1).untilt : OC (p := p)) : ℂ_[p])‖ < 1 := by
      rw [hq, map_mul, map_pow]
      have hcast : ((((WittVector.constantCoeff (xi (p := p))).untilt ^ p * q.untilt : OC (p := p)) : ℂ_[p])) =
          (((WittVector.constantCoeff (xi (p := p))).untilt : OC (p := p)) : ℂ_[p]) ^ p * ((q.untilt : OC (p := p)) : ℂ_[p]) := by
        push_cast; rfl
      rw [hcast, norm_mul, norm_pow, norm_untilt_constantCoeff_xi]
      have hp_norm : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by
        have h' : ‖(p : ℚ_[p])‖ = ‖(p : ℂ_[p])‖ := by simpa using (norm_algebraMap' ℂ_[p] (p : ℚ_[p])).symm
        rw [← h', Padic.norm_p]
      have hlt1 : ‖(p : ℂ_[p])‖ < 1 := by
        rw [hp_norm]; exact inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.mpr hp.out.one_lt)
      calc ‖(p : ℂ_[p])‖ ^ p * ‖((q.untilt : OC (p := p)) : ℂ_[p])‖
          ≤ ‖(p : ℂ_[p])‖ ^ p * 1 := mul_le_mul_of_nonneg_left (mem_valRingCp.mp q.untilt.2) (pow_nonneg (norm_nonneg _) _)
        _ = ‖(p : ℂ_[p])‖ ^ p := mul_one _
        _ < 1 := pow_lt_one₀ (norm_nonneg _) hlt1 hp.out.ne_zero
    -- Since `OFlat` is a local ring, if `uA.coeff 0` were a nonunit then `uA.coeff 0 * vA.coeff 0`
    -- would be a nonunit, so `uA.coeff 0 * vA.coeff 0 - 1` would be a unit, contradicting norm < 1.
    by_contra hnu
    have hnu_prod : ¬ IsUnit (WittVector.constantCoeff uA * WittVector.constantCoeff vA) :=
      fun h => hnu (isUnit_of_mul_isUnit_left h)
    have hmem_m : WittVector.constantCoeff uA * WittVector.constantCoeff vA ∈
        IsLocalRing.maximalIdeal (OFlat (p := p)) :=
      (IsLocalRing.mem_maximalIdeal _).mpr hnu_prod
    have hunit_sub : IsUnit (WittVector.constantCoeff uA * WittVector.constantCoeff vA - 1) := by
      have h1 : IsUnit (1 - WittVector.constantCoeff uA * WittVector.constantCoeff vA) :=
        IsLocalRing.isUnit_one_sub_self_of_mem_nonunits _ hnu_prod
      have hneg : WittVector.constantCoeff uA * WittVector.constantCoeff vA - 1 =
          -(1 - WittVector.constantCoeff uA * WittVector.constantCoeff vA) := by ring
      rw [hneg]; exact h1.neg
    linarith [norm_untilt_eq_one_of_isUnit hunit_sub]
  -- Compare `uA * xi^r` and `cA` via `xi_pow_p_dvd_constantCoeff_of_mem_p_add_pdFil_p`.
  have hdiff_pd : (p : Acris (p := p)) ∣
      Acris.ofAinf (uA * xi (p := p) ^ r - cA) + (zu * (Acris.ofAinf (xi (p := p))) ^ r - z) := by
    have h0 : Acris.ofAinf (uA * xi (p := p) ^ r - cA) + (zu * (Acris.ofAinf (xi (p := p))) ^ r - z) = 0 := by
      have hm : Acris.ofAinf (uA * xi (p := p) ^ r - cA) =
          Acris.ofAinf uA * (Acris.ofAinf (xi (p := p))) ^ r - Acris.ofAinf cA := by
        rw [map_sub, map_mul, map_pow]
      rw [hm]
      have h1 : (Acris.ofAinf uA + zu) * (Acris.ofAinf (xi (p := p))) ^ r = Acris.ofAinf cA + z := by
        rw [← hu_eq, heq]
      linear_combination h1
    rw [h0]; exact dvd_zero _
  have hz_diff : zu * (Acris.ofAinf (xi (p := p))) ^ r - z ∈ Acris.pdFil (p := p) p :=
    Submodule.sub_mem _ (Ideal.mul_mem_right _ _ hzu) hz
  have hdvd := Acris.xi_pow_p_dvd_constantCoeff_of_mem_p_add_pdFil_p hz_diff hdiff_pd
  rw [map_sub, map_mul, map_pow] at hdvd
  rcases hdvd with ⟨q, hq⟩
  -- `cA.coeff 0 = (uA.coeff 0 - xi0^(p - r) * q) * xi0^r`.
  have hfac : WittVector.constantCoeff cA =
      (WittVector.constantCoeff uA - (WittVector.constantCoeff (xi (p := p))) ^ (p - r) * q) *
        (WittVector.constantCoeff (xi (p := p))) ^ r := by
    have hpow : (WittVector.constantCoeff (xi (p := p))) ^ (p - r) * (WittVector.constantCoeff (xi (p := p))) ^ r =
        (WittVector.constantCoeff (xi (p := p))) ^ p := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    linear_combination -hq + hpow * q
  have hunit_lead : IsUnit (WittVector.constantCoeff uA - (WittVector.constantCoeff (xi (p := p))) ^ (p - r) * q) := by
    have hxi_nu : ¬ IsUnit ((WittVector.constantCoeff (xi (p := p))) ^ (p - r) * q) := by
      intro hu'
      have hnorm1 := norm_untilt_eq_one_of_isUnit hu'
      rw [map_mul, map_pow] at hnorm1
      have hcast : ((((WittVector.constantCoeff (xi (p := p))).untilt ^ (p - r) * q.untilt : OC (p := p)) : ℂ_[p])) =
          (((WittVector.constantCoeff (xi (p := p))).untilt : OC (p := p)) : ℂ_[p]) ^ (p - r) * ((q.untilt : OC (p := p)) : ℂ_[p]) := by
        push_cast; rfl
      rw [hcast, norm_mul, norm_pow, norm_untilt_constantCoeff_xi] at hnorm1
      have hp_norm : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by
        have h' : ‖(p : ℚ_[p])‖ = ‖(p : ℂ_[p])‖ := by simpa using (norm_algebraMap' ℂ_[p] (p : ℚ_[p])).symm
        rw [← h', Padic.norm_p]
      have hlt1 : ‖(p : ℂ_[p])‖ < 1 := by
        rw [hp_norm]; exact inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.mpr hp.out.one_lt)
      have hle : ‖(p : ℂ_[p])‖ ^ (p - r) * ‖((q.untilt : OC (p := p)) : ℂ_[p])‖ < 1 :=
        lt_of_le_of_lt
          (mul_le_mul_of_nonneg_left (mem_valRingCp.mp q.untilt.2) (pow_nonneg (norm_nonneg _) _))
          (by rw [mul_one]; exact pow_lt_one₀ (norm_nonneg _) hlt1 (by omega))
      linarith
    obtain ⟨uinv0, huinv0⟩ := huA_unit.exists_right_inv
    have hnu2 : ¬ IsUnit (uinv0 * ((WittVector.constantCoeff (xi (p := p))) ^ (p - r) * q)) :=
      fun h => hxi_nu (isUnit_of_mul_isUnit_right h)
    have h1 := IsLocalRing.isUnit_one_sub_self_of_mem_nonunits _ hnu2
    have hprod := huA_unit.mul h1
    have heq2 : WittVector.constantCoeff uA * (1 - uinv0 * ((WittVector.constantCoeff (xi (p := p))) ^ (p - r) * q)) =
        WittVector.constantCoeff uA - (WittVector.constantCoeff (xi (p := p))) ^ (p - r) * q := by
      calc WittVector.constantCoeff uA * (1 - uinv0 * ((WittVector.constantCoeff (xi (p := p))) ^ (p - r) * q))
          = WittVector.constantCoeff uA - (WittVector.constantCoeff uA * uinv0) *
              ((WittVector.constantCoeff (xi (p := p))) ^ (p - r) * q) := by ring
        _ = WittVector.constantCoeff uA - (WittVector.constantCoeff (xi (p := p))) ^ (p - r) * q := by
              rw [huinv0, one_mul]
    rwa [heq2] at hprod
  rw [hfac, map_mul, map_pow]
  have hcast : ((((WittVector.constantCoeff uA - (WittVector.constantCoeff (xi (p := p))) ^ (p - r) * q).untilt *
      (WittVector.constantCoeff (xi (p := p))).untilt ^ r : OC (p := p)) : ℂ_[p])) =
      (((WittVector.constantCoeff uA - (WittVector.constantCoeff (xi (p := p))) ^ (p - r) * q).untilt : OC (p := p)) : ℂ_[p]) *
      (((WittVector.constantCoeff (xi (p := p))).untilt : OC (p := p)) : ℂ_[p]) ^ r := by
    push_cast; rfl
  rw [hcast, norm_mul, norm_pow, norm_untilt_eq_one_of_isUnit hunit_lead, one_mul, norm_untilt_constantCoeff_xi]

set_option maxHeartbeats 2400000 in
/-- **Nonvanishing of `TcrisHom (cyclicSimpleWittModOne ...)` for all `d ≥ 1`,
all `r : Fin d → ℕ` with `r j < p - 1`, and all units `u : kˣ`:**
Constructs an explicit nonzero element of `TcrisHom (cyclicSimpleWittModOne ...) P` via a nonzero
root of `X^(p^d - 1) = C(d)` in `OFlat` and proves nonvanishing mod `p` using the `OFlat` norm bound. -/
theorem TcrisHom.nontrivial_cyclicSimpleWittModOne
    {k : Type*} [Field k] [CharP k p] (hperf : Function.Surjective (frobenius k p))
    (ι : k →+* OFlat (p := p))
    {Γ : Type*} [Group Γ] (ψ : Γ →* Gp p) (hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x)
    (d : ℕ) (hd : 0 < d) (r : Fin d → ℕ) (hr : ∀ j : Fin d, r j < p - 1) (u : kˣ) :
    letI : Fact p.Prime := ⟨hp.out⟩
    Nontrivial (TcrisHom
      (FLModule.cyclicSimpleWittModOne (p := p) k hperf d hd r hr u)
      (AcrisModUnramTarget (p := p) ι 1 ψ hfix)) := by
  haveI : Fact p.Prime := ⟨hp.out⟩
  haveI : IsAbsIntegrallyClosed (OFlat (p := p)) := OFlat.isAbsIntegrallyClosed
  let P := AcrisModUnramTarget (p := p) ι 1 ψ hfix
  let M := FLModule.cyclicSimpleWittModOne (p := p) k hperf d hd r hr u
  let eq1 : WittMod p k 1 ≃+* k := WittMod.equivModOne p hperf
  -- Units `v j` in `Acris` representing the cyclic shift coefficients (`1` for `next j ≠ 0`, `[ι u]` for `next j = 0`).
  let uW : (WittMod p k 1)ˣ := Units.map eq1.symm.toMonoidHom u
  let cW : Fin d → (WittMod p k 1)ˣ := fun j => if (finNext hd j).val = 0 then uW else 1
  let v : Fin d → Acris (p := p) := fun j =>
    if (finNext hd j).val = 0 then Acris.ofWitt ι (WittVector.teichmuller p u.val) else 1
  let vinv : Fin d → Acris (p := p) := fun j =>
    if (finNext hd j).val = 0 then Acris.ofWitt ι (WittVector.teichmuller p u.inv) else 1
  have hv_unit : ∀ j : Fin d, IsUnit (v j) := fun j => by
    dsimp only [v]
    split_ifs
    · exact isUnit_iff_exists_inv.mpr ⟨Acris.ofWitt ι (WittVector.teichmuller p u.inv), by
        rw [← map_mul, ← map_mul, u.val_inv, map_one, map_one]⟩
    · exact isUnit_one
  have hv_inv : ∀ j : Fin d, v j * vinv j = 1 := fun j => by
    dsimp only [v, vinv]
    split_ifs
    · rw [← map_mul, ← map_mul, u.val_inv, map_one, map_one]
    · exact mul_one 1
  have hv_mk : ∀ j : Fin d, AcrisMod.mk (p := p) 1 (v j) = AcrisMod.ofWittMod (p := p) ι 1 (cW j).val := fun j => by
    dsimp only [v, cW]
    split_ifs
    · have h1 : uW.val = WittMod.mk p k 1 (WittVector.teichmuller p u.val) := by
        apply eq1.injective
        change eq1 (eq1.symm u.val) = _
        rw [RingEquiv.apply_symm_apply, WittMod.equivModOne_mk, WittVector.teichmuller_coeff_zero]
      rw [h1, AcrisMod.ofWittMod_mk]
    · rw [Units.val_one, map_one, map_one]
  -- Divided powers `γ j = pd (r j) (ofAinf xi)` and their unit `divFrob` values `uAcris j`.
  let γ : Fin d → Acris (p := p) := fun j =>
    Acris.pd (r j) (Acris.ofAinf (xi (p := p))) Acris.ofAinf_xi_mem_pdIdeal
  have hγ : ∀ j : Fin d, γ j ∈ Acris.pdFil (p := p) (r j) := fun j => Acris.pd_xi_mem_pdFil (r j)
  let uAcris : Fin d → Acris (p := p) := fun j =>
    Acris.divFrob (r j) (Nat.le_of_lt (hr j)) ⟨γ j, hγ j⟩
  have huAcris_unit : ∀ j : Fin d, IsUnit (uAcris j) := fun j =>
    Acris.isUnit_divFrob_pd_xi (r j) (Nat.le_of_lt (hr j))
  let uinv : Fin d → Acris (p := p) := fun j => (huAcris_unit j).exists_right_inv.choose
  have huinv : ∀ j : Fin d, uAcris j * uinv j = 1 := fun j => (huAcris_unit j).exists_right_inv.choose_spec
  -- Decompose `uinv j * (v j * γ (next j)) = ofAinf (cA j) + z2 j` with `z2 j ∈ pdFil p`.
  let dec2 := fun j => Acris.exists_ofAinf_add_mem_pdFil (uinv j * (v j * γ (finNext hd j)))
  let cA : Fin d → Ainf (p := p) := fun j => (dec2 j).choose
  let z2 : Fin d → Acris (p := p) := fun j => (dec2 j).choose_spec.choose
  have hz2 : ∀ j, z2 j ∈ Acris.pdFil (p := p) p := fun j => (dec2 j).choose_spec.choose_spec.1
  have hc2 : ∀ j, uinv j * (v j * γ (finNext hd j)) = Acris.ofAinf (cA j) + z2 j :=
    fun j => (dec2 j).choose_spec.choose_spec.2
  -- Compute `‖((cA j).coeff 0).untilt‖ = ‖p‖ ^ (r (next j))`.
  have hcA_norm : ∀ j : Fin d,
      ‖(((WittVector.constantCoeff (cA j)).untilt : OC (p := p)) : ℂ_[p])‖ =
        ‖(p : ℂ_[p])‖ ^ (r (finNext hd j)) := by
    intro j
    have hfac_unit : IsUnit ((r (finNext hd j))! : Acris (p := p)) := by
      have hcop : ¬ (p ∣ (r (finNext hd j))!) := by
        rw [hp.out.dvd_factorial]; have := hr (finNext hd j); omega
      have hzp : IsUnit ((r (finNext hd j))! : ℤ_[p]) := by
        rw [PadicInt.isUnit_iff, PadicInt.norm_def]
        have hne : ((r (finNext hd j))! : ℚ_[p]) ≠ 0 := by
          exact_mod_cast Nat.factorial_ne_zero _
        have hval0 : PadicInt.valuation ((r (finNext hd j))! : ℤ_[p]) = 0 := by
          by_contra hpos
          have h1 : 1 ≤ PadicInt.valuation ((r (finNext hd j))! : ℤ_[p]) := by omega
          have hle : ‖(((r (finNext hd j))! : ℤ_[p]) : ℚ_[p])‖ ≤ (p : ℝ) ^ (-(1 : ℤ)) := by
            rw [← PadicInt.norm_def, PadicInt.norm_eq_zpow_neg_valuation (by exact_mod_cast Nat.factorial_ne_zero _)]
            exact zpow_le_zpow_right₀ (Nat.one_le_cast.mpr hp.out.one_lt.le) (by omega)
          have hmem := (PadicInt.norm_le_pow_iff_mem_span_pow ((r (finNext hd j))! : ℤ_[p]) 1).mp (by
            simpa [PadicInt.norm_def] using hle)
          rcases Ideal.mem_span_singleton.mp hmem with ⟨q, hq⟩
          have h0 : PadicInt.toZModPow (p := p) 1 ((r (finNext hd j))! : ℤ_[p]) = 0 := by
            have hp0 : (p : ZMod (p ^ 1)) = 0 := by
              rw [pow_one]; exact ZMod.natCast_self p
            have hq' : ((r (finNext hd j))! : ℤ_[p]) = (p : ℤ_[p]) * q := by simpa [pow_one] using hq
            rw [hq', map_mul, map_natCast, hp0, zero_mul]
          rw [map_natCast] at h0
          exact hcop (by simpa [pow_one] using (ZMod.natCast_eq_zero_iff _ (p ^ 1)).mp h0)
        rw [← PadicInt.norm_def, PadicInt.norm_eq_zpow_neg_valuation (by exact_mod_cast Nat.factorial_ne_zero _),
          hval0]; simp
      have := hzp.map (algebraMap ℤ_[p] (Acris (p := p)))
      simpa using this
    obtain ⟨finv, hfinv⟩ := hfac_unit.exists_left_inv
    have hγ_eq : γ (finNext hd j) = finv * (Acris.ofAinf (xi (p := p))) ^ (r (finNext hd j)) := by
      have hfac := Acris.factorial_mul_pd (r (finNext hd j)) (Acris.ofAinf (xi (p := p))) Acris.ofAinf_xi_mem_pdIdeal
      calc γ (finNext hd j) = (finv * ((r (finNext hd j))! : Acris (p := p))) * γ (finNext hd j) := by
            rw [hfinv, one_mul]
        _ = finv * (((r (finNext hd j))! : Acris (p := p)) * γ (finNext hd j)) := by ring
        _ = finv * (Acris.ofAinf (xi (p := p))) ^ (r (finNext hd j)) := by rw [hfac]
    have huinv_unit : IsUnit (uinv j) :=
      isUnit_iff_exists_inv.mpr ⟨uAcris j, by rw [mul_comm]; exact huinv j⟩
    have hfinv_unit : IsUnit finv :=
      isUnit_iff_exists_inv.mpr ⟨((r (finNext hd j))! : Acris (p := p)), hfinv⟩
    have hcomb_unit : IsUnit (uinv j * v j * finv) := (huinv_unit.mul (hv_unit j)).mul hfinv_unit
    have heq : (uinv j * v j * finv) * (Acris.ofAinf (xi (p := p))) ^ (r (finNext hd j)) =
        Acris.ofAinf (cA j) + z2 j := by
      calc (uinv j * v j * finv) * (Acris.ofAinf (xi (p := p))) ^ (r (finNext hd j))
          = uinv j * (v j * (finv * (Acris.ofAinf (xi (p := p))) ^ (r (finNext hd j)))) := by ring
        _ = uinv j * (v j * γ (finNext hd j)) := by rw [← hγ_eq]
        _ = Acris.ofAinf (cA j) + z2 j := hc2 j
    exact norm_untilt_of_acris_unit_mul_xi_pow (hr (finNext hd j)) hcomb_unit (hz2 j) heq
  -- Solve the homogeneous cyclic system `(bFlat j)^p = (cA j).coeff 0 * bFlat (next j)` with `bFlat 0`
  -- a root of `X^(p^d - 1) - C(d) = 0`.
  let idx : ℕ → Fin d := fun m => ⟨m % d, Nat.mod_lt m hd⟩
  have hidx_succ : ∀ m : ℕ, idx (m + 1) = finNext hd (idx m) := fun m => by
    ext; simp [idx, finNext, Nat.add_mod]
  have hidx_zero : idx 0 = ⟨0, hd⟩ := by ext; simp [idx]
  have hidx_d : idx d = ⟨0, hd⟩ := by ext; simp [idx]
  let coeffC : ℕ → OFlat (p := p) := Nat.rec 1 (fun m prev => prev ^ p * WittVector.constantCoeff (cA (idx m)))
  -- Compute `‖(coeffC m).untilt‖ = ‖p‖ ^ expC m` with `expC m < p^m - 1` (more precisely `≤ (p - 2) * ...`).
  let expC : ℕ → ℕ := Nat.rec 0 (fun m prev => prev * p + r (finNext hd (idx m)))
  have hcoeffC_norm : ∀ m : ℕ,
      ‖(((coeffC m).untilt : OC (p := p)) : ℂ_[p])‖ = ‖(p : ℂ_[p])‖ ^ (expC m) := by
    intro m
    induction m with
    | zero => simp [coeffC, expC]
    | succ m ih =>
      simp only [coeffC, expC, map_mul, map_pow]
      have hcast : ((((coeffC m).untilt ^ p * (WittVector.constantCoeff (cA (idx m))).untilt : OC (p := p)) : ℂ_[p])) =
          (((coeffC m).untilt : OC (p := p)) : ℂ_[p]) ^ p *
            (((WittVector.constantCoeff (cA (idx m))).untilt : OC (p := p)) : ℂ_[p]) := by
        push_cast; rfl
      rw [hcast, norm_mul, norm_pow, ih, hcA_norm (idx m), ← pow_mul, ← pow_add]
  have hexpC_lt : ∀ m : ℕ, 0 < m → expC m < p ^ m - 1 := by
    intro m hm
    have hbound : ∀ n : ℕ, (p - 1) * expC n ≤ (p - 2) * (p ^ n - 1) := by
      intro n
      induction n with
      | zero => simp [expC]
      | succ n ih =>
        simp only [expC]
        have hr_le : r (finNext hd (idx n)) ≤ p - 2 := by have := hr (finNext hd (idx n)); omega
        have hp2 : 2 ≤ p := hp.out.two_le
        have hpn : 1 ≤ p ^ n := Nat.one_le_pow n p hp.out.pos
        have h1 : (p - 1) * (expC n * p + r (finNext hd (idx n))) =
            ((p - 1) * expC n) * p + (p - 1) * r (finNext hd (idx n)) := by ring
        rw [h1]
        have h2 : ((p - 1) * expC n) * p ≤ ((p - 2) * (p ^ n - 1)) * p :=
          Nat.mul_le_mul_right p ih
        have h3 : (p - 1) * r (finNext hd (idx n)) ≤ (p - 1) * (p - 2) :=
          Nat.mul_le_mul_left (p - 1) hr_le
        have h4 : ((p - 2) * (p ^ n - 1)) * p + (p - 1) * (p - 2) = (p - 2) * (p ^ (n + 1) - 1) := by
          have hp1 : 1 ≤ p := hp.out.one_lt.le
          zify [hp1, hp2, hpn, Nat.one_le_pow (n + 1) p hp.out.pos]
          rw [pow_succ]; ring
        omega
    have hpm : 0 < p ^ m - 1 := by
      have : 1 < p ^ m := one_lt_pow₀ hp.out.one_lt (by omega)
      omega
    have h1 := hbound m
    have hp1 : 0 < p - 1 := by have := hp.out.two_le; omega
    have hlt2 : p - 2 < p - 1 := by have := hp.out.two_le; omega
    have h2 : (p - 2) * (p ^ m - 1) < (p - 1) * (p ^ m - 1) := Nat.mul_lt_mul_of_pos_right hlt2 hpm
    exact (Nat.mul_lt_mul_left hp1).mp (lt_of_le_of_lt h1 h2)
  -- Find a root `b0` of `X^(p^d - 1) - coeffC d = 0` in `OFlat`.
  have hpd_gt1 : 1 < p ^ d := one_lt_pow₀ hp.out.one_lt (by omega)
  let Q : Polynomial (OFlat (p := p)) := Polynomial.X ^ (p ^ d - 1) - Polynomial.C (coeffC d)
  have hpd_bot : (0 : WithBot ℕ) < ((p ^ d - 1 : ℕ) : WithBot ℕ) := by
    exact_mod_cast (by omega : 0 < p ^ d - 1)
  have hQ_monic : Q.Monic :=
    (Polynomial.monic_X_pow (p ^ d - 1)).sub_of_left
      (lt_of_le_of_lt Polynomial.degree_C_le (by simpa using hpd_bot))
  have hQ_nd : Q.natDegree = p ^ d - 1 := by
    refine Polynomial.natDegree_eq_of_degree_eq_some ?_
    rw [Polynomial.degree_sub_eq_left_of_degree_lt]
    · simp
    · exact lt_of_le_of_lt Polynomial.degree_C_le (by simpa using hpd_bot)
  obtain ⟨b0, hb0_root⟩ := IsAbsIntegrallyClosed.exists_root Q hQ_monic (by rw [hQ_nd]; omega)
  have hb0_pow : b0 ^ (p ^ d - 1) = coeffC d :=
    sub_eq_zero.mp (by simpa [Q, Polynomial.IsRoot.def] using hb0_root)
  have hb0_pow_pd : b0 ^ (p ^ d) = coeffC d * b0 := by
    calc b0 ^ (p ^ d) = b0 ^ ((p ^ d - 1) + 1) := by rw [Nat.sub_add_cancel (by omega)]
      _ = b0 ^ (p ^ d - 1) * b0 := pow_succ _ _
      _ = coeffC d * b0 := by rw [hb0_pow]
  -- `‖b0.untilt‖ > ‖p‖` because `‖b0.untilt‖^(p^d - 1) = ‖p‖^(expC d) > ‖p‖^(p^d - 1)`.
  have hb0_norm_gt : ‖(p : ℂ_[p])‖ < ‖((b0.untilt : OC (p := p)) : ℂ_[p])‖ := by
    have hp_norm : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by
      have h' : ‖(p : ℚ_[p])‖ = ‖(p : ℂ_[p])‖ := by simpa using (norm_algebraMap' ℂ_[p] (p : ℚ_[p])).symm
      rw [← h', Padic.norm_p]
    have hp_pos : 0 < ‖(p : ℂ_[p])‖ := by rw [hp_norm]; exact inv_pos.mpr (Nat.cast_pos.mpr hp.out.pos)
    have hp_lt1 : ‖(p : ℂ_[p])‖ < 1 := by rw [hp_norm]; exact inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.mpr hp.out.one_lt)
    by_contra hle
    push Not at hle
    have h1 : ‖((b0.untilt : OC (p := p)) : ℂ_[p])‖ ^ (p ^ d - 1) ≤ ‖(p : ℂ_[p])‖ ^ (p ^ d - 1) :=
      pow_le_pow_left₀ (norm_nonneg _) hle _
    have h2 : ‖((b0.untilt : OC (p := p)) : ℂ_[p])‖ ^ (p ^ d - 1) = ‖(p : ℂ_[p])‖ ^ (expC d) := by
      rw [← norm_pow]
      have hcast : ((b0.untilt : OC (p := p)) : ℂ_[p]) ^ (p ^ d - 1) =
          (((b0 ^ (p ^ d - 1)).untilt : OC (p := p)) : ℂ_[p]) := by
        rw [map_pow]; push_cast; rfl
      rw [hcast, hb0_pow, hcoeffC_norm d]
    rw [h2] at h1
    have hlt := pow_lt_pow_right_of_lt_one₀ hp_pos hp_lt1 (hexpC_lt d hd)
    linarith
  -- Construct `bFlat : Fin d → OFlat` with `(bFlat j)^p = (cA j).coeff 0 * bFlat (next j)` and `bFlat 0 = b0`.
  have hperf_OFlat : Function.Surjective (frobenius (OFlat (p := p)) p) := by
    intro z
    let R : Polynomial (OFlat (p := p)) := Polynomial.X ^ p - Polynomial.C z
    have hRm : R.Monic :=
      (Polynomial.monic_X_pow p).sub_of_left
        (lt_of_le_of_lt Polynomial.degree_C_le (by simp; exact_mod_cast hp.out.pos))
    have hRnd : R.natDegree = p := by
      refine Polynomial.natDegree_eq_of_degree_eq_some ?_
      rw [Polynomial.degree_sub_eq_left_of_degree_lt]
      · simp
      · exact lt_of_le_of_lt Polynomial.degree_C_le (by simp; exact_mod_cast hp.out.pos)
    obtain ⟨r₀, hr₀⟩ := IsAbsIntegrallyClosed.exists_root R hRm (by rw [hRnd]; exact hp.out.pos)
    exact ⟨r₀, sub_eq_zero.mp (by simpa [R, Polynomial.IsRoot.def, frobenius_def] using hr₀)⟩
  -- `(cA (idx m)).coeff 0` is not a unit, so the sequence is built backwards from `b0` using `p`-th roots:
  -- define `bBack m` for `m = 0..d` by `bBack 0 = b0` and
  -- `(bBack (m+1))^p = (cA (idx (d - 1 - m))).coeff 0 * bBack m`.
  have hex_bBack : ∀ m : ℕ, m ≤ d → ∃ b : ℕ → OFlat (p := p),
      b 0 = b0 ∧
      (∀ t : ℕ, t < m → (b (t + 1)) ^ p = WittVector.constantCoeff (cA (idx (d - 1 - t))) * b t) := by
    intro m
    induction m with
    | zero => intro _; exact ⟨fun _ => b0, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    | succ m ih =>
      intro hm
      obtain ⟨b, hb0', hbstep⟩ := ih (by omega)
      obtain ⟨r_next, hr_next⟩ := hperf_OFlat (WittVector.constantCoeff (cA (idx (d - 1 - m))) * b m)
      refine ⟨fun t => if t = m + 1 then r_next else b t, by simp [hb0'], fun t ht => ?_⟩
      by_cases htm : t = m
      · subst htm
        simp only [↓reduceIte, show t ≠ t + 1 by omega]
        simpa [frobenius_def] using hr_next
      · have hlt : t < m := by omega
        simp only [show t + 1 ≠ m + 1 by omega, show t ≠ m + 1 by omega, ↓reduceIte]
        exact hbstep t hlt
  obtain ⟨bBack, hbBack0, hbBack_step⟩ := hex_bBack d le_rfl
  -- Show `(bBack m) ^ (p ^ m) = (∏...)` => in particular `(bBack d) ^ (p ^ d) = coeffC d * b0 = b0 ^ (p ^ d)`,
  -- hence `bBack d = b0` by injectivity of `x ↦ x^(p^d)` in char `p`.
  have hbBack_pow : ∀ m : ℕ, m ≤ d →
      (coeffC (d - m)) ^ (p ^ m) * (bBack m) ^ (p ^ m) = coeffC d * b0 := by
    intro m
    induction m with
    | zero =>
      intro _
      simp [hbBack0]
    | succ m ih =>
      intro hm
      have hsub : d - m = (d - (m + 1)) + 1 := by omega
      have h1 := ih (by omega)
      rw [hsub] at h1
      have hc_step : coeffC ((d - (m + 1)) + 1) =
          (coeffC (d - (m + 1))) ^ p * WittVector.constantCoeff (cA (idx (d - 1 - m))) := by
        have hidx_eq : d - (m + 1) = d - 1 - m := by omega
        change (coeffC (d - (m + 1))) ^ p * WittVector.constantCoeff (cA (idx (d - (m + 1)))) = _
        rw [hidx_eq]
      rw [hc_step, mul_pow, ← pow_mul, mul_comm p (p ^ m), ← pow_succ] at h1
      calc coeffC (d - (m + 1)) ^ p ^ (m + 1) * bBack (m + 1) ^ p ^ (m + 1)
          = coeffC (d - (m + 1)) ^ p ^ (m + 1) * (bBack (m + 1) ^ p) ^ p ^ m := by
              rw [← pow_mul, mul_comm p (p ^ m), ← pow_succ]
        _ = coeffC (d - (m + 1)) ^ p ^ (m + 1) *
              (WittVector.constantCoeff (cA (idx (d - 1 - m))) ^ p ^ m * bBack m ^ p ^ m) := by
              rw [hbBack_step m (by omega), mul_pow]
        _ = coeffC d * b0 := by rw [← mul_assoc]; exact h1
  have hbBack_d : bBack d = b0 := by
    have h1 := hbBack_pow d le_rfl
    simp only [Nat.sub_self, coeffC, one_pow, one_mul] at h1
    rw [← hb0_pow_pd] at h1
    exact frobenius_inj (OFlat (p := p)) p |>.iterate d <| by
      simpa [iterate_frobenius] using h1
  -- Define `bFlat : Fin d → OFlat` by `bFlat j = bBack (d - j.val)` (with `bFlat 0 = bBack d = b0`).
  let bFlat : Fin d → OFlat (p := p) := fun j => if j.val = 0 then b0 else bBack (d - j.val)
  have hbFlat0 : bFlat ⟨0, hd⟩ = b0 := by simp [bFlat]
  have hbFlat_eq : ∀ j : Fin d, (bFlat j) ^ p = WittVector.constantCoeff (cA j) * bFlat (finNext hd j) := by
    intro j
    by_cases hj0 : j.val = 0
    · -- `j = 0`: `bFlat 0 = b0 = bBack d`.
      have hj_eq : j = ⟨0, hd⟩ := Fin.ext hj0
      subst hj_eq
      by_cases hd1 : d = 1
      · subst hd1
        have hnext : finNext hd ⟨0, hd⟩ = ⟨0, hd⟩ := Fin.ext (by simp [finNext])
        rw [hnext, hbFlat0]
        have hstep0 := hbBack_step 0 (by omega)
        have hidx0 : idx (1 - 1 - 0) = ⟨0, hd⟩ := Fin.ext (by simp [idx])
        rw [hidx0, hbBack0, hbBack_d] at hstep0
        exact hstep0
      · have hnext : (finNext hd ⟨0, hd⟩).val = 1 := by simp [finNext, Nat.mod_eq_of_lt (by omega : 1 < d)]
        have hnext_ne : (finNext hd ⟨0, hd⟩).val ≠ 0 := by omega
        simp only [bFlat, ↓reduceIte, hnext_ne, hnext]
        rw [← hbBack_d]
        have hstep := hbBack_step (d - 1) (by omega)
        have hidx_eq : idx (d - 1 - (d - 1)) = ⟨0, hd⟩ := by
          ext; simp [idx]
        rw [hidx_eq, Nat.sub_add_cancel hd] at hstep
        exact hstep
    · -- `j.val > 0`:
      have hj_pos : 0 < j.val := Nat.pos_of_ne_zero hj0
      by_cases hjl : j.val + 1 = d
      · have hnext : (finNext hd j).val = 0 := by simp [finNext, hjl]
        simp only [bFlat, hj0, ↓reduceIte, hnext]
        have hdj : d - j.val = 1 := by omega
        rw [hdj]
        have hstep := hbBack_step 0 hd
        have hidx_eq : idx (d - 1 - 0) = j := by
          ext; simp [idx, Nat.mod_eq_of_lt (by omega : d - 1 < d)]; omega
        rw [hidx_eq, hbBack0] at hstep
        exact hstep
      · have hlt : j.val + 1 < d := by omega
        have hnext : (finNext hd j).val = j.val + 1 := by simp [finNext, Nat.mod_eq_of_lt hlt]
        have hnext_ne : (finNext hd j).val ≠ 0 := by omega
        simp only [bFlat, hj0, ↓reduceIte, hnext_ne, hnext]
        have hstep := hbBack_step (d - (j.val + 1)) (by omega)
        have hidx_eq : idx (d - 1 - (d - (j.val + 1))) = j := by
          ext; simp [idx, Nat.mod_eq_of_lt (by omega : d - 1 - (d - (j.val + 1)) < d)]; omega
        have hadd : d - (j.val + 1) + 1 = d - j.val := by omega
        rw [hidx_eq, hadd] at hstep
        exact hstep
  -- Build `x j = γ j * ofAinf (teichmuller (bFlat j)) + zTerm j ∈ pdFil (r j)`.
  let bA : Fin d → Ainf (p := p) := fun j => WittVector.teichmuller p (bFlat j)
  have hdivp_Ainf : ∀ j : Fin d, ∃ qA : Ainf (p := p),
      frobEnd (bA j) - cA j * bA (finNext hd j) = (p : Ainf (p := p)) * qA := by
    intro j
    set diff : Ainf (p := p) := frobEnd (bA j) - cA j * bA (finNext hd j)
    have hcc0 : diff.coeff 0 = 0 := by
      have h1 : (frobEnd (bA j)).coeff 0 = (bFlat j) ^ p := by
        rw [frobEnd_eq_frobenius, WittVector.coeff_frobenius_charP, WittVector.teichmuller_coeff_zero]
      have h2 : (cA j * bA (finNext hd j)).coeff 0 = WittVector.constantCoeff (cA j) * bFlat (finNext hd j) := by
        rw [WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero]; rfl
      change (WittVector.constantCoeff (p := p) diff) = 0
      simp only [diff, map_sub]
      change (frobEnd (bA j)).coeff 0 - (cA j * bA (finNext hd j)).coeff 0 = 0
      rw [h1, h2, hbFlat_eq j, sub_self]
    let w' : Ainf (p := p) := WittVector.mk p (fun m => diff.coeff (m + 1))
    have hwV : WittVector.verschiebung w' = diff := by
      ext m; cases m with
      | zero => rw [WittVector.verschiebung_coeff_zero]; exact hcc0.symm
      | succ m => rw [WittVector.verschiebung_coeff_succ, WittVector.coeff_mk]
    obtain ⟨qA, hqA⟩ := WittVector.frobenius_surjective_of_perfect p hperf_OFlat w'
    refine ⟨qA, ?_⟩
    rw [← hwV, ← hqA, WittVector.verschiebung_frobenius, mul_comm]
  let zTerm : Fin d → Acris (p := p) := fun j =>
    -(vinv (finPrev hd j) * (uAcris (finPrev hd j) * (z2 (finPrev hd j) * Acris.ofAinf (bA j))))
  have hzTerm_p : ∀ j : Fin d, zTerm j ∈ Acris.pdFil (p := p) p := fun j =>
    Submodule.neg_mem _ (Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ (hz2 _))))
  have hzTerm_r : ∀ j : Fin d, zTerm j ∈ Acris.pdFil (p := p) (r j) := fun j =>
    Acris.pdFil_antitone (by have := hr j; omega) (hzTerm_p j)
  let x : ∀ j : Fin d, Acris.pdFil (p := p) (r j) := fun j =>
    ⟨γ j * Acris.ofAinf (bA j) + zTerm j,
      Submodule.add_mem _ (Ideal.mul_mem_right _ _ (hγ j)) (hzTerm_r j)⟩
  -- Verify `divFrob (r j) (x j) ≡ v j * (x (next j)).1 (mod p)`.
  have hx_cong : ∀ j : Fin d,
      AcrisMod.divFrob (p := p) 1 (r j) (Nat.le_of_lt (hr j))
        ⟨AcrisMod.mk 1 (x j).1, Ideal.mem_map_of_mem (AcrisMod.mk (p := p) 1).toRingHom (x j).2⟩ =
      AcrisMod.ofWittMod (p := p) ι 1 (cW j).val * AcrisMod.mk 1 (x (finNext hd j)).1 := by
    intro j
    rw [AcrisMod.divFrob_mk 1 (r j) (Nat.le_of_lt (hr j)) (x j), ← hv_mk j, ← map_mul,
      ← sub_eq_zero, ← map_sub (AcrisMod.mk (p := p) 1)]
    change Ideal.Quotient.mk (Ideal.span {(p : Acris (p := p)) ^ 1}) _ = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, pow_one]
    obtain ⟨w1, hw1⟩ := Acris.p_dvd_divFrob_of_mem_pdFil_p (hr j) (hzTerm_p j)
    obtain ⟨qA, hqA⟩ := hdivp_Ainf j
    let x1 : Acris.pdFil (p := p) (r j) := ⟨γ j * Acris.ofAinf (bA j), Ideal.mul_mem_right _ _ (hγ j)⟩
    let xz : Acris.pdFil (p := p) (r j) := ⟨zTerm j, hzTerm_r j⟩
    have hx_split : x j = x1 + xz := Subtype.ext rfl
    have hdiv_x1 : Acris.divFrob (r j) (Nat.le_of_lt (hr j)) x1 = uAcris j * Acris.ofAinf (frobEnd (bA j)) := by
      rw [Acris.divFrob_mul_right (r j) (Nat.le_of_lt (hr j)) ⟨γ j, hγ j⟩ (Acris.ofAinf (bA j))]
      congr 1
      exact Acris.act_ofAinf (Multiplicative.ofAdd 1, 1) (bA j)
    have hvγ_eq : v j * γ (finNext hd j) = uAcris j * Acris.ofAinf (cA j) + uAcris j * z2 j := by
      calc v j * γ (finNext hd j)
          = (uAcris j * uinv j) * (v j * γ (finNext hd j)) := by rw [huinv j, one_mul]
        _ = uAcris j * (uinv j * (v j * γ (finNext hd j))) := by ring
        _ = uAcris j * (Acris.ofAinf (cA j) + z2 j) := by rw [hc2 j]
        _ = uAcris j * Acris.ofAinf (cA j) + uAcris j * z2 j := by ring
    have hfb : Acris.ofAinf (frobEnd (bA j)) - Acris.ofAinf (cA j) * Acris.ofAinf (bA (finNext hd j)) =
        (p : Acris (p := p)) * Acris.ofAinf qA := by
      have h := congrArg (Acris.ofAinf (p := p)) hqA
      simpa only [map_sub, map_mul, map_natCast] using h
    have hznext : zTerm (finNext hd j) =
        -(vinv j * (uAcris j * (z2 j * Acris.ofAinf (bA (finNext hd j))))) := by
      simp only [zTerm, finPrev_finNext]
    refine ⟨w1 + uAcris j * Acris.ofAinf qA, ?_⟩
    rw [hx_split, map_add, hdiv_x1, hw1]
    change uAcris j * Acris.ofAinf (frobEnd (bA j)) + (p : Acris (p := p)) * w1 -
        v j * (γ (finNext hd j) * Acris.ofAinf (bA (finNext hd j)) + zTerm (finNext hd j)) =
      (p : Acris (p := p)) * (w1 + uAcris j * Acris.ofAinf qA)
    rw [hznext]
    linear_combination uAcris j * hfb - hvγ_eq * Acris.ofAinf (bA (finNext hd j)) +
      (hv_inv j) * (uAcris j * (z2 j * Acris.ofAinf (bA (finNext hd j))))
  -- Assemble `t : TcrisHom M P` sending `w : Fin d → k` to `∑ j, ofWittMod (eq1.symm (w j)) * mk 1 (x j)`.
  let xMod : Fin d → AcrisMod (p := p) 1 := fun j => AcrisMod.mk 1 (x j).1
  let tLin : M.Carrier →ₗ[WittMod p k 1] P.Carrier :=
    { toFun := fun w => ∑ j : Fin d, AcrisMod.ofWittMod (p := p) ι 1 (eq1.symm (w j)) * xMod j
      map_add' := fun w₁ w₂ => by
        change (∑ j : Fin d, AcrisMod.ofWittMod (p := p) ι 1 (eq1.symm (w₁ j + w₂ j)) * xMod j) =
          (∑ j : Fin d, AcrisMod.ofWittMod (p := p) ι 1 (eq1.symm (w₁ j)) * xMod j) +
            (∑ j : Fin d, AcrisMod.ofWittMod (p := p) ι 1 (eq1.symm (w₂ j)) * xMod j)
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_add, map_add, add_mul]
      map_smul' := fun c w => by
        change (∑ j : Fin d, AcrisMod.ofWittMod (p := p) ι 1 (eq1.symm (eq1 c * w j)) * xMod j) =
          AcrisMod.ofWittMod (p := p) ι 1 c *
            ∑ j : Fin d, AcrisMod.ofWittMod (p := p) ι 1 (eq1.symm (w j)) * xMod j
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_mul, RingEquiv.symm_apply_apply, map_mul, mul_assoc] }
  have ht_fil : ∀ (i : ℕ), i ≤ p - 1 → Submodule.map tLin (M.fil i) ≤ P.fil i := by
    intro i _
    rintro _ ⟨w, hw, rfl⟩
    change (∑ j : Fin d, AcrisMod.ofWittMod (p := p) ι 1 (eq1.symm (w j)) * xMod j) ∈ AcrisMod.fil (p := p) 1 i
    refine Submodule.sum_mem _ fun j _ => ?_
    by_cases hri : r j < i
    · have hw0 : w j = 0 := hw j hri
      rw [hw0, map_zero, map_zero, zero_mul]
      exact Submodule.zero_mem _
    · have hle : i ≤ r j := by omega
      exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (Acris.pdFil_antitone hle (x j).2))
  have ht_comm : ∀ (i : ℕ) (hi : i ≤ p - 1) (w : M.fil i),
      tLin (M.divFrob i w) = P.divFrob i hi ⟨tLin w.1, ht_fil i hi ⟨w.1, w.2, rfl⟩⟩ := by
    intro i hi w
    -- Expand `w.1 = ∑ j, w.1 j • Pi.single j 1`, keep only terms with `i ≤ r j` (all others have `w.1 j = 0`).
    have hRHS_sum : P.divFrob i hi ⟨tLin w.1, ht_fil i hi ⟨w.1, w.2, rfl⟩⟩ =
        ∑ j : Fin d,
          if r j = i then
            AcrisMod.ofWittMod (p := p) ι 1 (WittMod.frob p k 1 (eq1.symm (w.1 j))) *
              (AcrisMod.ofWittMod (p := p) ι 1 (cW j).val * xMod (finNext hd j))
          else 0 := by
      let term : Fin d → AcrisMod (p := p) 1 := fun j =>
        AcrisMod.ofWittMod (p := p) ι 1 (eq1.symm (w.1 j)) * xMod j
      have hterm_fil : ∀ j : Fin d, term j ∈ AcrisMod.fil (p := p) 1 i := fun j => by
        by_cases hri : r j < i
        · have hw0 : w.1 j = 0 := w.2 j hri
          simp only [term, hw0, map_zero, zero_mul]; exact Submodule.zero_mem _
        · exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (Acris.pdFil_antitone (by omega) (x j).2))
      have hsub_sum : (⟨tLin w.1, ht_fil i hi ⟨w.1, w.2, rfl⟩⟩ : (AcrisMod.fil (p := p) 1 i).restrictScalars ℤ_[p]) =
          ∑ j : Fin d, ⟨term j, hterm_fil j⟩ := by
        apply Subtype.ext
        change (∑ j : Fin d, term j) = (∑ j : Fin d, (⟨term j, hterm_fil j⟩ : (AcrisMod.fil (p := p) 1 i).restrictScalars ℤ_[p])).1
        rw [Submodule.coe_sum]
      change AcrisMod.divFrob 1 i hi ⟨tLin w.1, _⟩ = _
      rw [hsub_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hri : r j < i
      · have hne : r j ≠ i := by omega
        have hw0 : w.1 j = 0 := w.2 j hri
        have hsub0 : (⟨term j, hterm_fil j⟩ : (AcrisMod.fil (p := p) 1 i).restrictScalars ℤ_[p]) = 0 :=
          Subtype.ext (by simp [term, hw0])
        rw [hsub0, map_zero, if_neg hne]
      · by_cases hreq : r j = i
        · rw [if_pos hreq]
          -- `divFrob i (ofWittMod c * xMod j) = ofWittMod (frob c) * divFrob (r j) (xMod j)`.
          obtain ⟨cw, hcw⟩ := Ideal.Quotient.mk_surjective (I := Ideal.span {(p : WittVector p k) ^ 1}) (eq1.symm (w.1 j))
          have hcw_eq : AcrisMod.ofWittMod (p := p) ι 1 (eq1.symm (w.1 j)) = AcrisMod.mk 1 (Acris.ofWitt ι cw) := by
            rw [← hcw]; exact AcrisMod.ofWittMod_mk ι 1 cw
          have hcfrob_eq : AcrisMod.ofWittMod (p := p) ι 1 (WittMod.frob p k 1 (eq1.symm (w.1 j))) =
              AcrisMod.mk 1 (Acris.frob (Acris.ofWitt ι cw)) := by
            rw [← hcw]
            change AcrisMod.ofWittMod (p := p) ι 1 (WittMod.frob p k 1 (WittMod.mk p k 1 cw)) = _
            rw [WittMod.frob_mk, AcrisMod.ofWittMod_mk]
            congr 1
            change Acris.ofAinf (WittVector.map ι (WittVector.frobenius cw)) =
              Acris.frob (Acris.ofAinf (WittVector.map ι cw))
            rw [Acris.frob, Acris.act_ofAinf]
            change Acris.ofAinf (WittVector.map ι (WittVector.frobenius cw)) =
              Acris.ofAinf (frobEnd (WittVector.map ι cw))
            rw [frobEnd_eq_frobenius]
            congr 1
            ext m
            rw [WittVector.map_coeff, WittVector.coeff_frobenius_charP, WittVector.coeff_frobenius_charP,
              WittVector.map_coeff, map_pow]
          have hsub_j : (⟨term j, hterm_fil j⟩ : (AcrisMod.fil (p := p) 1 i).restrictScalars ℤ_[p]) =
              ⟨AcrisMod.mk 1 ((x j).1 * Acris.ofWitt ι cw),
                Ideal.mem_map_of_mem (AcrisMod.mk (p := p) 1).toRingHom (Ideal.mul_mem_right _ _ (hreq ▸ (x j).2))⟩ :=
            Subtype.ext (by
              change AcrisMod.ofWittMod (p := p) ι 1 (eq1.symm (w.1 j)) * AcrisMod.mk 1 (x j).1 = _
              rw [hcw_eq, ← map_mul, mul_comm])
          rw [hsub_j, AcrisMod.divFrob_mk 1 i hi ⟨(x j).1 * Acris.ofWitt ι cw, Ideal.mul_mem_right _ _ (hreq ▸ (x j).2)⟩,
            Acris.divFrob_mul_right i hi ⟨(x j).1, hreq ▸ (x j).2⟩ (Acris.ofWitt ι cw),
            map_mul, mul_comm, ← hcfrob_eq]
          congr 1
          have hdiv_rj := hx_cong j
          rw [AcrisMod.divFrob_mk 1 (r j) (Nat.le_of_lt (hr j)) (x j)] at hdiv_rj
          subst hreq
          exact hdiv_rj
        · rw [if_neg hreq]
          -- `i < r j`, so `x j ∈ pdFil (i + 1)`, hence `divFrob i (x j) ∈ p * Acris`, hence `0` in `AcrisMod 1`.
          have hilt : i + 1 ≤ r j := by omega
          obtain ⟨cw, hcw⟩ := Ideal.Quotient.mk_surjective (I := Ideal.span {(p : WittVector p k) ^ 1}) (eq1.symm (w.1 j))
          have hcw_eq : AcrisMod.ofWittMod (p := p) ι 1 (eq1.symm (w.1 j)) = AcrisMod.mk 1 (Acris.ofWitt ι cw) := by
            rw [← hcw]; exact AcrisMod.ofWittMod_mk ι 1 cw
          have hx_succ : (x j).1 ∈ Acris.pdFil (p := p) (i + 1) := Acris.pdFil_antitone hilt (x j).2
          have hsub_j : (⟨term j, hterm_fil j⟩ : (AcrisMod.fil (p := p) 1 i).restrictScalars ℤ_[p]) =
              ⟨AcrisMod.mk 1 ((x j).1 * Acris.ofWitt ι cw),
                Ideal.mem_map_of_mem (AcrisMod.mk (p := p) 1).toRingHom
                  (Ideal.mul_mem_right _ _ (Acris.pdFil_antitone (by omega) (x j).2))⟩ :=
            Subtype.ext (by
              change AcrisMod.ofWittMod (p := p) ι 1 (eq1.symm (w.1 j)) * AcrisMod.mk 1 (x j).1 = _
              rw [hcw_eq, ← map_mul, mul_comm])
          rw [hsub_j, AcrisMod.divFrob_mk 1 i hi ⟨(x j).1 * Acris.ofWitt ι cw, Ideal.mul_mem_right _ _ (Acris.pdFil_antitone (by omega) (x j).2)⟩,
            Acris.divFrob_mul_right i hi ⟨(x j).1, Acris.pdFil_antitone (by omega) (x j).2⟩ (Acris.ofWitt ι cw)]
          have hsucc := Acris.divFrob_succ (p := p) (by have := hr j; omega : i + 1 ≤ p - 1) ⟨(x j).1, hx_succ⟩
          rw [hsucc, map_mul, map_mul, map_natCast,
            show (p : AcrisMod (p := p) 1) = 0 from by
              simpa [pow_one] using AcrisMod.natCast_p_pow_eq_zero' (p := p) 1,
            zero_mul, zero_mul]
    rw [hRHS_sum]
    -- Reindex the LHS sum over `j' = finNext hd j`.
    change (∑ j' : Fin d, AcrisMod.ofWittMod (p := p) ι 1 (eq1.symm
      (if r (finPrev hd j') = i then (if j'.val = 0 then u.val else 1) * (w.1 (finPrev hd j')) ^ p else 0)) * xMod j') = _
    let eNext : Fin d ≃ Fin d :=
      { toFun := finNext hd
        invFun := finPrev hd
        left_inv := finPrev_finNext hd
        right_inv := finNext_finPrev hd }
    rw [← Equiv.sum_comp eNext]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [eNext, Equiv.coe_fn_mk, finPrev_finNext]
    by_cases hreq : r j = i
    · rw [if_pos hreq, if_pos hreq]
      have hcw_val : eq1 (cW j).val = if (finNext hd j).val = 0 then u.val else 1 := by
        dsimp only [cW, uW]
        split_ifs
        · exact RingEquiv.apply_symm_apply eq1 u.val
        · exact map_one eq1
      have hfrob_w : WittMod.frob p k 1 (eq1.symm (w.1 j)) = eq1.symm ((w.1 j) ^ p) := by
        apply eq1.injective
        rw [WittMod.equivModOne_frob, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply, frobenius_def]
      rw [hfrob_w, ← hcw_val, map_mul, RingEquiv.symm_apply_apply, map_mul]
      ring
    · rw [if_neg hreq, if_neg hreq, map_zero, map_zero, zero_mul]
  let t : TcrisHom M P := { toLinearMap := tLin, map_fil := ht_fil, comm_divFrob := ht_comm }
  -- Prove `t ≠ 0` by evaluating at `Pi.single ⟨0, hd⟩ 1` and showing `xMod ⟨0, hd⟩ ≠ 0`.
  refine ⟨⟨t, 0, fun ht0 => ?_⟩⟩
  have h0 : xMod ⟨0, hd⟩ = 0 := by
    have h1 := congrArg (fun f : TcrisHom M P => f.toLinearMap (Pi.single ⟨0, hd⟩ (1 : k))) ht0
    change (∑ j : Fin d, AcrisMod.ofWittMod (p := p) ι 1 (eq1.symm ((Pi.single ⟨0, hd⟩ (1 : k) : Fin d → k) j)) * xMod j) = 0 at h1
    rw [Finset.sum_eq_single ⟨0, hd⟩] at h1
    · simpa [Pi.single_eq_same] using h1
    · intro j _ hne
      rw [Pi.single_eq_of_ne hne, map_zero, map_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- `xMod 0 = 0` means `(p : Acris) ∣ γ 0 * ofAinf (bA 0) + zTerm 0`, contradicting `‖b0.untilt‖ > ‖p‖`.
  have hp_dvd_x0 : (p : Acris (p := p)) ∣ γ ⟨0, hd⟩ * Acris.ofAinf (bA ⟨0, hd⟩) + zTerm ⟨0, hd⟩ := by
    change Ideal.Quotient.mk (Ideal.span {(p : Acris (p := p)) ^ 1}) _ = 0 at h0
    simpa [pow_one] using Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  have hfac := Acris.factorial_mul_pd (r ⟨0, hd⟩) (Acris.ofAinf (xi (p := p))) Acris.ofAinf_xi_mem_pdIdeal
  have hp_dvd_fac : (p : Acris (p := p)) ∣
      Acris.ofAinf (xi (p := p) ^ (r ⟨0, hd⟩) * bA ⟨0, hd⟩) + ((r ⟨0, hd⟩)! : Acris (p := p)) * zTerm ⟨0, hd⟩ := by
    rcases hp_dvd_x0 with ⟨w, hw⟩
    refine ⟨((r ⟨0, hd⟩)! : Acris (p := p)) * w, ?_⟩
    have hm : Acris.ofAinf (xi (p := p) ^ (r ⟨0, hd⟩) * bA ⟨0, hd⟩) =
        ((r ⟨0, hd⟩)! : Acris (p := p)) * (γ ⟨0, hd⟩ * Acris.ofAinf (bA ⟨0, hd⟩)) := by
      rw [map_mul, map_pow, ← hfac]; ring
    rw [hm, ← mul_add, hw]; ring
  have hdvd_oflat := Acris.xi_pow_p_dvd_constantCoeff_of_mem_p_add_pdFil_p
    (Ideal.mul_mem_left _ _ (hzTerm_p ⟨0, hd⟩)) hp_dvd_fac
  rw [map_mul, map_pow] at hdvd_oflat
  have hbA0_cc : WittVector.constantCoeff (bA ⟨0, hd⟩) = b0 := by
    change (WittVector.teichmuller p (bFlat ⟨0, hd⟩)).coeff 0 = b0
    rw [WittVector.teichmuller_coeff_zero, hbFlat0]
  rw [hbA0_cc] at hdvd_oflat
  rcases hdvd_oflat with ⟨q, hq⟩
  have hcast_eq := congrArg (fun a : OFlat (p := p) => ((a.untilt : OC (p := p)) : ℂ_[p])) hq
  have hnorm_eq := congrArg norm hcast_eq
  simp only [map_mul, map_pow] at hnorm_eq
  have hL : ‖((((WittVector.constantCoeff (xi (p := p))).untilt ^ (r ⟨0, hd⟩) * b0.untilt : OC (p := p)) : ℂ_[p]))‖ =
      ‖(p : ℂ_[p])‖ ^ (r ⟨0, hd⟩) * ‖((b0.untilt : OC (p := p)) : ℂ_[p])‖ := by
    have : (((WittVector.constantCoeff (xi (p := p))).untilt ^ (r ⟨0, hd⟩) * b0.untilt : OC (p := p)) : ℂ_[p]) =
        (((WittVector.constantCoeff (xi (p := p))).untilt : OC (p := p)) : ℂ_[p]) ^ (r ⟨0, hd⟩) *
          ((b0.untilt : OC (p := p)) : ℂ_[p]) := by push_cast; rfl
    rw [this, norm_mul, norm_pow, norm_untilt_constantCoeff_xi]
  have hR : ‖((((WittVector.constantCoeff (xi (p := p))).untilt ^ p * q.untilt : OC (p := p)) : ℂ_[p]))‖ ≤
      ‖(p : ℂ_[p])‖ ^ p := by
    have : (((WittVector.constantCoeff (xi (p := p))).untilt ^ p * q.untilt : OC (p := p)) : ℂ_[p]) =
        (((WittVector.constantCoeff (xi (p := p))).untilt : OC (p := p)) : ℂ_[p]) ^ p *
          ((q.untilt : OC (p := p)) : ℂ_[p]) := by push_cast; rfl
    rw [this, norm_mul, norm_pow, norm_untilt_constantCoeff_xi]
    calc ‖(p : ℂ_[p])‖ ^ p * ‖((q.untilt : OC (p := p)) : ℂ_[p])‖
        ≤ ‖(p : ℂ_[p])‖ ^ p * 1 := mul_le_mul_of_nonneg_left (mem_valRingCp.mp q.untilt.2) (pow_nonneg (norm_nonneg _) _)
      _ = ‖(p : ℂ_[p])‖ ^ p := mul_one _
  rw [hL] at hnorm_eq
  have hp_norm : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by
    have h' : ‖(p : ℚ_[p])‖ = ‖(p : ℂ_[p])‖ := by simpa using (norm_algebraMap' ℂ_[p] (p : ℚ_[p])).symm
    rw [← h', Padic.norm_p]
  have hp_pos : 0 < ‖(p : ℂ_[p])‖ := by rw [hp_norm]; exact inv_pos.mpr (Nat.cast_pos.mpr hp.out.pos)
  have hp_lt1 : ‖(p : ℂ_[p])‖ < 1 := by rw [hp_norm]; exact inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.mpr hp.out.one_lt)
  have hlt1 : ‖(p : ℂ_[p])‖ ^ p < ‖(p : ℂ_[p])‖ ^ (r ⟨0, hd⟩ + 1) :=
    pow_lt_pow_right_of_lt_one₀ hp_pos hp_lt1 (by have := hr ⟨0, hd⟩; omega)
  have hlt2 : ‖(p : ℂ_[p])‖ ^ (r ⟨0, hd⟩ + 1) < ‖(p : ℂ_[p])‖ ^ (r ⟨0, hd⟩) * ‖((b0.untilt : OC (p := p)) : ℂ_[p])‖ := by
    rw [pow_succ]
    exact mul_lt_mul_of_pos_left hb0_norm_gt (pow_pos hp_pos _)
  linarith

/-- **Nonvanishing on `HasCyclicSimpleDevissage`:**
If `M` has `HasCyclicSimpleDevissage` and `Nontrivial M.Carrier`, then `Nontrivial (TcrisHom M P)`. -/
theorem TcrisHom.nontrivial_of_cyclicSimpleDevissage.{u, v, w}
    {k : Type u} [Field k] [CharP k p] (hperf : Function.Surjective (frobenius k p))
    (ι : k →+* OFlat (p := p))
    {Γ : Type w} [Group Γ] (ψ : Γ →* Gp p) (hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x)
    {M : FLModule.{u, v} (@WittMod p ⟨hp.out⟩ k _ 1) (@WittMod.frob p ⟨hp.out⟩ k _ _ 1) p}
    (hM : FLModule.HasCyclicSimpleDevissage (p := p) hperf M)
    (hnt : Nontrivial M.Carrier) :
    Nontrivial (TcrisHom M (AcrisModUnramTarget (p := p) ι 1 ψ hfix)) := by
  haveI : Fact p.Prime := ⟨hp.out⟩
  let P := AcrisModUnramTarget (p := p) ι 1 ψ hfix
  induction hM with
  | zero M hsub =>
    exact absurd hnt (not_nontrivial_iff_subsingleton.mpr hsub)
  | rankOneUnit M r hr u e =>
    have hntR := TcrisHom.nontrivial_rankOneUnit_unram hperf ι le_rfl r hr u ψ hfix
    obtain ⟨t₁, t₂, hne⟩ := hntR
    refine ⟨⟨TcrisHom.map P e.hom t₁, TcrisHom.map P e.hom t₂, fun h => hne ?_⟩⟩
    have hinv := congrArg (TcrisHom.map P e.inv) h
    rw [← TcrisHom.map_comp, ← TcrisHom.map_comp, e.hom_inv, TcrisHom.map_id_apply, TcrisHom.map_id_apply] at hinv
    exact hinv
  | cyclicSimple M d hd r hr u e =>
    have hntC := TcrisHom.nontrivial_cyclicSimpleWittModOne hperf ι ψ hfix d hd r hr u
    obtain ⟨t₁, t₂, hne⟩ := hntC
    refine ⟨⟨TcrisHom.map P e.hom t₁, TcrisHom.map P e.hom t₂, fun h => hne ?_⟩⟩
    have hinv := congrArg (TcrisHom.map P e.inv) h
    rw [← TcrisHom.map_comp, ← TcrisHom.map_comp, e.hom_inv, TcrisHom.map_id_apply, TcrisHom.map_id_apply] at hinv
    exact hinv
  | @ext A E B S hA hB ihA ihB =>
    by_cases hA_nt : Nontrivial A.Carrier
    · obtain ⟨t₁, t₂, hne⟩ := ihA hA_nt
      have hsurj := TcrisHom.map_surjective_of_cyclicSimpleDevissage (p := p) hperf ι ψ hfix hB S
      obtain ⟨g₁, hg₁⟩ := hsurj t₁
      obtain ⟨g₂, hg₂⟩ := hsurj t₂
      exact ⟨⟨g₁, g₂, fun h => hne (by rw [← hg₁, ← hg₂, h])⟩⟩
    · have hA_sub : Subsingleton A.Carrier := not_nontrivial_iff_subsingleton.mp hA_nt
      have hB_nt : Nontrivial B.Carrier := by
        obtain ⟨e₁, e₂, hne⟩ := hnt
        refine ⟨⟨S.π.toLinearMap e₁, S.π.toLinearMap e₂, fun h => hne ?_⟩⟩
        have hker : e₁ - e₂ ∈ LinearMap.ker S.π.toLinearMap := by
          rw [LinearMap.mem_ker, map_sub, h, sub_self]
        rw [← S.exact] at hker
        rcases hker with ⟨a, ha⟩
        have ha0 : a = 0 := hA_sub.elim a 0
        rw [ha0, map_zero] at ha
        exact sub_eq_zero.mp ha.symm
      obtain ⟨t₁, t₂, hne⟩ := ihB hB_nt
      have hinj := TcrisHom.map_π_injective P S
      exact ⟨⟨TcrisHom.map P S.π t₁, TcrisHom.map P S.π t₂, fun h => hne (hinj h)⟩⟩

/-- Helper: `WittMod.frob p k 1` is surjective when `frobenius k p` is surjective. -/
private lemma wittMod_frob_one_surjective
    {k : Type*} [Field k] [CharP k p] (hperf : Function.Surjective (frobenius k p)) :
    letI : Fact p.Prime := ⟨hp.out⟩
    Function.Surjective (WittMod.frob p k 1) := by
  have : Fact p.Prime := ⟨hp.out⟩
  let eq1 : WittMod p k 1 ≃+* k := WittMod.equivModOne p hperf
  intro y
  obtain ⟨c, hc⟩ := hperf (eq1 y)
  refine ⟨eq1.symm c, eq1.injective ?_⟩
  rw [WittMod.equivModOne_frob p hperf, RingEquiv.apply_symm_apply, hc]

/-- Helper: `IsFiniteLength (WittMod p k 1) M.Carrier` implies `Module.Finite k` on `restrictScalars`. -/
private lemma module_finite_of_isFiniteLength_wittModOne
    {k : Type*} [Field k] [CharP k p] (hperf : Function.Surjective (frobenius k p))
    (M : FLModule (@WittMod p ⟨hp.out⟩ k _ 1) (@WittMod.frob p ⟨hp.out⟩ k _ _ 1) p)
    (hfl : IsFiniteLength (@WittMod p ⟨hp.out⟩ k _ 1) M.Carrier) :
    letI : Fact p.Prime := ⟨hp.out⟩
    let eq1 : WittMod p k 1 ≃+* k := WittMod.equivModOne p hperf
    have hσ_eq1 : ∀ c : k, eq1.symm (frobenius k p c) = WittMod.frob p k 1 (eq1.symm c) := fun c => by
      apply eq1.injective
      rw [RingEquiv.apply_symm_apply, WittMod.equivModOne_frob, RingEquiv.apply_symm_apply]
    Module.Finite k (M.restrictScalars eq1.symm.toRingHom hσ_eq1 (wittMod_frob_one_surjective hperf)).Carrier := by
  have : Fact p.Prime := ⟨hp.out⟩
  let eq1 : WittMod p k 1 ≃+* k := WittMod.equivModOne p hperf
  have hσ_eq1 : ∀ c : k, eq1.symm (frobenius k p c) = WittMod.frob p k 1 (eq1.symm c) := fun c => by
    apply eq1.injective
    rw [RingEquiv.apply_symm_apply, WittMod.equivModOne_frob, RingEquiv.apply_symm_apply]
  let Mk := M.restrictScalars eq1.symm.toRingHom hσ_eq1 (wittMod_frob_one_surjective hperf)
  have hNoethW : IsNoetherian (WittMod p k 1) M.Carrier :=
    (isFiniteLength_iff_isNoetherian_isArtinian.mp hfl).1
  let toSub : Submodule k Mk.Carrier ↪o Submodule (WittMod p k 1) M.Carrier :=
    { toFun := fun S =>
        { carrier := S.carrier
          add_mem' := S.add_mem'
          zero_mem' := S.zero_mem'
          smul_mem' := fun r x hx => by
            have h1 := S.smul_mem (eq1 r) hx
            change eq1.symm (eq1 r) • x ∈ S.carrier at h1
            rwa [eq1.symm_apply_apply] at h1 }
      inj' := fun S₁ S₂ h => by ext x; exact SetLike.ext_iff.mp h x
      map_rel_iff' := fun {_ _} => Iff.rfl }
  have hNoethK : IsNoetherian k Mk.Carrier :=
    isNoetherian_iff.mpr (RelHomClass.wellFounded toSub.gtEmbedding (isNoetherian_iff.mp hNoethW))
  exact Module.finite_def.mpr (IsNoetherian.noetherian ⊤)

/-- Helper: `TcrisHom` equivalence under base change `k ↪ AlgebraicClosure k` (ignoring `Γ`). -/
private def tcrisHom_algClosure_equiv.{u, v, w}
    {k : Type u} [Field k] [CharP k p] (hperf : Function.Surjective (frobenius k p))
    (ι : k →+* OFlat (p := p))
    (ιbar : AlgebraicClosure k →+* OFlat (p := p))
    (hιbar : ιbar.comp (algebraMap k (AlgebraicClosure k)) = ι)
    {Γ : Type w} [Group Γ] (ψ : Γ →* Gp p) (hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x)
    (M : FLModule.{u, v} (@WittMod p ⟨hp.out⟩ k _ 1) (@WittMod.frob p ⟨hp.out⟩ k _ _ 1) p) :
    letI : Fact p.Prime := ⟨hp.out⟩
    let kbar := AlgebraicClosure k
    haveI : CharP kbar p := charP_of_injective_algebraMap (algebraMap k kbar).injective p
    let hperfbar := frobenius_surjective_of_isAlgClosed (p := p) kbar
    let eq1 : WittMod p k 1 ≃+* k := WittMod.equivModOne p hperf
    let eq1bar : WittMod p kbar 1 ≃+* kbar := WittMod.equivModOne p hperfbar
    have hσ_eq1 : ∀ c : k, eq1.symm (frobenius k p c) = WittMod.frob p k 1 (eq1.symm c) := fun c => by
      apply eq1.injective
      rw [RingEquiv.apply_symm_apply, WittMod.equivModOne_frob, RingEquiv.apply_symm_apply]
    have hσ_k : ∀ c : k, algebraMap k kbar (frobenius k p c) = frobenius kbar p (algebraMap k kbar c) :=
      fun c => by simp [frobenius_def, map_pow]
    let Mk := M.restrictScalars eq1.symm.toRingHom hσ_eq1 (wittMod_frob_one_surjective hperf)
    let Mbar := Mk.baseChange kbar (frobenius kbar p) hσ_k
    let MbarW := Mbar.restrictScalars eq1bar.toRingHom (WittMod.equivModOne_frob p hperfbar) hperfbar
    let P := AcrisModUnramTarget (p := p) ι 1 ψ hfix
    let Pbar := AcrisModUnramTarget (p := p) ιbar 1 (1 : PUnit →* Gp p) (fun _ _ => one_smul _ _)
    TcrisHom M P ≃+ TcrisHom MbarW Pbar := by
  have : Fact p.Prime := ⟨hp.out⟩
  let kbar := AlgebraicClosure k
  haveI : CharP kbar p := charP_of_injective_algebraMap (algebraMap k kbar).injective p
  let hperfbar := frobenius_surjective_of_isAlgClosed (p := p) kbar
  let eq1 : WittMod p k 1 ≃+* k := WittMod.equivModOne p hperf
  let eq1bar : WittMod p kbar 1 ≃+* kbar := WittMod.equivModOne p hperfbar
  have hσ_eq1 : ∀ c : k, eq1.symm (frobenius k p c) = WittMod.frob p k 1 (eq1.symm c) := fun c => by
    apply eq1.injective
    rw [RingEquiv.apply_symm_apply, WittMod.equivModOne_frob, RingEquiv.apply_symm_apply]
  have hσ_eq1bar : ∀ c : kbar, eq1bar.symm (frobenius kbar p c) = WittMod.frob p kbar 1 (eq1bar.symm c) := fun c => by
    apply eq1bar.injective
    rw [RingEquiv.apply_symm_apply, WittMod.equivModOne_frob, RingEquiv.apply_symm_apply]
  have hσ_k : ∀ c : k, algebraMap k kbar (frobenius k p c) = frobenius kbar p (algebraMap k kbar c) :=
    fun c => by simp [frobenius_def, map_pow]
  let Mk := M.restrictScalars eq1.symm.toRingHom hσ_eq1 (wittMod_frob_one_surjective hperf)
  let Mbar := Mk.baseChange kbar (frobenius kbar p) hσ_k
  let MbarW := Mbar.restrictScalars eq1bar.toRingHom (WittMod.equivModOne_frob p hperfbar) hperfbar
  let P := AcrisModUnramTarget (p := p) ι 1 ψ hfix
  let Pbar := AcrisModUnramTarget (p := p) ιbar 1 (1 : PUnit →* Gp p) (fun _ _ => one_smul _ _)
  let Pkbar : FLPeriodTarget kbar (frobenius kbar p) p PUnit := Pbar.restrictScalars eq1bar.symm.toRingHom hσ_eq1bar
  let Pk : FLPeriodTarget k (frobenius k p) p PUnit := Pkbar.restrictScalars (algebraMap k kbar) hσ_k
  have hofWitt_compat : ∀ x : WittMod p k 1,
      AcrisMod.ofWittMod (p := p) ι 1 x = AcrisMod.ofWittMod (p := p) ιbar 1 (eq1bar.symm (algebraMap k kbar (eq1 x))) := by
    intro x
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective (I := Ideal.span {(p : WittVector p k) ^ 1}) x
    have h1 : WittMod.mk p k 1 w = WittMod.mk p k 1 (WittVector.teichmuller p (w.coeff 0)) := by
      apply eq1.injective
      rw [WittMod.equivModOne_mk, WittMod.equivModOne_mk, WittVector.teichmuller_coeff_zero]
    have h2 : eq1bar.symm (algebraMap k kbar (eq1 (WittMod.mk p k 1 w))) =
        WittMod.mk p kbar 1 (WittVector.teichmuller p (algebraMap k kbar (w.coeff 0))) := by
      apply eq1bar.injective
      rw [RingEquiv.apply_symm_apply, WittMod.equivModOne_mk, WittMod.equivModOne_mk,
        WittVector.teichmuller_coeff_zero]
    change AcrisMod.ofWittMod (p := p) ι 1 (WittMod.mk p k 1 w) =
      AcrisMod.ofWittMod (p := p) ιbar 1 (eq1bar.symm (algebraMap k kbar (eq1 (WittMod.mk p k 1 w))))
    rw [h2, h1, AcrisMod.ofWittMod_mk, AcrisMod.ofWittMod_mk]
    congr 1
    change Acris.ofAinf (WittVector.map ι (WittVector.teichmuller p (w.coeff 0))) =
      Acris.ofAinf (WittVector.map ιbar (WittVector.teichmuller p (algebraMap k kbar (w.coeff 0))))
    congr 1
    rw [WittVector.map_teichmuller, WittVector.map_teichmuller]
    have hιx : ιbar (algebraMap k kbar (w.coeff 0)) = ι (w.coeff 0) :=
      congrArg (fun f : k →+* OFlat (p := p) => f (w.coeff 0)) hιbar
    rw [hιx]
  -- Step 1: `TcrisHom M P ≃+ TcrisHom Mk Pk`.
  let e1 : TcrisHom M P ≃+ TcrisHom Mk Pk :=
    { toFun := fun t =>
        { toLinearMap :=
            { toFun := fun v => t.toLinearMap v
              map_add' := fun v w => map_add t.toLinearMap v w
              map_smul' := fun c v => by
                let vM : M.Carrier := v
                let y : AcrisMod (p := p) 1 := t.toLinearMap vM
                have h := t.toLinearMap.map_smul' (eq1.symm c) vM
                change t.toLinearMap (eq1.symm c • vM) = AcrisMod.ofWittMod ι 1 (eq1.symm c) * y at h
                change t.toLinearMap (eq1.symm c • vM) = AcrisMod.ofWittMod ιbar 1 (eq1bar.symm (algebraMap k kbar c)) * y
                rw [h, hofWitt_compat, RingEquiv.apply_symm_apply] }
          map_fil := fun i hi => by rintro _ ⟨v, hv, rfl⟩; exact t.map_fil i hi ⟨v, hv, rfl⟩
          comm_divFrob := fun i hi v => t.comm_divFrob i hi ⟨v.1, v.2⟩ }
      invFun := fun t =>
        { toLinearMap :=
            { toFun := fun v => t.toLinearMap v
              map_add' := fun v w => map_add t.toLinearMap v w
              map_smul' := fun r v => by
                let y : AcrisMod (p := p) 1 := t.toLinearMap v
                have h := t.toLinearMap.map_smul' (eq1 r) v
                change t.toLinearMap (eq1.symm (eq1 r) • v) =
                  AcrisMod.ofWittMod ιbar 1 (eq1bar.symm (algebraMap k kbar (eq1 r))) * y at h
                rw [RingEquiv.symm_apply_apply] at h
                change t.toLinearMap (r • v) = AcrisMod.ofWittMod ι 1 r * y
                rw [h, ← hofWitt_compat] }
          map_fil := fun i hi => by rintro _ ⟨v, hv, rfl⟩; exact t.map_fil i hi ⟨v, hv, rfl⟩
          comm_divFrob := fun i hi v => t.comm_divFrob i hi ⟨v.1, v.2⟩ }
      left_inv := fun _ => by ext v; rfl
      right_inv := fun _ => by ext v; rfl
      map_add' := fun _ _ => by ext v; rfl }
  -- Step 2: `TcrisHom Mk Pk ≃+ TcrisHom Mbar Pkbar`.
  let e2 : TcrisHom Mk Pk ≃+ TcrisHom Mbar Pkbar := (TcrisHom.baseChangeEquiv hσ_k Mk Pkbar).symm
  -- Step 3: `TcrisHom Mbar Pkbar ≃+ TcrisHom MbarW Pbar`.
  let e3 : TcrisHom Mbar Pkbar ≃+ TcrisHom MbarW Pbar :=
    { toFun := fun t =>
        { toLinearMap :=
            { toFun := fun v => t.toLinearMap v
              map_add' := fun v w => map_add t.toLinearMap v w
              map_smul' := fun r v => by
                let vM : Mbar.Carrier := v
                let y : AcrisMod (p := p) 1 := t.toLinearMap vM
                have h := t.toLinearMap.map_smul' (eq1bar r) vM
                change t.toLinearMap (eq1bar r • vM) = AcrisMod.ofWittMod ιbar 1 (eq1bar.symm (eq1bar r)) * y at h
                rw [RingEquiv.symm_apply_apply] at h
                exact h }
          map_fil := fun i hi => by rintro _ ⟨v, hv, rfl⟩; exact t.map_fil i hi ⟨v, hv, rfl⟩
          comm_divFrob := fun i hi v => t.comm_divFrob i hi ⟨v.1, v.2⟩ }
      invFun := fun t =>
        { toLinearMap :=
            { toFun := fun v => t.toLinearMap v
              map_add' := fun v w => map_add t.toLinearMap v w
              map_smul' := fun c v => by
                letI : Module kbar Mbar.Carrier := Mbar.module
                let y : AcrisMod (p := p) 1 := t.toLinearMap v
                have h := t.toLinearMap.map_smul' (eq1bar.symm c) v
                change t.toLinearMap (eq1bar (eq1bar.symm c) • (v : Mbar.Carrier)) = AcrisMod.ofWittMod ιbar 1 (eq1bar.symm c) * y at h
                rw [RingEquiv.apply_symm_apply] at h
                exact h }
          map_fil := fun i hi => by rintro _ ⟨v, hv, rfl⟩; exact t.map_fil i hi ⟨v, hv, rfl⟩
          comm_divFrob := fun i hi v => t.comm_divFrob i hi ⟨v.1, v.2⟩ }
      left_inv := fun _ => by ext v; rfl
      right_inv := fun _ => by ext v; rfl
      map_add' := fun _ _ => by ext v; rfl }
  exact (e1.trans e2).trans e3

/-- Base change of a `FLModule.StrictShortExact` along any field extension `k ↪ k'`. -/
def FLModule.StrictShortExact.baseChangeField.{u, v}
    {k : Type u} [Field k] {σ : k →+* k} {q : ℕ}
    (k' : Type u) [Field k'] [Algebra k k']
    (σ' : k' →+* k') (hσ : ∀ c : k, algebraMap k k' (σ c) = σ' (algebraMap k k' c))
    {A E B : FLModule.{u, v} k σ q} (S : FLModule.StrictShortExact A E B) :
    FLModule.StrictShortExact (A.baseChange k' σ' hσ) (E.baseChange k' σ' hσ) (B.baseChange k' σ' hσ) := by
  -- Construct `k`-linear retraction `ret : E →ₗ[k] A` and section `sec : B →ₗ[k] E` with
  -- `ret ∘ S.ι = id`, `S.π ∘ sec = id`, and `S.ι ∘ ret + sec ∘ S.π = id`.
  have hsec_ex := LinearMap.exists_rightInverse_of_surjective S.π.toLinearMap
    (LinearMap.range_eq_top.mpr S.surj)
  let sec := hsec_ex.choose
  have hsec := hsec_ex.choose_spec
  have hsec_apply : ∀ b : B.Carrier, S.π.toLinearMap (sec b) = b := fun b =>
    congrArg (fun f : B.Carrier →ₗ[k] B.Carrier => f b) hsec
  have hret_ex : ∀ e : E.Carrier, ∃ a : A.Carrier, S.ι.toLinearMap a = e - sec (S.π.toLinearMap e) := fun e => by
    change e - sec (S.π.toLinearMap e) ∈ LinearMap.range S.ι.toLinearMap
    rw [S.exact, LinearMap.mem_ker, map_sub, hsec_apply, sub_self]
  let ret : E.Carrier →ₗ[k] A.Carrier :=
    { toFun := fun e => (hret_ex e).choose
      map_add' := fun e₁ e₂ => S.inj (by
        have h12 := (hret_ex (e₁ + e₂)).choose_spec
        have h1 := (hret_ex e₁).choose_spec
        have h2 := (hret_ex e₂).choose_spec
        calc S.ι.toLinearMap (hret_ex (e₁ + e₂)).choose
            = (e₁ + e₂) - sec (S.π.toLinearMap (e₁ + e₂)) := h12
          _ = (e₁ - sec (S.π.toLinearMap e₁)) + (e₂ - sec (S.π.toLinearMap e₂)) := by
                rw [map_add, map_add]; abel
          _ = S.ι.toLinearMap (hret_ex e₁).choose + S.ι.toLinearMap (hret_ex e₂).choose := by
                rw [h1, h2]
          _ = S.ι.toLinearMap ((hret_ex e₁).choose + (hret_ex e₂).choose) := (map_add _ _ _).symm)
      map_smul' := fun c e => S.inj (by
        have hce := (hret_ex (c • e)).choose_spec
        have he := (hret_ex e).choose_spec
        calc S.ι.toLinearMap (hret_ex (c • e)).choose
            = c • e - sec (S.π.toLinearMap (c • e)) := hce
          _ = c • (e - sec (S.π.toLinearMap e)) := by rw [map_smul, map_smul, smul_sub]
          _ = c • S.ι.toLinearMap (hret_ex e).choose := by rw [he]
          _ = S.ι.toLinearMap (c • (hret_ex e).choose) := (map_smul _ _ _).symm) }
  have hret_ι : ∀ a : A.Carrier, ret (S.ι.toLinearMap a) = a := fun a => S.inj (by
    have ha := (hret_ex (S.ι.toLinearMap a)).choose_spec
    have h0 : S.π.toLinearMap (S.ι.toLinearMap a) = 0 := LinearMap.mem_ker.mp (S.exact ▸ ⟨a, rfl⟩)
    change S.ι.toLinearMap (hret_ex (S.ι.toLinearMap a)).choose = S.ι.toLinearMap a
    rw [ha, h0, map_zero, sub_zero])
  have hret_decomp : ∀ e : E.Carrier, S.ι.toLinearMap (ret e) + sec (S.π.toLinearMap e) = e := fun e => by
    change S.ι.toLinearMap (hret_ex e).choose + sec (S.π.toLinearMap e) = e
    rw [(hret_ex e).choose_spec]; abel
  let ι' := S.ι.baseChange k' σ' hσ
  let π' := S.π.baseChange k' σ' hσ
  let ret' : (k' ⊗[k] E.Carrier) →ₗ[k'] (k' ⊗[k] A.Carrier) := LinearMap.baseChange k' ret
  let sec' : (k' ⊗[k] B.Carrier) →ₗ[k'] (k' ⊗[k] E.Carrier) := LinearMap.baseChange k' sec
  have hret'_ι' : ∀ z : k' ⊗[k] A.Carrier, ret' (ι'.toLinearMap z) = z := fun z => by
    induction z using TensorProduct.inductionOn with
    | tmul r' a =>
      change r' ⊗ₜ[k] ret (S.ι.toLinearMap a) = r' ⊗ₜ[k] a
      rw [hret_ι]
    | add z₁ z₂ hz₁ hz₂ => rw [map_add, map_add, hz₁, hz₂]
  have hπ'_sec' : ∀ z : k' ⊗[k] B.Carrier, π'.toLinearMap (sec' z) = z := fun z => by
    induction z using TensorProduct.inductionOn with
    | tmul r' b =>
      change r' ⊗ₜ[k] S.π.toLinearMap (sec b) = r' ⊗ₜ[k] b
      rw [hsec_apply]
    | add z₁ z₂ hz₁ hz₂ => rw [map_add, map_add, hz₁, hz₂]
  have hdecomp' : ∀ z : k' ⊗[k] E.Carrier, ι'.toLinearMap (ret' z) + sec' (π'.toLinearMap z) = z := fun z => by
    induction z using TensorProduct.inductionOn with
    | tmul r' e =>
      change r' ⊗ₜ[k] S.ι.toLinearMap (ret e) + r' ⊗ₜ[k] sec (S.π.toLinearMap e) = r' ⊗ₜ[k] e
      rw [← TensorProduct.tmul_add, hret_decomp]
    | add z₁ z₂ hz₁ hz₂ =>
      rw [map_add, map_add, map_add, map_add]
      calc (ι'.toLinearMap (ret' z₁) + ι'.toLinearMap (ret' z₂)) +
            (sec' (π'.toLinearMap z₁) + sec' (π'.toLinearMap z₂))
          = (ι'.toLinearMap (ret' z₁) + sec' (π'.toLinearMap z₁)) +
            (ι'.toLinearMap (ret' z₂) + sec' (π'.toLinearMap z₂)) := by abel
        _ = z₁ + z₂ := by rw [hz₁, hz₂]
  have hπ'_ι' : ∀ z : k' ⊗[k] A.Carrier, π'.toLinearMap (ι'.toLinearMap z) = 0 := fun z => by
    induction z using TensorProduct.inductionOn with
    | tmul r' a =>
      change r' ⊗ₜ[k] S.π.toLinearMap (S.ι.toLinearMap a) = 0
      rw [LinearMap.mem_ker.mp (S.exact ▸ ⟨a, rfl⟩), TensorProduct.tmul_zero]
    | add z₁ z₂ hz₁ hz₂ => rw [map_add, map_add, hz₁, hz₂, add_zero]
  refine
    { ι := ι'
      π := π'
      inj := fun z₁ z₂ h => by rw [← hret'_ι' z₁, ← hret'_ι' z₂, h]
      surj := fun z => ⟨sec' z, hπ'_sec' z⟩
      exact := by
        ext z
        constructor
        · rintro ⟨a, rfl⟩; exact LinearMap.mem_ker.mpr (hπ'_ι' a)
        · intro hz
          have h0 : π'.toLinearMap z = 0 := LinearMap.mem_ker.mp hz
          refine ⟨ret' z, ?_⟩
          have hd := hdecomp' z
          rw [h0, map_zero, add_zero] at hd
          exact hd
      strict_ι := fun i => by
        classical
        apply le_antisymm
        · exact le_inf (ι'.map_fil i) (fun _ ⟨a, _, h⟩ => ⟨a, h⟩)
        · rintro z ⟨hzF, ⟨a, rfl⟩⟩
          let b := Module.Basis.ofVectorSpace k k'
          let prA (idx : Module.Basis.ofVectorSpaceIndex k k') : (k' ⊗[k] A.Carrier) →ₗ[k] A.Carrier :=
            TensorProduct.lift
              { toFun := fun r' => b.coord idx r' • LinearMap.id
                map_add' := fun r₁ r₂ => by ext x; simp [map_add, add_smul]
                map_smul' := fun c r' => by ext x; simp [map_smul, mul_smul] }
          let prE (idx : Module.Basis.ofVectorSpaceIndex k k') : (k' ⊗[k] E.Carrier) →ₗ[k] E.Carrier :=
            TensorProduct.lift
              { toFun := fun r' => b.coord idx r' • LinearMap.id
                map_add' := fun r₁ r₂ => by ext e; simp [map_add, add_smul]
                map_smul' := fun c r' => by ext e; simp [map_smul, mul_smul] }
          obtain ⟨w, hw⟩ := hzF
          have hcoord : ∀ idx, prA idx a ∈ A.fil i := by
            intro idx
            have hcomm : ∀ u : k' ⊗[k] A.Carrier, prE idx (ι'.toLinearMap u) = S.ι.toLinearMap (prA idx u) := by
              intro u
              induction u using TensorProduct.inductionOn with
              | tmul r' x =>
                change b.coord idx r' • S.ι.toLinearMap x = S.ι.toLinearMap (b.coord idx r' • x)
                rw [map_smul]
              | add a₁ a₂ ha₁ ha₂ =>
                rw [map_add, map_add, map_add, map_add, ha₁, ha₂]
            have hmemE_all : ∀ u : k' ⊗[k] E.fil i, prE idx (LinearMap.baseChange k' (E.fil i).subtype u) ∈ E.fil i := by
              intro u
              induction u using TensorProduct.inductionOn with
              | tmul r' y =>
                change b.coord idx r' • y.1 ∈ E.fil i
                exact Submodule.smul_mem _ _ y.2
              | add w₁ w₂ hw₁ hw₂ =>
                rw [map_add, map_add]
                exact Submodule.add_mem (E.fil i) hw₁ hw₂
            have hmemE : prE idx (ι'.toLinearMap a) ∈ E.fil i := hw ▸ hmemE_all w
            have hmem_inf : S.ι.toLinearMap (prA idx a) ∈ E.fil i ⊓ LinearMap.range S.ι.toLinearMap :=
              ⟨hcomm a ▸ hmemE, ⟨prA idx a, rfl⟩⟩
            rw [← S.strict_ι i] at hmem_inf
            rcases hmem_inf with ⟨x, hxF, hxeq⟩
            exact S.inj hxeq ▸ hxF
          have hdecomp_fin : ∀ u : k' ⊗[k] A.Carrier,
              ∃ T : Finset (Module.Basis.ofVectorSpaceIndex k k'),
                (∀ idx ∉ T, prA idx u = 0) ∧ u = ∑ idx ∈ T, b idx ⊗ₜ[k] prA idx u := by
            intro u
            induction u using TensorProduct.inductionOn with
            | tmul r' x =>
              refine ⟨(b.repr r').support, fun idx hidx => ?_, ?_⟩
              · have h0 : b.coord idx r' = 0 := by
                  simpa [Finsupp.mem_support_iff] using hidx
                change b.coord idx r' • x = 0
                rw [h0, zero_smul]
              · have hr' : r' = ∑ idx ∈ (b.repr r').support, (b.repr r' idx) • b idx :=
                  (b.linearCombination_repr r').symm
                conv_lhs => rw [hr', TensorProduct.sum_tmul]
                refine Finset.sum_congr rfl fun idx _ => ?_
                rw [TensorProduct.smul_tmul]
                rfl
            | add u₁ u₂ hu₁ hu₂ =>
              obtain ⟨T₁, hT₁0, hT₁⟩ := hu₁
              obtain ⟨T₂, hT₂0, hT₂⟩ := hu₂
              refine ⟨T₁ ∪ T₂, fun idx hidx => ?_, ?_⟩
              · rw [Finset.mem_union, not_or] at hidx
                rw [map_add, hT₁0 idx hidx.1, hT₂0 idx hidx.2, add_zero]
              · have h1 : ∑ idx ∈ T₁ ∪ T₂, b idx ⊗ₜ[k] prA idx u₁ = ∑ idx ∈ T₁, b idx ⊗ₜ[k] prA idx u₁ := by
                  symm
                  refine Finset.sum_subset Finset.subset_union_left fun idx _ hnot => ?_
                  rw [hT₁0 idx hnot, TensorProduct.tmul_zero]
                have h2 : ∑ idx ∈ T₁ ∪ T₂, b idx ⊗ₜ[k] prA idx u₂ = ∑ idx ∈ T₂, b idx ⊗ₜ[k] prA idx u₂ := by
                  symm
                  refine Finset.sum_subset Finset.subset_union_right fun idx _ hnot => ?_
                  rw [hT₂0 idx hnot, TensorProduct.tmul_zero]
                calc u₁ + u₂ = (∑ idx ∈ T₁, b idx ⊗ₜ[k] prA idx u₁) + (∑ idx ∈ T₂, b idx ⊗ₜ[k] prA idx u₂) := by
                      rw [← hT₁, ← hT₂]
                  _ = (∑ idx ∈ T₁ ∪ T₂, b idx ⊗ₜ[k] prA idx u₁) + (∑ idx ∈ T₁ ∪ T₂, b idx ⊗ₜ[k] prA idx u₂) := by
                      rw [h1, h2]
                  _ = ∑ idx ∈ T₁ ∪ T₂, (b idx ⊗ₜ[k] prA idx u₁ + b idx ⊗ₜ[k] prA idx u₂) := by
                      rw [Finset.sum_add_distrib]
                  _ = ∑ idx ∈ T₁ ∪ T₂, b idx ⊗ₜ[k] prA idx (u₁ + u₂) := by
                      refine Finset.sum_congr rfl fun idx _ => ?_
                      rw [map_add, TensorProduct.tmul_add]
          obtain ⟨T, _, hTa⟩ := hdecomp_fin a
          have hmemA : a ∈ (A.baseChange k' σ' hσ).fil i := by
            rw [hTa]
            refine Submodule.sum_mem _ fun idx _ => ?_
            exact ⟨b idx ⊗ₜ[k] ⟨prA idx a, hcoord idx⟩, rfl⟩
          exact ⟨a, hmemA, rfl⟩
      strict_π := fun i => by
        apply le_antisymm
        · exact π'.map_fil i
        · rintro z ⟨w, rfl⟩
          induction w using TensorProduct.inductionOn with
          | tmul r' y =>
            have hy : y.1 ∈ Submodule.map S.π.toLinearMap (E.fil i) := by rw [S.strict_π i]; exact y.2
            rcases hy with ⟨e, heF, hey⟩
            refine ⟨r' ⊗ₜ[k] e, ⟨r' ⊗ₜ[k] ⟨e, heF⟩, rfl⟩, ?_⟩
            change r' ⊗ₜ[k] S.π.toLinearMap e = r' ⊗ₜ[k] y.1
            rw [hey]
          | add w₁ w₂ hw₁ hw₂ =>
            rw [map_add]
            exact Submodule.add_mem _ hw₁ hw₂ }

/-- **Exactness of `TcrisHom` over any Perfect Field `k` of Char `p` (no Dévissage):**
For any perfect field `k` of char `p`, any `ι : k →+* OFlat`, any `ψ : Γ →* Gp p` fixing `ι`,
and any strict short exact sequence `0 → A → E → B → 0` over `WittMod p k 1` with `B` of finite
length, `TcrisHom.map (AcrisModUnramTarget ι 1 ψ hfix) S.ι` is surjective. -/
theorem TcrisHom.map_surjective_unram_unconditional.{u, v, w}
    {k : Type u} [Field k] [CharP k p] (hperf : Function.Surjective (frobenius k p))
    (ι : k →+* OFlat (p := p))
    {Γ : Type w} [Group Γ] (ψ : Γ →* Gp p) (hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x)
    {A E B : FLModule.{u, v} (@WittMod p ⟨hp.out⟩ k _ 1) (@WittMod.frob p ⟨hp.out⟩ k _ _ 1) p}
    (hB_fl : IsFiniteLength (@WittMod p ⟨hp.out⟩ k _ 1) B.Carrier)
    (S : FLModule.StrictShortExact A E B) :
    Function.Surjective (TcrisHom.map (AcrisModUnramTarget (p := p) ι 1 ψ hfix) S.ι) := by
  have : Fact p.Prime := ⟨hp.out⟩
  obtain ⟨ιbar, hιbar⟩ := exists_ringHom_algClosure_oflat (p := p) ι
  let kbar := AlgebraicClosure k
  haveI : CharP kbar p := charP_of_injective_algebraMap (algebraMap k kbar).injective p
  let hperfbar := frobenius_surjective_of_isAlgClosed (p := p) kbar
  let eq1 : WittMod p k 1 ≃+* k := WittMod.equivModOne p hperf
  let eq1bar : WittMod p kbar 1 ≃+* kbar := WittMod.equivModOne p hperfbar
  have hσ_eq1 : ∀ c : k, eq1.symm (frobenius k p c) = WittMod.frob p k 1 (eq1.symm c) := fun c => by
    apply eq1.injective
    rw [RingEquiv.apply_symm_apply, WittMod.equivModOne_frob, RingEquiv.apply_symm_apply]
  have hσ_k : ∀ c : k, algebraMap k kbar (frobenius k p c) = frobenius kbar p (algebraMap k kbar c) :=
    fun c => by simp [frobenius_def, map_pow]
  let hW := wittMod_frob_one_surjective (p := p) hperf
  -- Base-change `S` to `k`, then to `kbar`, then to `WittMod p kbar 1`.
  let Sk : FLModule.StrictShortExact
      (A.restrictScalars eq1.symm.toRingHom hσ_eq1 hW)
      (E.restrictScalars eq1.symm.toRingHom hσ_eq1 hW)
      (B.restrictScalars eq1.symm.toRingHom hσ_eq1 hW) :=
    { ι := S.ι.restrictScalars eq1.symm.toRingHom hσ_eq1 hW
      π := S.π.restrictScalars eq1.symm.toRingHom hσ_eq1 hW
      inj := S.inj
      surj := S.surj
      exact := by ext x; exact SetLike.ext_iff.mp S.exact x
      strict_ι := fun i => by ext x; exact SetLike.ext_iff.mp (S.strict_ι i) x
      strict_π := fun i => by ext x; exact SetLike.ext_iff.mp (S.strict_π i) x }
  let Sbar := Sk.baseChangeField kbar (frobenius kbar p) hσ_k
  let SbarW : FLModule.StrictShortExact
      ((A.restrictScalars eq1.symm.toRingHom hσ_eq1 hW).baseChange kbar (frobenius kbar p) hσ_k |>.restrictScalars eq1bar.toRingHom (WittMod.equivModOne_frob p hperfbar) hperfbar)
      ((E.restrictScalars eq1.symm.toRingHom hσ_eq1 hW).baseChange kbar (frobenius kbar p) hσ_k |>.restrictScalars eq1bar.toRingHom (WittMod.equivModOne_frob p hperfbar) hperfbar)
      ((B.restrictScalars eq1.symm.toRingHom hσ_eq1 hW).baseChange kbar (frobenius kbar p) hσ_k |>.restrictScalars eq1bar.toRingHom (WittMod.equivModOne_frob p hperfbar) hperfbar) :=
    { ι := Sbar.ι.restrictScalars eq1bar.toRingHom (WittMod.equivModOne_frob p hperfbar) hperfbar
      π := Sbar.π.restrictScalars eq1bar.toRingHom (WittMod.equivModOne_frob p hperfbar) hperfbar
      inj := Sbar.inj
      surj := Sbar.surj
      exact := by ext x; exact SetLike.ext_iff.mp Sbar.exact x
      strict_ι := fun i => by ext x; exact SetLike.ext_iff.mp (Sbar.strict_ι i) x
      strict_π := fun i => by ext x; exact SetLike.ext_iff.mp (Sbar.strict_π i) x }
  haveI : Module.Finite k (B.restrictScalars eq1.symm.toRingHom hσ_eq1 hW).Carrier :=
    module_finite_of_isFiniteLength_wittModOne hperf B hB_fl
  have hBbar_dev := FLModule.baseChange_algClosure_hasCyclicSimpleDevissage (p := p) k
    (B.restrictScalars eq1.symm.toRingHom hσ_eq1 hW)
  have hsurj_bar := TcrisHom.map_surjective_of_cyclicSimpleDevissage (p := p)
    hperfbar ιbar (1 : PUnit.{1} →* Gp p) (fun _ _ => one_smul _ _) hBbar_dev SbarW
  let eA := tcrisHom_algClosure_equiv (p := p) hperf ι ιbar hιbar ψ hfix A
  let eE := tcrisHom_algClosure_equiv (p := p) hperf ι ιbar hιbar ψ hfix E
  intro f
  obtain ⟨g', hg'⟩ := hsurj_bar (eA f)
  refine ⟨eE.symm g', ?_⟩
  have hnat_symm : TcrisHom.map (AcrisModUnramTarget (p := p) ι 1 ψ hfix) S.ι (eE.symm g') =
      eA.symm (TcrisHom.map (AcrisModUnramTarget (p := p) ιbar 1 (1 : PUnit.{1} →* Gp p) (fun _ _ => one_smul _ _))
        SbarW.ι g') := by
    ext a
    change g'.toLinearMap ((1 : kbar) ⊗ₜ[k] S.ι.toLinearMap a) =
      g'.toLinearMap ((1 : kbar) ⊗ₜ[k] S.ι.toLinearMap a)
    rfl
  rw [hnat_symm, hg', AddEquiv.symm_apply_apply]

/-- **Nonvanishing of `TcrisHom` over any Perfect Field `k` of Char `p`:**
For any perfect field `k` of char `p`, any `ι : k →+* OFlat`, any `ψ, hfix`, and any nontrivial
finite-length `M` over `WittMod p k 1`, `TcrisHom M (AcrisModUnramTarget ι 1 ψ hfix)` is nontrivial. -/
theorem TcrisHom.nontrivial_unram_unconditional.{u, v, w}
    {k : Type u} [Field k] [CharP k p] (hperf : Function.Surjective (frobenius k p))
    (ι : k →+* OFlat (p := p))
    {Γ : Type w} [Group Γ] (ψ : Γ →* Gp p) (hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x)
    {M : FLModule.{u, v} (@WittMod p ⟨hp.out⟩ k _ 1) (@WittMod.frob p ⟨hp.out⟩ k _ _ 1) p}
    (hM_fl : IsFiniteLength (@WittMod p ⟨hp.out⟩ k _ 1) M.Carrier)
    (hnt : Nontrivial M.Carrier) :
    Nontrivial (TcrisHom M (AcrisModUnramTarget (p := p) ι 1 ψ hfix)) := by
  have : Fact p.Prime := ⟨hp.out⟩
  obtain ⟨ιbar, hιbar⟩ := exists_ringHom_algClosure_oflat (p := p) ι
  let kbar := AlgebraicClosure k
  haveI : CharP kbar p := charP_of_injective_algebraMap (algebraMap k kbar).injective p
  let hperfbar := frobenius_surjective_of_isAlgClosed (p := p) kbar
  let eq1 : WittMod p k 1 ≃+* k := WittMod.equivModOne p hperf
  let eq1bar : WittMod p kbar 1 ≃+* kbar := WittMod.equivModOne p hperfbar
  have hσ_eq1 : ∀ c : k, eq1.symm (frobenius k p c) = WittMod.frob p k 1 (eq1.symm c) := fun c => by
    apply eq1.injective
    rw [RingEquiv.apply_symm_apply, WittMod.equivModOne_frob, RingEquiv.apply_symm_apply]
  have hσ_k : ∀ c : k, algebraMap k kbar (frobenius k p c) = frobenius kbar p (algebraMap k kbar c) :=
    fun c => by simp [frobenius_def, map_pow]
  let hW := wittMod_frob_one_surjective (p := p) hperf
  let Mk := M.restrictScalars eq1.symm.toRingHom hσ_eq1 hW
  haveI : Module.Finite k Mk.Carrier := module_finite_of_isFiniteLength_wittModOne hperf M hM_fl
  have hMbar_dev := FLModule.baseChange_algClosure_hasCyclicSimpleDevissage (p := p) k Mk
  -- `kbar ⊗[k] M.Carrier` is nontrivial because `k ↪ kbar` has a `k`-linear retraction `ρ : kbar →ₗ[k] k` with `ρ 1 = 1`.
  have hnt_bar : Nontrivial (kbar ⊗[k] Mk.Carrier) := by
    obtain ⟨m₁, m₂, hne⟩ := hnt
    obtain ⟨ρ, hρ⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap k kbar)
      (LinearMap.ker_eq_bot.mpr (algebraMap k kbar).injective)
    have hρ1' : ρ 1 = 1 := by
      have := congrArg (fun f : k →ₗ[k] k => f 1) hρ
      simpa using this
    refine ⟨⟨(1 : kbar) ⊗ₜ[k] m₁, (1 : kbar) ⊗ₜ[k] m₂, fun heq => hne ?_⟩⟩
    let eval : (kbar ⊗[k] Mk.Carrier) →ₗ[k] Mk.Carrier :=
      TensorProduct.lift
        { toFun := fun r' => ρ r' • LinearMap.id
          map_add' := fun a b => by ext x; simp [map_add, add_smul]
          map_smul' := fun c a => by ext x; simp [map_smul, mul_smul] }
    have h1 : eval ((1 : kbar) ⊗ₜ[k] m₁) = m₁ := by
      have ht : eval ((1 : kbar) ⊗ₜ[k] m₁) = (ρ 1 • (LinearMap.id : Mk.Carrier →ₗ[k] Mk.Carrier)) m₁ := rfl
      rw [ht, hρ1', one_smul]; rfl
    have h2 : eval ((1 : kbar) ⊗ₜ[k] m₂) = m₂ := by
      have ht : eval ((1 : kbar) ⊗ₜ[k] m₂) = (ρ 1 • (LinearMap.id : Mk.Carrier →ₗ[k] Mk.Carrier)) m₂ := rfl
      rw [ht, hρ1', one_smul]; rfl
    rw [← h1, ← h2, heq]
  have hnt_Tbar := TcrisHom.nontrivial_of_cyclicSimpleDevissage (p := p) hperfbar ιbar
    (1 : PUnit.{1} →* Gp p) (fun _ _ => one_smul _ _) hMbar_dev hnt_bar
  let eM := tcrisHom_algClosure_equiv (p := p) hperf ι ιbar hιbar ψ hfix M
  obtain ⟨t₁, t₂, hne⟩ := hnt_Tbar
  exact ⟨⟨eM.symm t₁, eM.symm t₂, fun h => hne (eM.symm.injective h)⟩⟩

/-- **Faithfulness of `TcrisHom.map` over `WittMod p k 1` (no `hFaith_sub`, no Dévissage):**
For any perfect field `k` of char `p`, any `ι : k →+* OFlat`, any `ψ : Γ →* Gp p` fixing `ι`,
and any finite-length `M, N : FLModule (WittMod p k 1) (WittMod.frob p k 1) p`,
`TcrisHom.map (AcrisModUnramTarget ι 1 ψ hfix)` is injective. -/
theorem TcrisHom.map_injective_unram_unconditional.{u, v, w}
    {k : Type u} [Field k] [CharP k p] (hperf : Function.Surjective (frobenius k p))
    (ι : k →+* OFlat (p := p))
    {Γ : Type w} [Group Γ] (ψ : Γ →* Gp p) (hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x)
    {M N : FLModule.{u, v} (@WittMod p ⟨hp.out⟩ k _ 1) (@WittMod.frob p ⟨hp.out⟩ k _ _ 1) p}
    (hM_fl : IsFiniteLength (@WittMod p ⟨hp.out⟩ k _ 1) M.Carrier)
    (hN_fl : IsFiniteLength (@WittMod p ⟨hp.out⟩ k _ 1) N.Carrier) :
    Function.Injective (TcrisHom.map (AcrisModUnramTarget (p := p) ι 1 ψ hfix) (M := M) (N := N)) := by
  have : Fact p.Prime := ⟨hp.out⟩
  intro u₁ u₂ heq
  let u := FLModule.Hom.sub u₁ u₂
  let hStrict := FLModule.Hom.isStrict_wittMod (p := p) hperf le_rfl hM_fl hN_fl u
  let S := FLModule.range_coker_strictShortExactGeneral (σ := WittMod.frobEquiv p hperf 1) u hStrict
  let I := FLModule.rangeOfStrict (σ := WittMod.frobEquiv p hperf 1) u hStrict
  let C := FLModule.cokerOfStrictGeneral (σ := WittMod.frobEquiv p hperf 1) u hStrict
  have hlen := S.length_eq
  have hN_top : Module.length (WittMod p k 1) N.Carrier ≠ ⊤ :=
    Module.length_ne_top_iff.mpr hN_fl
  have hI_fl : IsFiniteLength (WittMod p k 1) I.Carrier :=
    Module.length_ne_top_iff.mp fun h => hN_top (by rw [hlen, h, top_add])
  have hC_fl : IsFiniteLength (WittMod p k 1) C.Carrier :=
    Module.length_ne_top_iff.mp fun h => hN_top (by rw [hlen, h, add_top])
  exact TcrisHom.map_injective_unram hperf ι le_rfl ψ hfix hM_fl hN_fl u₁ u₂
    (TcrisHom.map_surjective_unram_unconditional hperf ι ψ hfix hC_fl S)
    (TcrisHom.nontrivial_unram_unconditional hperf ι ψ hfix hI_fl)
    heq

end UnconditionalFaithfulness

/-! ============================================================================================
## Section 2: The base case `hBase_RR` (all `r₁, r₂ < p - 1`, all units `u₁, u₂`)
============================================================================================ -/

section BaseRR

variable {p : ℕ} [hp : ThePrime p]

/-- Action of an inertia element `g ∈ inertiaGroup (Gp p) (intQpBar p)` on `ResidueField OFlat`:
`residue (g • d) = residue d` for all `d : OFlat`. -/
lemma residue_smul_of_inertia {g : Gp p} (hg : g ∈ inertiaGroup (Gp p) (intQpBar p)) (d : OFlat (p := p)) :
    IsLocalRing.residue (OFlat (p := p)) (g • d) = IsLocalRing.residue (OFlat (p := p)) d := by
  have : Fact p.Prime := ⟨hp.out⟩
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  intro hunit
  have hnorm1 : ‖(((g • d - d).untilt : OC (p := p)) : ℂ_[p])‖ = 1 := norm_untilt_eq_one_of_isUnit hunit
  obtain ⟨x, hx_dist⟩ : ∃ x : PadicAlgCl p, ‖((d.untilt : OC (p := p)) : ℂ_[p]) - (x : ℂ_[p])‖ < 1 := by
    simpa [dist_eq_norm] using UniformSpace.Completion.denseRange_coe.exists_dist_lt
      ((d.untilt : OC (p := p)) : ℂ_[p]) zero_lt_one
  have hd_le : ‖((d.untilt : OC (p := p)) : ℂ_[p])‖ ≤ 1 := mem_valRingCp.mp d.untilt.2
  have hx_le : ‖(x : ℂ_[p])‖ ≤ 1 := by
    have h1 : (x : ℂ_[p]) = ((d.untilt : OC (p := p)) : ℂ_[p]) - (((d.untilt : OC (p := p)) : ℂ_[p]) - (x : ℂ_[p])) := by abel
    rw [h1, sub_eq_add_neg]
    exact le_trans (IsUltrametricDist.norm_add_le_max _ _) (by rw [norm_neg]; exact max_le hd_le hx_dist.le)
  have hx_mem : intQpBar p x ≤ 1 := by
    have h1 : intQpBar p x ≤ intQpBar p 1 :=
      (Selmer.valuation_intQpBar_le_iff x 1).mpr (by simpa using hx_le)
    simpa using h1
  have hgx_lt : ‖(g x : ℂ_[p]) - (x : ℂ_[p])‖ < 1 := by
    have hval : intQpBar p (g • x - x) < 1 := by simpa [pow_one] using hg.2 x hx_mem
    have hlt : ‖(g x - x : PadicAlgCl p)‖ < 1 :=
      Selmer.valuation_intQpBar_lt_one_iff.mp hval
    have hcast : (g x : ℂ_[p]) - (x : ℂ_[p]) = ((g x - x : PadicAlgCl p) : ℂ_[p]) := by
      change algebraMap (PadicAlgCl p) ℂ_[p] (g x) - algebraMap (PadicAlgCl p) ℂ_[p] x =
        algebraMap (PadicAlgCl p) ℂ_[p] (g x - x)
      rw [map_sub]
    rw [hcast, UniformSpace.Completion.norm_coe]
    exact hlt
  have hgd_dist : ‖(((g • d).untilt : OC (p := p)) : ℂ_[p]) - (g x : ℂ_[p])‖ < 1 := by
    have h1 : (((g • d).untilt : OC (p := p)) : ℂ_[p]) = g • ((d.untilt : OC (p := p)) : ℂ_[p]) := by
      have hfg : ((1, g) : FrobGal (p := p)) • d = g • d := rfl
      have hval := untilt_frobGal_smul ((1, g) : FrobGal (p := p)) d
      rw [hfg] at hval
      simpa using congrArg Subtype.val hval
    rw [h1, ← smul_coe_Cp g x, ← smul_sub, norm_smul_Cp]
    exact hx_dist
  have hdiff_lt : ‖(((g • d).untilt : OC (p := p)) : ℂ_[p]) - ((d.untilt : OC (p := p)) : ℂ_[p])‖ < 1 := by
    have hsplit : (((g • d).untilt : OC (p := p)) : ℂ_[p]) - ((d.untilt : OC (p := p)) : ℂ_[p]) =
        ((((g • d).untilt : OC (p := p)) : ℂ_[p]) - (g x : ℂ_[p])) +
          (((g x : ℂ_[p]) - (x : ℂ_[p])) + ((x : ℂ_[p]) - ((d.untilt : OC (p := p)) : ℂ_[p]))) := by abel
    rw [hsplit]
    refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hgd_dist ?_)
    refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hgx_lt ?_)
    rwa [norm_sub_rev]
  have hsub_lt : ‖(((g • d - d).untilt : OC (p := p)) : ℂ_[p])‖ < 1 := by
    have hmodp : ((g • d - d).untilt : OC (p := p)) - ((g • d).untilt - d.untilt) ∈
        Ideal.span {(p : OC (p := p))} := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      change Ideal.Quotient.mk (Ideal.span {(p : OC (p := p))}) ((g • d - d).untilt - ((g • d).untilt - d.untilt)) = 0
      rw [RingHom.map_sub, RingHom.map_sub]
      have hmk : ∀ y : OFlat (p := p),
          Ideal.Quotient.mk (Ideal.span {(p : OC (p := p))}) y.untilt = y.coeff 0 :=
        fun y => OFlat.mk_untiltRoot 0 y
      rw [hmk, hmk, hmk, map_sub, sub_self]
    rcases Ideal.mem_span_singleton.mp hmodp with ⟨q, hq⟩
    have hcast : (((g • d - d).untilt : OC (p := p)) : ℂ_[p]) =
        ((((g • d).untilt : OC (p := p)) : ℂ_[p]) - ((d.untilt : OC (p := p)) : ℂ_[p])) +
          (p : ℂ_[p]) * ((q : OC (p := p)) : ℂ_[p]) := by
      have h' := congrArg Subtype.val hq
      push_cast at h'
      linear_combination h'
    rw [hcast]
    refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hdiff_lt ?_)
    rw [norm_mul]
    have hp_norm : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by
      have h' : ‖(p : ℚ_[p])‖ = ‖(p : ℂ_[p])‖ := by simpa using (norm_algebraMap' ℂ_[p] (p : ℚ_[p])).symm
      rw [← h', Padic.norm_p]
    have hlt1 : ‖(p : ℂ_[p])‖ < 1 := by
      rw [hp_norm]; exact inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.mpr hp.out.one_lt)
    calc ‖(p : ℂ_[p])‖ * ‖((q : OC (p := p)) : ℂ_[p])‖
        ≤ ‖(p : ℂ_[p])‖ * 1 := mul_le_mul_of_nonneg_left (mem_valRingCp.mp q.2) (norm_nonneg _)
      _ = ‖(p : ℂ_[p])‖ := mul_one _
      _ < 1 := hlt1
  linarith

/-- Action of a Frobenius element `frobG ∈ Gp p` (`IsFrob (intQpBar p) p frobG`) on `ResidueField OFlat`. -/
lemma residue_smul_of_isFrob_oflat {frobG : Gp p} (hfrobG : IsFrob (intQpBar p) p frobG) (d : OFlat (p := p)) :
    IsLocalRing.residue (OFlat (p := p)) (frobG • d) =
      (IsLocalRing.residue (OFlat (p := p)) d) ^ p := by
  have : Fact p.Prime := ⟨hp.out⟩
  rw [← map_pow, ← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  intro hunit
  have hnorm1 : ‖(((frobG • d - d ^ p).untilt : OC (p := p)) : ℂ_[p])‖ = 1 := norm_untilt_eq_one_of_isUnit hunit
  obtain ⟨x, hx_dist⟩ : ∃ x : PadicAlgCl p, ‖((d.untilt : OC (p := p)) : ℂ_[p]) - (x : ℂ_[p])‖ < 1 := by
    simpa [dist_eq_norm] using UniformSpace.Completion.denseRange_coe.exists_dist_lt
      ((d.untilt : OC (p := p)) : ℂ_[p]) zero_lt_one
  have hd_le : ‖((d.untilt : OC (p := p)) : ℂ_[p])‖ ≤ 1 := mem_valRingCp.mp d.untilt.2
  have hx_le : ‖(x : ℂ_[p])‖ ≤ 1 := by
    have h1 : (x : ℂ_[p]) = ((d.untilt : OC (p := p)) : ℂ_[p]) - (((d.untilt : OC (p := p)) : ℂ_[p]) - (x : ℂ_[p])) := by abel
    rw [h1, sub_eq_add_neg]
    exact le_trans (IsUltrametricDist.norm_add_le_max _ _) (by rw [norm_neg]; exact max_le hd_le hx_dist.le)
  have hx_mem : intQpBar p x ≤ 1 := by
    have h1 : intQpBar p x ≤ intQpBar p 1 :=
      (Selmer.valuation_intQpBar_le_iff x 1).mpr (by simpa using hx_le)
    simpa using h1
  have hφx_lt : ‖(frobG x : ℂ_[p]) - (x : ℂ_[p]) ^ p‖ < 1 := by
    have hval := hfrobG.2 x hx_mem
    have hlt : ‖(frobG x - x ^ p : PadicAlgCl p)‖ < 1 :=
      Selmer.valuation_intQpBar_lt_one_iff.mp hval
    have hcast : (frobG x : ℂ_[p]) - (x : ℂ_[p]) ^ p = ((frobG x - x ^ p : PadicAlgCl p) : ℂ_[p]) := by
      change algebraMap (PadicAlgCl p) ℂ_[p] (frobG x) - (algebraMap (PadicAlgCl p) ℂ_[p] x) ^ p =
        algebraMap (PadicAlgCl p) ℂ_[p] (frobG x - x ^ p)
      rw [map_sub, map_pow]
    rw [hcast, UniformSpace.Completion.norm_coe]
    exact hlt
  have hpow_lt : ‖(x : ℂ_[p]) ^ p - ((d.untilt : OC (p := p)) : ℂ_[p]) ^ p‖ < 1 := by
    have hfac : (x : ℂ_[p]) ^ p - ((d.untilt : OC (p := p)) : ℂ_[p]) ^ p =
        ((x : ℂ_[p]) - ((d.untilt : OC (p := p)) : ℂ_[p])) *
          ∑ i ∈ Finset.range p, (x : ℂ_[p]) ^ i * ((d.untilt : OC (p := p)) : ℂ_[p]) ^ (p - 1 - i) := by
      have := geom_sum₂_mul (x : ℂ_[p]) ((d.untilt : OC (p := p)) : ℂ_[p]) p
      linear_combination -this
    rw [hfac, norm_mul]
    have hsum_le : ‖∑ i ∈ Finset.range p, (x : ℂ_[p]) ^ i * ((d.untilt : OC (p := p)) : ℂ_[p]) ^ (p - 1 - i)‖ ≤ 1 := by
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => ?_
      rw [norm_mul, norm_pow, norm_pow]
      exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) hx_le) (pow_nonneg (norm_nonneg _) _)
        (pow_le_one₀ (norm_nonneg _) hd_le)
    calc ‖(x : ℂ_[p]) - ((d.untilt : OC (p := p)) : ℂ_[p])‖ *
          ‖∑ i ∈ Finset.range p, (x : ℂ_[p]) ^ i * ((d.untilt : OC (p := p)) : ℂ_[p]) ^ (p - 1 - i)‖
        ≤ ‖(x : ℂ_[p]) - ((d.untilt : OC (p := p)) : ℂ_[p])‖ * 1 :=
          mul_le_mul_of_nonneg_left hsum_le (norm_nonneg _)
      _ = ‖((d.untilt : OC (p := p)) : ℂ_[p]) - (x : ℂ_[p])‖ := by rw [mul_one, norm_sub_rev]
      _ < 1 := hx_dist
  have hgd_dist : ‖(((frobG • d).untilt : OC (p := p)) : ℂ_[p]) - (frobG x : ℂ_[p])‖ < 1 := by
    have h1 : (((frobG • d).untilt : OC (p := p)) : ℂ_[p]) = frobG • ((d.untilt : OC (p := p)) : ℂ_[p]) := by
      have hfg : ((1, frobG) : FrobGal (p := p)) • d = frobG • d := rfl
      have hval := untilt_frobGal_smul ((1, frobG) : FrobGal (p := p)) d
      rw [hfg] at hval
      simpa using congrArg Subtype.val hval
    rw [h1, ← smul_coe_Cp frobG x, ← smul_sub, norm_smul_Cp]
    exact hx_dist
  have hdiff_lt : ‖(((frobG • d).untilt : OC (p := p)) : ℂ_[p]) - ((d.untilt : OC (p := p)) : ℂ_[p]) ^ p‖ < 1 := by
    have hsplit : (((frobG • d).untilt : OC (p := p)) : ℂ_[p]) - ((d.untilt : OC (p := p)) : ℂ_[p]) ^ p =
        ((((frobG • d).untilt : OC (p := p)) : ℂ_[p]) - (frobG x : ℂ_[p])) +
          (((frobG x : ℂ_[p]) - (x : ℂ_[p]) ^ p) + ((x : ℂ_[p]) ^ p - ((d.untilt : OC (p := p)) : ℂ_[p]) ^ p)) := by abel
    rw [hsplit]
    refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hgd_dist ?_)
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hφx_lt hpow_lt)
  have hsub_lt : ‖(((frobG • d - d ^ p).untilt : OC (p := p)) : ℂ_[p])‖ < 1 := by
    have hmodp : ((frobG • d - d ^ p).untilt : OC (p := p)) - ((frobG • d).untilt - d.untilt ^ p) ∈
        Ideal.span {(p : OC (p := p))} := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      change Ideal.Quotient.mk (Ideal.span {(p : OC (p := p))}) ((frobG • d - d ^ p).untilt - ((frobG • d).untilt - d.untilt ^ p)) = 0
      rw [RingHom.map_sub, RingHom.map_sub, RingHom.map_pow]
      have hmk : ∀ y : OFlat (p := p),
          Ideal.Quotient.mk (Ideal.span {(p : OC (p := p))}) y.untilt = y.coeff 0 :=
        fun y => OFlat.mk_untiltRoot 0 y
      rw [hmk, hmk, hmk, map_sub, map_pow, sub_self]
    rcases Ideal.mem_span_singleton.mp hmodp with ⟨q, hq⟩
    have hcast : (((frobG • d - d ^ p).untilt : OC (p := p)) : ℂ_[p]) =
        ((((frobG • d).untilt : OC (p := p)) : ℂ_[p]) - ((d.untilt : OC (p := p)) : ℂ_[p]) ^ p) +
          (p : ℂ_[p]) * ((q : OC (p := p)) : ℂ_[p]) := by
      have h' := congrArg Subtype.val hq
      push_cast at h'
      linear_combination h'
    rw [hcast]
    refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hdiff_lt ?_)
    rw [norm_mul]
    have hp_norm : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by
      have h' : ‖(p : ℚ_[p])‖ = ‖(p : ℂ_[p])‖ := by simpa using (norm_algebraMap' ℂ_[p] (p : ℚ_[p])).symm
      rw [← h', Padic.norm_p]
    have hlt1 : ‖(p : ℂ_[p])‖ < 1 := by
      rw [hp_norm]; exact inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.mpr hp.out.one_lt)
    calc ‖(p : ℂ_[p])‖ * ‖((q : OC (p := p)) : ℂ_[p])‖
        ≤ ‖(p : ℂ_[p])‖ * 1 := mul_le_mul_of_nonneg_left (mem_valRingCp.mp q.2) (norm_nonneg _)
      _ = ‖(p : ℂ_[p])‖ := mul_one _
      _ < 1 := hlt1
  linarith

/-- Helper: in `OFlat`, any element `z` with `z ^ q = z` (`q ≥ 2`) and `residue z = 0` must be `0`. -/
lemma oflat_eq_zero_of_pow_eq_self_of_residue_eq_zero {q : ℕ} (hq : 2 ≤ q)
    {z : OFlat (p := p)} (hpow : z ^ q = z) (hres : IsLocalRing.residue (OFlat (p := p)) z = 0) :
    z = 0 := by
  by_contra hz
  have h1 : z * (z ^ (q - 1) - 1) = 0 := by
    have hq1 : z * z ^ (q - 1) = z ^ q := by
      conv_rhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ q), _root_.pow_succ']
    linear_combination hq1 + hpow
  have hpow1 : z ^ (q - 1) = 1 := sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hz)
  have hunit : IsUnit z := by
    refine isUnit_iff_exists_inv.mpr ⟨z ^ (q - 2), ?_⟩
    have hq2 : z * z ^ (q - 2) = z ^ (q - 1) := by
      conv_rhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ q - 1), _root_.pow_succ']
      rfl
    exact hq2.trans hpow1
  exact ((hunit.map (IsLocalRing.residue (OFlat (p := p)))).ne_zero) hres

/-- Inertia fixes `ι x` for every element `x` of a finite field `k` of char `p`. -/
lemma inertia_fixes_oflat_of_finite_field
    {k : Type*} [Field k] [CharP k p] [Fintype k]
    (ι : k →+* OFlat (p := p))
    {g : Gp p} (hg : g ∈ inertiaGroup (Gp p) (intQpBar p)) (x : k) :
    g • ι x = ι x := by
  have : Fact p.Prime := ⟨hp.out⟩
  have hq : 2 ≤ Fintype.card k := Fintype.one_lt_card
  have hx_pow : x ^ Fintype.card k = x := FiniteField.pow_card x
  have hι_pow : (ι x) ^ Fintype.card k = ι x := by rw [← map_pow, hx_pow]
  have hg_pow : (g • ι x) ^ Fintype.card k = g • ι x := by
    change (MulSemiringAction.toRingHom (Gp p) (OFlat (p := p)) g (ι x)) ^ Fintype.card k =
      MulSemiringAction.toRingHom (Gp p) (OFlat (p := p)) g (ι x)
    rw [← map_pow, hι_pow]
  -- `Fintype.card k = p ^ f`, so `(g • ι x - ι x) ^ (Fintype.card k) = g • ι x - ι x`.
  obtain ⟨f, hf, hcard⟩ := FiniteField.card k p
  have hsub_pow : (g • ι x - ι x) ^ Fintype.card k = g • ι x - ι x := by
    rw [hcard, sub_pow_char_pow, ← hcard, hg_pow, hι_pow]
  have hres : IsLocalRing.residue (OFlat (p := p)) (g • ι x - ι x) = 0 := by
    rw [map_sub, residue_smul_of_inertia hg, sub_self]
  exact sub_eq_zero.mp (oflat_eq_zero_of_pow_eq_self_of_residue_eq_zero hq hsub_pow hres)

/-- Frobenius `frobG` acts on `ι x` (for `x` in a finite field `k`) by `frobG • ι x = ι (x ^ p)`. -/
lemma isFrob_smul_oflat_of_finite_field
    {k : Type*} [Field k] [CharP k p] [Fintype k]
    (ι : k →+* OFlat (p := p))
    {frobG : Gp p} (hfrobG : IsFrob (intQpBar p) p frobG) (x : k) :
    frobG • ι x = ι (x ^ p) := by
  have : Fact p.Prime := ⟨hp.out⟩
  have hq : 2 ≤ Fintype.card k := Fintype.one_lt_card
  obtain ⟨f, _, hcard⟩ := FiniteField.card k p
  have hι_pow : (ι x) ^ Fintype.card k = ι x := by rw [← map_pow, FiniteField.pow_card x]
  have hιp_pow : (ι (x ^ p)) ^ Fintype.card k = ι (x ^ p) := by rw [← map_pow, FiniteField.pow_card (x ^ p)]
  have hg_pow : (frobG • ι x) ^ Fintype.card k = frobG • ι x := by
    change (MulSemiringAction.toRingHom (Gp p) (OFlat (p := p)) frobG (ι x)) ^ Fintype.card k =
      MulSemiringAction.toRingHom (Gp p) (OFlat (p := p)) frobG (ι x)
    rw [← map_pow, hι_pow]
  have hsub_pow : (frobG • ι x - ι (x ^ p)) ^ Fintype.card k = frobG • ι x - ι (x ^ p) := by
    rw [hcard, sub_pow_char_pow, ← hcard, hg_pow, hιp_pow]
  have hres : IsLocalRing.residue (OFlat (p := p)) (frobG • ι x - ι (x ^ p)) = 0 := by
    rw [map_sub, residue_smul_of_isFrob_oflat hfrobG, map_pow, map_pow, sub_self]
  exact sub_eq_zero.mp (oflat_eq_zero_of_pow_eq_self_of_residue_eq_zero hq hsub_pow hres)

/-- Iterated Frobenius `(frobG ^ n) • ι x = ι (x ^ (p ^ n))` on a finite field `k`. -/
lemma isFrob_pow_smul_oflat_of_finite_field
    {k : Type*} [Field k] [CharP k p] [Fintype k]
    (ι : k →+* OFlat (p := p))
    {frobG : Gp p} (hfrobG : IsFrob (intQpBar p) p frobG) (n : ℕ) (x : k) :
    (frobG ^ n) • ι x = ι (x ^ (p ^ n)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [_root_.pow_succ', mul_smul, ih, isFrob_smul_oflat_of_finite_field ι hfrobG, ← pow_mul, ← pow_succ]

/-- Iterated Frobenius on `ResidueField OFlat`: `residue ((frobG ^ n) • d) = (residue d) ^ (p ^ n)`. -/
lemma residue_smul_of_isFrob_pow_oflat
    {frobG : Gp p} (hfrobG : IsFrob (intQpBar p) p frobG) (n : ℕ) (d : OFlat (p := p)) :
    IsLocalRing.residue (OFlat (p := p)) ((frobG ^ n) • d) =
      (IsLocalRing.residue (OFlat (p := p)) d) ^ (p ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [_root_.pow_succ', mul_smul, residue_smul_of_isFrob_oflat hfrobG, ih, ← pow_mul, ← pow_succ]

/-- Helper: in `AcrisMod 1`, `AcrisMod.galAct 1 g (mk 1 [α]) = m.val • mk 1 [α]` whenever
`g • α = (m.val : OFlat) * α`. -/
private lemma acrisMod_galAct_teichmuller_of_smul_nat
    (g : Gp p) (α : OFlat (p := p)) (m : Fin p)
    (hm : g • α = (m.val : OFlat (p := p)) * α) :
    AcrisMod.galAct (p := p) 1 g (AcrisMod.mk 1 (Acris.ofAinf (WittVector.teichmuller p α))) =
      m.val • AcrisMod.mk (p := p) 1 (Acris.ofAinf (WittVector.teichmuller p α)) := by
  have : Fact p.Prime := ⟨hp.out⟩
  rw [AcrisMod.galAct_mk]
  have hact : Acris.galAct g (Acris.ofAinf (WittVector.teichmuller p α)) =
      Acris.ofAinf (WittVector.teichmuller p (m.val : OFlat (p := p))) *
        Acris.ofAinf (WittVector.teichmuller p α) := by
    rw [show Acris.galAct g (Acris.ofAinf (WittVector.teichmuller p α)) =
      Acris.ofAinf (g • WittVector.teichmuller p α) from
      Acris.act_ofAinf (1, g) (WittVector.teichmuller p α)]
    rw [← map_mul]; congr 1
    have h1 : g • WittVector.teichmuller p α = WittVector.teichmuller p (g • α) :=
      WittVector.map_teichmuller p (MulSemiringAction.toRingHom (Gp p) (OFlat (p := p)) g) α
    rw [h1, hm, map_mul]
  rw [hact, map_mul]
  have htm : AcrisMod.mk (p := p) 1 (Acris.ofAinf (WittVector.teichmuller p (m.val : OFlat (p := p)))) =
      (m.val : AcrisMod (p := p) 1) := by
    rw [← sub_eq_zero, ← map_natCast (AcrisMod.mk (p := p) 1), ← map_sub]
    change Ideal.Quotient.mk (Ideal.span {(p : Acris (p := p)) ^ 1}) _ = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, pow_one]
    have hconst : WittVector.constantCoeff
        (WittVector.teichmuller p (m.val : OFlat (p := p)) - (m.val : Ainf (p := p))) = 0 := by
      rw [map_sub]
      change (WittVector.teichmuller p (m.val : OFlat (p := p))).coeff 0 -
        WittVector.constantCoeff (m.val : Ainf (p := p)) = 0
      rw [WittVector.teichmuller_coeff_zero, map_natCast, sub_self]
    let w : Ainf (p := p) := WittVector.teichmuller p (m.val : OFlat (p := p)) - (m.val : Ainf (p := p))
    let w' : Ainf (p := p) := WittVector.mk p (fun i => w.coeff (i + 1))
    have hwV : WittVector.verschiebung w' = w := by
      ext i; cases i with
      | zero => rw [WittVector.verschiebung_coeff_zero]; exact hconst.symm
      | succ i => rw [WittVector.verschiebung_coeff_succ, WittVector.coeff_mk]
    have hperf_OFlat : Function.Surjective (frobenius (OFlat (p := p)) p) := by
      intro z
      haveI : IsAbsIntegrallyClosed (OFlat (p := p)) := OFlat.isAbsIntegrallyClosed
      let Q : Polynomial (OFlat (p := p)) := Polynomial.X ^ p - Polynomial.C z
      have hQm : Q.Monic :=
        (Polynomial.monic_X_pow p).sub_of_left
          (lt_of_le_of_lt Polynomial.degree_C_le (by simp; exact_mod_cast hp.out.pos))
      have hQnd : Q.natDegree = p := by
        refine Polynomial.natDegree_eq_of_degree_eq_some ?_
        rw [Polynomial.degree_sub_eq_left_of_degree_lt]
        · simp
        · exact lt_of_le_of_lt Polynomial.degree_C_le (by simp; exact_mod_cast hp.out.pos)
      obtain ⟨r₀, hr₀⟩ := IsAbsIntegrallyClosed.exists_root Q hQm (by rw [hQnd]; exact hp.out.pos)
      exact ⟨r₀, sub_eq_zero.mp (by simpa [Q, Polynomial.IsRoot.def, frobenius_def] using hr₀)⟩
    obtain ⟨w'', hw''⟩ := WittVector.frobenius_surjective_of_perfect p hperf_OFlat w'
    refine ⟨Acris.ofAinf w'', ?_⟩
    have hpw : w = (p : Ainf (p := p)) * w'' := by
      rw [← hwV, ← hw'', WittVector.verschiebung_frobenius, mul_comm]
    have := congrArg (Acris.ofAinf (p := p)) hpw
    simpa [w, map_sub, map_mul, map_natCast] using this
  rw [htm, nsmul_eq_mul]

/-- Helper: `TcrisHom.galAction` commutes with `nsmul`. -/
private lemma galAction_nsmul {R : Type*} [CommRing R] {σ : R →+* R} {q : ℕ}
    {Γ : Type*} [Group Γ] (X : FLModule R σ q) (P : FLPeriodTarget R σ q Γ)
    (g : Γ) (n : ℕ) (t : TcrisHom X P) :
    TcrisHom.galAction X P g (n • t) = n • TcrisHom.galAction X P g t := by
  induction n with
  | zero => rw [zero_smul, zero_smul, TcrisHom.galAction_zero]
  | succ n ih => rw [succ_nsmul, succ_nsmul, TcrisHom.galAction_add, ih]

set_option maxHeartbeats 2400000 in
/-- **`UnramIsFullOn` for all `rankOneUnit` Pairs over any Finite Field `k`:**
For any finite field `k` of char `p` (`Fintype k`), any `ι : k →+* OFlat`, any `ψ : Γ →* Gp p`
whose image is `G_{K_0} = { g ∈ Gp p | ∀ x : k, g • ι x = ι x }` (which for `k = ZMod p` is simply
`Function.Surjective ψ`), all weights `0 ≤ r₁, r₂ < p - 1`, and all units `u₁, u₂ : (WittMod p k 1)ˣ`:
`TcrisHom.UnramIsFullOn (AcrisModUnramTarget ι 1 ψ hfix) (rankOneUnit ... r₁ u₁) (rankOneUnit ... r₂ u₂)`. -/
theorem TcrisHom.unram_isFullOn_rankOneUnit_finite
    {k : Type*} [Field k] [CharP k p] [Fintype k]
    (ι : k →+* OFlat (p := p))
    {Γ : Type*} [Group Γ] (ψ : Γ →* Gp p)
    (hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x)
    (hψ_K0 : ∀ g : Gp p, (∀ x : k, g • ι x = ι x) → g ∈ Set.range ψ)
    {r₁ r₂ : ℕ} (hr₁ : r₁ < p - 1) (hr₂ : r₂ < p - 1)
    (u₁ u₂ : (@WittMod p ⟨hp.out⟩ k _ 1)ˣ) :
    letI : Fact p.Prime := ⟨hp.out⟩
    let P := AcrisModUnramTarget (p := p) ι 1 ψ hfix
    TcrisHom.UnramIsFullOn P
      (FLModule.rankOneUnit (WittMod p k 1) (WittMod.frob p k 1) p r₁ hr₁ u₁)
      (FLModule.rankOneUnit (WittMod p k 1) (WittMod.frob p k 1) p r₂ hr₂ u₂) := by
  have : Fact p.Prime := ⟨hp.out⟩
  let hperf : Function.Surjective (frobenius k p) := Finite.surjective_of_injective (frobenius_inj k p)
  let eq1 : WittMod p k 1 ≃+* k := WittMod.equivModOne p hperf
  let P := AcrisModUnramTarget (p := p) ι 1 ψ hfix
  let M := FLModule.rankOneUnit (WittMod p k 1) (WittMod.frob p k 1) p r₁ hr₁ u₁
  let N := FLModule.rankOneUnit (WittMod p k 1) (WittMod.frob p k 1) p r₂ hr₂ u₂
  dsimp only
  intro α hG
  by_cases hα0 : α = 0
  · refine ⟨FLModule.Hom.zero M N, ?_⟩
    rw [hα0]
    ext t x
    exact map_zero t.toLinearMap
  -- Pick generators `genM ∈ TcrisHom M P` and `genN ∈ TcrisHom N P` via `exists_linearEquiv_rankOneUnit_zpModOne`.
  obtain ⟨α₁, hα₁_pow, ⟨eM⟩, hM_span⟩ :=
    TcrisHom.exists_linearEquiv_rankOneUnit_zpModOne (p := p) hperf ι r₁ hr₁ u₁ ψ hfix
  obtain ⟨α₂, hα₂_pow, ⟨eN⟩, hN_span⟩ :=
    TcrisHom.exists_linearEquiv_rankOneUnit_zpModOne (p := p) hperf ι r₂ hr₂ u₂ ψ hfix
  -- Helper: construct the canonical generator `gen` with `gen 1 = [α] * tPrim^r` and `p`-order characterization.
  have hgen_build : ∀ (r : ℕ) (hr : r < p - 1) (u : (WittMod p k 1)ˣ) (αu : (OFlat (p := p))ˣ),
      αu.val ^ (p - 1) = ι (eq1 u.val) →
      ∃ gen : TcrisHom (FLModule.rankOneUnit (WittMod p k 1) (WittMod.frob p k 1) p r hr u) P,
        gen.toLinearMap 1 = AcrisMod.mk 1 (Acris.ofAinf (WittVector.teichmuller p αu.val) * Acris.tPrim (p := p) ^ r) ∧
        gen ≠ 0 ∧
        (∀ m : ℕ, m • gen = 0 ↔ p ∣ m) ∧
        (∀ γ : Γ, ∀ m : Fin p, ψ γ • αu.val = (m.val : OFlat (p := p)) * αu.val →
          TcrisHom.galAction _ P γ gen =
            m.val • (((PadicInt.toZModPow (p := p) 1 ((cyclotomicGp (ψ γ) : ℤ_[p]) ^ r)).val) • gen)) := by
    intro r hr u αu hαu_pow
    let tαA : Acris (p := p) := Acris.ofAinf (WittVector.teichmuller p αu.val)
    let u₀ : kˣ := Units.map eq1.toMonoidHom u
    have hαu_frob : αu.val ^ p = ι u₀.val * αu.val := by
      have hp_eq : p = (p - 1) + 1 := by have := hp.out.two_le; omega
      calc αu.val ^ p = αu.val ^ ((p - 1) + 1) := congrArg (αu.val ^ ·) hp_eq
        _ = αu.val ^ (p - 1) * αu.val := pow_succ _ _
        _ = ι u₀.val * αu.val := by rw [hαu_pow]; rfl
    have htα_frob : Acris.frob tαA = Acris.ofWitt ι (WittVector.teichmuller p u₀.val) * tαA := by
      rw [Acris.frob, Acris.act_ofAinf]
      change Acris.ofAinf (frobEnd (WittVector.teichmuller p αu.val)) =
        Acris.ofAinf (WittVector.map ι (WittVector.teichmuller p u₀.val)) *
          Acris.ofAinf (WittVector.teichmuller p αu.val)
      rw [← map_mul]; congr 1
      rw [frobEnd_eq_frobenius, WittVector.map_teichmuller]
      ext m; by_cases hm : m = 0
      · subst hm
        rw [WittVector.coeff_frobenius_charP, WittVector.teichmuller_coeff_zero,
          WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero, WittVector.teichmuller_coeff_zero]
        exact hαu_frob
      · have htmul : WittVector.teichmuller p (ι u₀.val) * WittVector.teichmuller p αu.val =
            WittVector.teichmuller p (ι u₀.val * αu.val) :=
          (map_mul (WittVector.teichmuller p) (ι u₀.val) αu.val).symm
        rw [htmul, WittVector.coeff_frobenius_charP, WittVector.teichmuller_coeff_pos p αu.val m (by omega),
          zero_pow hp.out.ne_zero, WittVector.teichmuller_coeff_pos p _ m (by omega)]
    have hu_mk : AcrisMod.ofWittMod (p := p) ι 1 u.val =
        AcrisMod.mk 1 (Acris.ofWitt ι (WittVector.teichmuller p u₀.val)) := by
      have heq : u.val = WittMod.mk p k 1 (WittVector.teichmuller p u₀.val) := by
        apply eq1.injective
        rw [WittMod.equivModOne_mk, WittVector.teichmuller_coeff_zero]; rfl
      rw [heq, AcrisMod.ofWittMod_mk]
    let xgen : AcrisMod (p := p) 1 := AcrisMod.mk 1 (tαA * Acris.tPrim (p := p) ^ r)
    have hgen_fil : xgen ∈ P.fil r :=
      Ideal.mem_map_of_mem (AcrisMod.mk (p := p) 1).toRingHom
        (Ideal.mul_mem_left _ _ (Acris.tPrim_pow_mem_pdFil r))
    have hgen_fix : P.divFrob r (Nat.le_of_lt hr) ⟨xgen, hgen_fil⟩ =
        @HSMul.hSMul (WittMod p k 1) P.Carrier P.Carrier instHSMul u.val xgen := by
      change AcrisMod.divFrob 1 r (Nat.le_of_lt hr) ⟨xgen, hgen_fil⟩ =
        AcrisMod.ofWittMod (p := p) ι 1 u.val * xgen
      have hsub : (⟨xgen, hgen_fil⟩ : (AcrisMod.fil (p := p) 1 r).restrictScalars ℤ_[p]) =
          ⟨AcrisMod.mk 1 (Acris.tPrim (p := p) ^ r * tαA),
            Ideal.mem_map_of_mem (AcrisMod.mk (p := p) 1).toRingHom (Ideal.mul_mem_right _ _ (Acris.tPrim_pow_mem_pdFil r))⟩ :=
        Subtype.ext (congrArg (AcrisMod.mk 1) (mul_comm _ _))
      rw [hsub, AcrisMod.divFrob_mk 1 r (Nat.le_of_lt hr) ⟨Acris.tPrim (p := p) ^ r * tαA, Ideal.mul_mem_right _ _ (Acris.tPrim_pow_mem_pdFil r)⟩,
        Acris.divFrob_mul_right r (Nat.le_of_lt hr) ⟨Acris.tPrim (p := p) ^ r, Acris.tPrim_pow_mem_pdFil r⟩ tαA,
        Acris.divFrob_tPrim_pow r (Nat.le_of_lt hr), htα_frob, hu_mk]
      change AcrisMod.mk 1 (Acris.tPrim (p := p) ^ r * (Acris.ofWitt ι (WittVector.teichmuller p u₀.val) * tαA)) =
        AcrisMod.mk 1 (Acris.ofWitt ι (WittVector.teichmuller p u₀.val)) *
          AcrisMod.mk 1 (tαA * Acris.tPrim (p := p) ^ r)
      rw [← map_mul]; congr 1; ring
    let gen := (TcrisHom.equivRankOneUnit P r hr u).symm ⟨⟨xgen, hgen_fil⟩, hgen_fix⟩
    have hgen1 : gen.toLinearMap 1 = xgen := by
      change AcrisMod.ofWittMod (p := p) ι 1 (1 : WittMod p k 1) * xgen = xgen
      rw [map_one, one_mul]
    have hord : ∀ m : ℕ, m • gen = 0 ↔ p ∣ m := by
      intro m
      constructor
      · intro hm0
        have h1 := congrArg (fun f : TcrisHom _ P => f.toLinearMap 1) hm0
        have hns : ∀ (n : ℕ) (h : TcrisHom (FLModule.rankOneUnit (WittMod p k 1) (WittMod.frob p k 1) p r hr u) P),
            (n • h).toLinearMap 1 = n • (h.toLinearMap 1) := by
          intro n h; induction n with
          | zero => simp; rfl
          | succ n ih => rw [succ_nsmul, succ_nsmul, ← ih]; rfl
        rw [hns, hgen1] at h1
        have h1' : AcrisMod.mk (p := p) 1 (m • (tαA * Acris.tPrim (p := p) ^ r)) = 0 := by
          rw [map_nsmul]; exact h1
        change Ideal.Quotient.mk (Ideal.span {(p : Acris (p := p)) ^ 1}) _ = 0 at h1'
        have hdvd : (p : Acris (p := p)) ∣ (m : Acris (p := p)) * (tαA * Acris.tPrim (p := p) ^ r) := by
          simpa [pow_one, nsmul_eq_mul] using Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h1')
        let tαInvA : Acris (p := p) := Acris.ofAinf (WittVector.teichmuller p αu.inv)
        have hinv : tαA * tαInvA = 1 := by simp only [tαA, tαInvA, ← map_mul, αu.val_inv, map_one]
        have hdvd_t : (p : Acris (p := p)) ∣ (m : ℤ_[p]) • Acris.tPrim (p := p) ^ r := by
          rcases hdvd with ⟨w, hw⟩
          refine ⟨w * tαInvA, ?_⟩
          have h2 : (m : ℤ_[p]) • Acris.tPrim (p := p) ^ r =
              ((m : Acris (p := p)) * (tαA * Acris.tPrim (p := p) ^ r)) * tαInvA := by
            rw [Algebra.smul_def, map_natCast]
            calc (m : Acris (p := p)) * Acris.tPrim (p := p) ^ r
                = (m : Acris (p := p)) * ((tαA * tαInvA) * Acris.tPrim (p := p) ^ r) := by rw [hinv, one_mul]
              _ = ((m : Acris (p := p)) * (tαA * Acris.tPrim (p := p) ^ r)) * tαInvA := by ring
          rw [h2, hw]; ring
        have hmk0 : (m : ℤ_[p]) • AcrisMod.mk (p := p) 1 (Acris.tPrim (p := p) ^ r) = 0 := by
          rw [← map_smul]
          change Ideal.Quotient.mk (Ideal.span {(p : Acris (p := p)) ^ 1}) _ = 0
          rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, pow_one]
          exact hdvd_t
        have hp_dvd_zp : (p : ℤ_[p]) ∣ (m : ℤ_[p]) := by
          simpa [pow_one] using (AcrisMod.smul_tPrim_pow_eq_zero_iff (p := p) 1 hr (m : ℤ_[p])).mp hmk0
        rcases hp_dvd_zp with ⟨q, hq⟩
        have h0 : PadicInt.toZModPow (p := p) 1 (m : ℤ_[p]) = 0 := by
          have hp0 : (p : ZMod (p ^ 1)) = 0 := by rw [pow_one]; exact ZMod.natCast_self p
          rw [hq, map_mul, map_natCast, hp0, zero_mul]
        rw [map_natCast] at h0
        simpa [pow_one] using (ZMod.natCast_eq_zero_iff m (p ^ 1)).mp h0
      · rintro ⟨q, rfl⟩
        apply (TcrisHom.equivRankOneUnit P r hr u).injective
        apply Subtype.ext; apply Subtype.ext
        have hns : ∀ (n : ℕ) (h : TcrisHom (FLModule.rankOneUnit (WittMod p k 1) (WittMod.frob p k 1) p r hr u) P),
            (n • h).toLinearMap 1 = n • (h.toLinearMap 1) := by
          intro n h; induction n with
          | zero => simp; rfl
          | succ n ih => rw [succ_nsmul, succ_nsmul, ← ih]; rfl
        have hp0 : (p : AcrisMod (p := p) 1) = 0 := by
          simpa [pow_one] using AcrisMod.natCast_p_pow_eq_zero' (p := p) 1
        change ((p * q) • gen).toLinearMap 1 = 0
        rw [hns, hgen1]
        change ((p * q) • xgen : AcrisMod (p := p) 1) = 0
        rw [nsmul_eq_mul, Nat.cast_mul, hp0, zero_mul, zero_mul]
    have hne0 : gen ≠ 0 := by
      intro h0
      have h1 : 1 • gen = 0 := by rw [one_smul, h0]
      exact hp.out.not_dvd_one ((hord 1).mp h1)
    refine ⟨gen, hgen1, hne0, hord, fun γ m hm => ?_⟩
    set g := ψ γ
    set kC : ℕ := (PadicInt.toZModPow (p := p) 1 ((cyclotomicGp g : ℤ_[p]) ^ r)).val
    have hkC_eq : AcrisMod.mk (p := p) 1 (((cyclotomicGp g : ℤ_[p]) ^ r) • Acris.tPrim (p := p) ^ r) =
        kC • AcrisMod.mk (p := p) 1 (Acris.tPrim (p := p) ^ r) := by
      rw [map_smul, ← Nat.cast_smul_eq_nsmul ℤ_[p], ← sub_eq_zero, ← sub_smul]
      have hdvd : (p : ℤ_[p]) ∣ ((cyclotomicGp g : ℤ_[p]) ^ r - (kC : ℤ_[p])) := by
        have hker : ((cyclotomicGp g : ℤ_[p]) ^ r - (kC : ℤ_[p])) ∈
            RingHom.ker (PadicInt.toZModPow (p := p) 1) := by
          rw [RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
        rw [PadicInt.ker_toZModPow (p := p) 1, Ideal.mem_span_singleton, pow_one] at hker
        exact hker
      have hp0 : (p : AcrisMod (p := p) 1) = 0 := by
        simpa [pow_one] using AcrisMod.natCast_p_pow_eq_zero' (p := p) 1
      rcases hdvd with ⟨q, hq⟩
      rw [hq, mul_smul]
      change ((p : ℤ_[p]) • (q • AcrisMod.mk (p := p) 1 (Acris.tPrim (p := p) ^ r))) = 0
      rw [Nat.cast_smul_eq_nsmul ℤ_[p], nsmul_eq_mul, hp0, zero_mul]
    apply (TcrisHom.equivRankOneUnit P r hr u).injective
    apply Subtype.ext; apply Subtype.ext
    have hns : ∀ (n : ℕ) (h : TcrisHom (FLModule.rankOneUnit (WittMod p k 1) (WittMod.frob p k 1) p r hr u) P),
        (n • h).toLinearMap 1 = n • (h.toLinearMap 1) := by
      intro n h; induction n with
      | zero => simp; rfl
      | succ n ih => rw [succ_nsmul, succ_nsmul, ← ih]; rfl
    change AcrisMod.galAct 1 g (gen.toLinearMap 1) = (m.val • (kC • gen)).toLinearMap 1
    rw [hns, hns, hgen1]
    change AcrisMod.galAct 1 g (AcrisMod.mk 1 (tαA * Acris.tPrim (p := p) ^ r)) =
      m.val • (kC • AcrisMod.mk 1 (tαA * Acris.tPrim (p := p) ^ r))
    rw [map_mul (AcrisMod.mk (p := p) 1), map_mul (AcrisMod.galAct (p := p) 1 g),
      acrisMod_galAct_teichmuller_of_smul_nat g αu.val m hm,
      AcrisMod.galAct_mk, Acris.galAct_tPrim_pow r g, hkC_eq, smul_mul_assoc, mul_smul_comm]
  obtain ⟨genM, hgenM1, hgenM_ne0, hgenM_ord, hgenM_gal⟩ := hgen_build r₁ hr₁ u₁ α₁ hα₁_pow
  obtain ⟨genN, hgenN1, hgenN_ne0, hgenN_ord, hgenN_gal⟩ := hgen_build r₂ hr₂ u₂ α₂ hα₂_pow
  -- Write `α genN = cNat • genM` with `¬ p ∣ cNat` (since `α ≠ 0`).
  obtain ⟨c, hc⟩ := hM_span (α genN)
  let cNat : ℕ := (PadicInt.toZModPow (p := p) 1 c).val
  have hα_genN : α genN = cNat • genM := by
    apply (TcrisHom.equivRankOneUnit P r₁ hr₁ u₁).injective
    apply Subtype.ext; apply Subtype.ext
    have hns : ∀ (n : ℕ) (h : TcrisHom M P), (n • h).toLinearMap 1 = n • (h.toLinearMap 1) := by
      intro n h; induction n with
      | zero => simp; rfl
      | succ n ih => rw [succ_nsmul, succ_nsmul, ← ih]; rfl
    change (α genN).toLinearMap 1 = (cNat • genM).toLinearMap 1
    rw [hns, hgenM1, hc]
    change c • AcrisMod.mk (p := p) 1 (Acris.ofAinf (WittVector.teichmuller p α₁.val) * Acris.tPrim (p := p) ^ r₁) =
      cNat • AcrisMod.mk (p := p) 1 (Acris.ofAinf (WittVector.teichmuller p α₁.val) * Acris.tPrim (p := p) ^ r₁)
    rw [← Nat.cast_smul_eq_nsmul ℤ_[p], ← sub_eq_zero, ← sub_smul]
    have hdvd : (p : ℤ_[p]) ∣ (c - (cNat : ℤ_[p])) := by
      have hker : (c - (cNat : ℤ_[p])) ∈ RingHom.ker (PadicInt.toZModPow (p := p) 1) := by
        rw [RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
      rw [PadicInt.ker_toZModPow (p := p) 1, Ideal.mem_span_singleton, pow_one] at hker
      exact hker
    have hp0 : (p : AcrisMod (p := p) 1) = 0 := by
      simpa [pow_one] using AcrisMod.natCast_p_pow_eq_zero' (p := p) 1
    rcases hdvd with ⟨q, hq⟩
    rw [hq, mul_smul]
    change ((p : ℤ_[p]) • (q • AcrisMod.mk (p := p) 1 (Acris.ofAinf (WittVector.teichmuller p α₁.val) * Acris.tPrim (p := p) ^ r₁))) = 0
    rw [Nat.cast_smul_eq_nsmul ℤ_[p], nsmul_eq_mul, hp0, zero_mul]
  have hcNat_not_dvd : ¬ p ∣ cNat := by
    intro hdvd
    have h0 : α genN = 0 := by rw [hα_genN, (hgenM_ord cNat).mpr hdvd]
    apply hα0
    ext t x
    obtain ⟨b, hb⟩ := hN_span t
    let bNat : ℕ := (PadicInt.toZModPow (p := p) 1 b).val
    have ht_eq : t = bNat • genN := by
      apply (TcrisHom.equivRankOneUnit P r₂ hr₂ u₂).injective
      apply Subtype.ext; apply Subtype.ext
      have hns : ∀ (n : ℕ) (h : TcrisHom N P), (n • h).toLinearMap 1 = n • (h.toLinearMap 1) := by
        intro n h; induction n with
        | zero => simp; rfl
        | succ n ih => rw [succ_nsmul, succ_nsmul, ← ih]; rfl
      change t.toLinearMap 1 = (bNat • genN).toLinearMap 1
      rw [hns, hgenN1, hb]
      change b • AcrisMod.mk (p := p) 1 (Acris.ofAinf (WittVector.teichmuller p α₂.val) * Acris.tPrim (p := p) ^ r₂) =
        bNat • AcrisMod.mk (p := p) 1 (Acris.ofAinf (WittVector.teichmuller p α₂.val) * Acris.tPrim (p := p) ^ r₂)
      rw [← Nat.cast_smul_eq_nsmul ℤ_[p], ← sub_eq_zero, ← sub_smul]
      have hdvd' : (p : ℤ_[p]) ∣ (b - (bNat : ℤ_[p])) := by
        have hker : (b - (bNat : ℤ_[p])) ∈ RingHom.ker (PadicInt.toZModPow (p := p) 1) := by
          rw [RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
        rw [PadicInt.ker_toZModPow (p := p) 1, Ideal.mem_span_singleton, pow_one] at hker
        exact hker
      have hp0 : (p : AcrisMod (p := p) 1) = 0 := by
        simpa [pow_one] using AcrisMod.natCast_p_pow_eq_zero' (p := p) 1
      rcases hdvd' with ⟨q, hq⟩
      rw [hq, mul_smul]
      change ((p : ℤ_[p]) • (q • AcrisMod.mk (p := p) 1 (Acris.ofAinf (WittVector.teichmuller p α₂.val) * Acris.tPrim (p := p) ^ r₂))) = 0
      rw [Nat.cast_smul_eq_nsmul ℤ_[p], nsmul_eq_mul, hp0, zero_mul]
    rw [ht_eq, map_nsmul, h0, smul_zero]; rfl
  -- Helper: any `g ∈ Gp p` fixing `ι(k)` scales `αu` by some `m : Fin p`.
  have hsmul_fin : ∀ (u : (WittMod p k 1)ˣ) (αu : (OFlat (p := p))ˣ),
      αu.val ^ (p - 1) = ι (eq1 u.val) →
      ∀ g : Gp p, (∀ x : k, g • ι x = ι x) →
        ∃ m : Fin p, g • αu.val = (m.val : OFlat (p := p)) * αu.val := by
    intro u αu hαu_pow g hg
    have hpow : (g • αu.val * αu.inv) ^ p = g • αu.val * αu.inv := by
      have h1 : (g • αu.val) ^ (p - 1) = αu.val ^ (p - 1) := by
        have hsm : (g • αu.val) ^ (p - 1) = g • (αu.val ^ (p - 1)) :=
          (map_pow (MulSemiringAction.toRingHom (Gp p) (OFlat (p := p)) g) αu.val (p - 1)).symm
        rw [hsm, hαu_pow, hg (eq1 u.val)]
      have h2 : (g • αu.val * αu.inv) ^ (p - 1) = 1 := by
        rw [mul_pow, h1, ← mul_pow, αu.val_inv, one_pow]
      have hp_eq : p = (p - 1) + 1 := by have := hp.out.two_le; omega
      calc (g • αu.val * αu.inv) ^ p = (g • αu.val * αu.inv) ^ ((p - 1) + 1) := congrArg (_ ^ ·) hp_eq
        _ = (g • αu.val * αu.inv) ^ (p - 1) * (g • αu.val * αu.inv) := pow_succ _ _
        _ = g • αu.val * αu.inv := by rw [h2, one_mul]
    let K := FractionRing (OFlat (p := p))
    have hpowK : (algebraMap (OFlat (p := p)) K (g • αu.val * αu.inv)) ^ p =
        algebraMap (OFlat (p := p)) K (g • αu.val * αu.inv) := by rw [← map_pow, hpow]
    obtain ⟨m, hm⟩ := eq_natCast_of_pow_prime_eq_self (p := p) _ hpowK
    have hm_oflat : (m.val : OFlat (p := p)) = g • αu.val * αu.inv :=
      IsFractionRing.injective (OFlat (p := p)) K (by simpa using hm)
    refine ⟨m, ?_⟩
    calc g • αu.val = (g • αu.val * αu.inv) * αu.val := by rw [mul_assoc, αu.inv_val, mul_one]
      _ = (m.val : OFlat (p := p)) * αu.val := by rw [hm_oflat]
  -- Step 1: Use inertia + cyclotomic character to deduce `r₁ = r₂`.
  have hr_eq : r₁ = r₂ := by
    by_contra hne
    obtain ⟨ζ, hζ⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
    have hord_ζ : orderOf ζ = p - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hζ, Nat.card_eq_fintype_card,
        ZMod.card_units_eq_totient, Nat.totient_prime hp.out]
    let a : ℕ := (ζ.val : ZMod p).val
    have ha_cast : (a : ZMod p) = ζ.val := ZMod.natCast_zmod_val ζ.val
    have ha_cop : p.Coprime a := by
      rw [hp.out.coprime_iff_not_dvd]
      intro hd
      have h0 : (a : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff a p).mpr hd
      rw [ha_cast] at h0
      exact Units.ne_zero ζ h0
    obtain ⟨g, hg_ine, hg_cyc⟩ := New.Selmer.exists_inertia_cyclotomicGp_eq (p := p) a ha_cop
    have hg_fix : ∀ x : k, g • ι x = ι x := inertia_fixes_oflat_of_finite_field ι hg_ine
    obtain ⟨γ, hγ⟩ := hψ_K0 g hg_fix
    -- Inertia fixes both `α₁` and `α₂`.
    have hfix_α : ∀ (u : (WittMod p k 1)ˣ) (αu : (OFlat (p := p))ˣ),
        αu.val ^ (p - 1) = ι (eq1 u.val) → g • αu.val = ((1 : Fin p).val : OFlat (p := p)) * αu.val := by
      intro u αu hαu_pow
      obtain ⟨m, hm⟩ := hsmul_fin u αu hαu_pow g hg_fix
      have hres := congrArg (IsLocalRing.residue (OFlat (p := p))) hm
      rw [residue_smul_of_inertia hg_ine, map_mul, map_natCast] at hres
      have hres_u : IsLocalRing.residue (OFlat (p := p)) αu.val ≠ 0 :=
        (αu.isUnit.map (IsLocalRing.residue (OFlat (p := p)))).ne_zero
      have hm1 : (m.val : IsLocalRing.ResidueField (OFlat (p := p))) = 1 :=
        mul_right_cancel₀ hres_u (by rw [one_mul]; exact hres.symm)
      have hm_eq1 : m.val = 1 := by
        have h0 : ((m.val : ZMod p) : ZMod p) = 1 := by
          haveI : CharP (IsLocalRing.ResidueField (OFlat (p := p))) p := by
            refine ⟨fun n => ?_⟩
            rw [← map_natCast (IsLocalRing.residue (OFlat (p := p))), IsLocalRing.residue_eq_zero_iff]
            constructor
            · intro hmem
              by_contra hndvd
              have hcop : p.Coprime n := hp.out.coprime_iff_not_dvd.mpr hndvd
              have hu : IsUnit (n : ZMod p) := (ZMod.isUnit_iff_coprime n p).mpr hcop.symm
              have hne : (n : OFlat (p := p)) ≠ 0 := by
                intro h0'; exact hndvd ((CharP.cast_eq_zero_iff (OFlat (p := p)) p n).mp h0')
              have huO : IsUnit (n : OFlat (p := p)) := by
                have := hu.map (ZMod.castHom (dvd_refl p) (OFlat (p := p)))
                simpa using this
              exact ((IsLocalRing.mem_maximalIdeal _).mp hmem) huO
            · intro hdvd
              rw [(CharP.cast_eq_zero_iff (OFlat (p := p)) p n).mpr hdvd]
              exact Ideal.zero_mem _
          rcases Nat.eq_zero_or_pos m.val with h0 | hpos
          · rw [h0, Nat.cast_zero] at hm1; exact absurd hm1 zero_ne_one
          · have hdvd : p ∣ m.val - 1 := by
              rw [← CharP.cast_eq_zero_iff (IsLocalRing.ResidueField (OFlat (p := p))) p]
              rw [Nat.cast_sub hpos, Nat.cast_one, hm1, sub_self]
            have hlt : m.val - 1 < p := by omega
            have hsub0 : m.val - 1 = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
            have hm1' : m.val = 1 := by omega
            rw [hm1', Nat.cast_one]
        have hlt : m.val < p := m.isLt
        have := congrArg ZMod.val h0
        rw [ZMod.val_natCast_of_lt hlt, ZMod.val_one'' hp.out.ne_one] at this
        exact this
      have hfin1 : (1 : Fin p).val = 1 := Nat.mod_eq_of_lt hp.out.one_lt
      rw [hm, hm_eq1, hfin1]
    have hGγ := hG γ genN
    have h1 := hgenN_gal γ 1 (hγ.symm ▸ hfix_α u₂ α₂ hα₂_pow)
    have h2 := hgenM_gal γ 1 (hγ.symm ▸ hfix_α u₁ α₁ hα₁_pow)
    rw [h1, hα_genN, map_nsmul, map_nsmul, hα_genN, galAction_nsmul, h2] at hGγ
    have hfin1 : (1 : Fin p).val = 1 := Nat.mod_eq_of_lt hp.out.one_lt
    rw [hfin1, one_smul, one_smul] at hGγ
    -- `k₂ * cNat ≡ k₁ * cNat (mod p)`, hence `ζ ^ r₂ = ζ ^ r₁`.
    set k₁ := (PadicInt.toZModPow (p := p) 1 ((cyclotomicGp (ψ γ) : ℤ_[p]) ^ r₁)).val
    set k₂ := (PadicInt.toZModPow (p := p) 1 ((cyclotomicGp (ψ γ) : ℤ_[p]) ^ r₂)).val
    have hkeq : (k₁ : ZMod p) = (k₂ : ZMod p) := by
      have hmul_eq : (k₂ * cNat) • genM = (cNat * k₁) • genM := by
        rw [mul_nsmul', mul_nsmul']; exact hGγ
      have hdvd_diff : (k₁ : ZMod p) * (cNat : ZMod p) = (k₂ : ZMod p) * (cNat : ZMod p) := by
        rcases le_total (k₂ * cNat) (cNat * k₁) with hle | hle
        · have h0 : (cNat * k₁ - k₂ * cNat) • genM = 0 := by rw [sub_nsmul _ hle, ← hmul_eq, add_neg_cancel]
          have hd := (hgenM_ord _).mp h0
          have hz : ((cNat * k₁ - k₂ * cNat : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hd
          rw [Nat.cast_sub hle, Nat.cast_mul, Nat.cast_mul] at hz
          linear_combination hz
        · have h0 : (k₂ * cNat - cNat * k₁) • genM = 0 := by rw [sub_nsmul _ hle, hmul_eq, add_neg_cancel]
          have hd := (hgenM_ord _).mp h0
          have hz : ((k₂ * cNat - cNat * k₁ : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hd
          rw [Nat.cast_sub hle, Nat.cast_mul, Nat.cast_mul] at hz
          linear_combination -hz
      have hc_ne : (cNat : ZMod p) ≠ 0 := fun h => hcNat_not_dvd ((ZMod.natCast_eq_zero_iff cNat p).mp h)
      exact mul_right_cancel₀ hc_ne hdvd_diff
    -- Relate `(k₁ : ZMod p)` to `ζ.val ^ r₁`.
    have hk_val : ∀ r : ℕ, ((PadicInt.toZModPow (p := p) 1 ((cyclotomicGp (ψ γ) : ℤ_[p]) ^ r)).val : ZMod p) = ζ.val ^ r := by
      intro r
      rw [hγ, hg_cyc, map_pow, map_natCast]
      have hcast : ((a : ZMod (p ^ 1)) ^ r).val = ((a ^ r : ℕ) : ZMod (p ^ 1)).val := by rw [Nat.cast_pow]
      rw [hcast]
      have h1 : (((a ^ r : ℕ) : ZMod (p ^ 1)).val : ZMod p) = ((a ^ r : ℕ) : ZMod p) := by
        have hmod : ((a ^ r : ℕ) : ZMod (p ^ 1)).val = a ^ r % p := by
          rw [ZMod.val_natCast, pow_one]
        rw [hmod, ZMod.natCast_mod]
      rw [h1, Nat.cast_pow, ha_cast]
    rw [hk_val r₁, hk_val r₂] at hkeq
    have hζ_eq : ζ ^ r₁ = ζ ^ r₂ := Units.ext (by simpa using hkeq)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpow1 : ζ ^ (r₂ - r₁) = 1 := by
        have h1 : ζ ^ (r₂ - r₁) * ζ ^ r₁ = 1 * ζ ^ r₁ := by
          rw [← pow_add, Nat.sub_add_cancel hlt.le, one_mul, hζ_eq]
        exact mul_right_cancel h1
      have hdvd : p - 1 ∣ r₂ - r₁ := hord_ζ ▸ orderOf_dvd_of_pow_eq_one hpow1
      have := Nat.le_of_dvd (by omega) hdvd
      omega
    · have hpow1 : ζ ^ (r₁ - r₂) = 1 := by
        have h1 : ζ ^ (r₁ - r₂) * ζ ^ r₂ = 1 * ζ ^ r₂ := by
          rw [← pow_add, Nat.sub_add_cancel hgt.le, one_mul, hζ_eq]
        exact mul_right_cancel h1
      have hdvd : p - 1 ∣ r₁ - r₂ := hord_ζ ▸ orderOf_dvd_of_pow_eq_one hpow1
      have := Nat.le_of_dvd (by omega) hdvd
      omega
  -- Step 2: Now `r₁ = r₂`; use `frobG ^ f` to prove `N_{k/𝔽_p}(u₁ / u₂) = 1`, hence `M ≅ N`.
  subst hr_eq
  obtain ⟨fP, _, hcard⟩ := FiniteField.card k p
  let f : ℕ := fP.val
  have hf : 0 < f := fP.pos
  have hcard' : Fintype.card k = p ^ f := hcard
  obtain ⟨frobG, hfrobG_frob⟩ := (isLocalGalois_padic (p := p)).frobenius_spec.1
  have hfrobG : IsFrob (intQpBar p) p frobG := by simpa [Selmer.residueCard_padic] using hfrobG_frob
  let g₀ : Gp p := frobG ^ f
  have hg₀_fix : ∀ x : k, g₀ • ι x = ι x := fun x => by
    rw [isFrob_pow_smul_oflat_of_finite_field ι hfrobG f x, ← hcard', FiniteField.pow_card x]
  obtain ⟨γ₀, hγ₀⟩ := hψ_K0 g₀ hg₀_fix
  obtain ⟨m₁, hm₁⟩ := hsmul_fin u₁ α₁ hα₁_pow g₀ hg₀_fix
  obtain ⟨m₂, hm₂⟩ := hsmul_fin u₂ α₂ hα₂_pow g₀ hg₀_fix
  -- By `hG γ₀ genN`, `m₁ = m₂`.
  have hm_eq : m₁ = m₂ := by
    have hGγ₀ := hG γ₀ genN
    have h1 := hgenN_gal γ₀ m₂ (hγ₀.symm ▸ hm₂)
    have h2 := hgenM_gal γ₀ m₁ (hγ₀.symm ▸ hm₁)
    rw [h1, hα_genN, map_nsmul, map_nsmul, hα_genN, galAction_nsmul, h2] at hGγ₀
    set kC := (PadicInt.toZModPow (p := p) 1 ((cyclotomicGp (ψ γ₀) : ℤ_[p]) ^ r₁)).val
    have hkC_not_dvd : ¬ p ∣ kC := by
      intro hdvd
      have h0 : (kC : ZMod (p ^ 1)) = 0 := by
        rw [ZMod.natCast_eq_zero_iff]; simpa [pow_one] using hdvd
      have h1' : PadicInt.toZModPow (p := p) 1 ((cyclotomicGp (ψ γ₀) : ℤ_[p]) ^ r₁) = 0 := by
        rw [← ZMod.natCast_zmod_val (PadicInt.toZModPow (p := p) 1 _)]; exact h0
      have hker : ((cyclotomicGp (ψ γ₀) : ℤ_[p]) ^ r₁) ∈ Ideal.span {(p : ℤ_[p]) ^ 1} := by
        rw [← PadicInt.ker_toZModPow (p := p) 1]; exact h1'
      rcases Ideal.mem_span_singleton.mp hker with ⟨q, hq⟩
      have hu := ((cyclotomicGp (ψ γ₀)).isUnit.pow r₁)
      rw [hq, pow_one] at hu
      have hp_u : IsUnit (p : ℤ_[p]) := isUnit_of_mul_isUnit_left hu
      have hp_norm := PadicInt.isUnit_iff.mp hp_u
      have hpn : ‖(p : ℤ_[p])‖ = (p : ℝ)⁻¹ := PadicInt.norm_p
      rw [hpn] at hp_norm
      have : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.mpr hp.out.one_lt)
      linarith
    have hmul_eq : (m₂.val * (kC * cNat)) • genM = (cNat * (m₁.val * kC)) • genM := by
      rw [mul_nsmul', mul_nsmul', mul_nsmul', mul_nsmul']
      exact hGγ₀
    have hzm : (m₁.val : ZMod p) * ((kC : ZMod p) * (cNat : ZMod p)) =
        (m₂.val : ZMod p) * ((kC : ZMod p) * (cNat : ZMod p)) := by
      rcases le_total (m₂.val * (kC * cNat)) (cNat * (m₁.val * kC)) with hle | hle
      · have h0 : (cNat * (m₁.val * kC) - m₂.val * (kC * cNat)) • genM = 0 := by
          rw [sub_nsmul _ hle, ← hmul_eq, add_neg_cancel]
        have hz : ((cNat * (m₁.val * kC) - m₂.val * (kC * cNat) : ℕ) : ZMod p) = 0 :=
          (ZMod.natCast_eq_zero_iff _ p).mpr ((hgenM_ord _).mp h0)
        rw [Nat.cast_sub hle, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul] at hz
        linear_combination hz
      · have h0 : (m₂.val * (kC * cNat) - cNat * (m₁.val * kC)) • genM = 0 := by
          rw [sub_nsmul _ hle, hmul_eq, add_neg_cancel]
        have hz : ((m₂.val * (kC * cNat) - cNat * (m₁.val * kC) : ℕ) : ZMod p) = 0 :=
          (ZMod.natCast_eq_zero_iff _ p).mpr ((hgenM_ord _).mp h0)
        rw [Nat.cast_sub hle, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul] at hz
        linear_combination -hz
    have hkc_ne : (kC : ZMod p) * (cNat : ZMod p) ≠ 0 :=
      mul_ne_zero (fun h => hkC_not_dvd ((ZMod.natCast_eq_zero_iff kC p).mp h))
        (fun h => hcNat_not_dvd ((ZMod.natCast_eq_zero_iff cNat p).mp h))
    have hmeq_z : (m₁.val : ZMod p) = (m₂.val : ZMod p) := mul_right_cancel₀ hkc_ne hzm
    apply Fin.ext
    have := congrArg ZMod.val hmeq_z
    rwa [ZMod.val_natCast_of_lt m₁.isLt, ZMod.val_natCast_of_lt m₂.isLt] at this
  -- Compute `residue (m₁) = residue (ι (eq1 u₁) ^ geomPowSum p f)` and similarly for `u₂`.
  have hgeom : (p - 1) * geomPowSum p f = p ^ f - 1 := by
    have hp1 : 1 ≤ p := hp.out.one_lt.le
    induction f with
    | zero => simp [geomPowSum]
    | succ n ih =>
      simp only [geomPowSum]
      have hpn : 1 ≤ p ^ n := Nat.one_le_pow n p hp.out.pos
      have hpn1 : 1 ≤ p ^ (n + 1) := Nat.one_le_pow (n + 1) p hp.out.pos
      zify [hp1, hpn, hpn1] at ih ⊢
      rw [pow_succ]; linear_combination ih
  have hres_m : ∀ (u : (WittMod p k 1)ˣ) (αu : (OFlat (p := p))ˣ) (m : Fin p),
      αu.val ^ (p - 1) = ι (eq1 u.val) →
      g₀ • αu.val = (m.val : OFlat (p := p)) * αu.val →
      IsLocalRing.residue (OFlat (p := p)) (ι (eq1 u.val) ^ geomPowSum p f) = (m.val : IsLocalRing.ResidueField (OFlat (p := p))) := by
    intro u αu m hαu_pow hm
    have hres := congrArg (IsLocalRing.residue (OFlat (p := p))) hm
    rw [residue_smul_of_isFrob_pow_oflat hfrobG f, map_mul, map_natCast] at hres
    have hpf : p ^ f = (p - 1) * geomPowSum p f + 1 := by
      rw [hgeom, Nat.sub_add_cancel (Nat.one_le_pow f p hp.out.pos)]
    have hpow_split : (IsLocalRing.residue (OFlat (p := p)) αu.val) ^ (p ^ f) =
        IsLocalRing.residue (OFlat (p := p)) (ι (eq1 u.val) ^ geomPowSum p f) *
          IsLocalRing.residue (OFlat (p := p)) αu.val := by
      rw [hpf, pow_succ, pow_mul, ← map_pow, hαu_pow, map_pow]
    rw [hpow_split] at hres
    have hne0 : IsLocalRing.residue (OFlat (p := p)) αu.val ≠ 0 :=
      (αu.isUnit.map (IsLocalRing.residue (OFlat (p := p)))).ne_zero
    exact mul_right_cancel₀ hne0 hres
  have hnorm_eq : (eq1 u₁.val) ^ geomPowSum p f = (eq1 u₂.val) ^ geomPowSum p f := by
    have hres_eq : IsLocalRing.residue (OFlat (p := p)) (ι ((eq1 u₁.val) ^ geomPowSum p f)) =
        IsLocalRing.residue (OFlat (p := p)) (ι ((eq1 u₂.val) ^ geomPowSum p f)) := by
      rw [map_pow ι, map_pow ι, hres_m u₁ α₁ m₁ hα₁_pow hm₁, hres_m u₂ α₂ m₂ hα₂_pow hm₂, hm_eq]
    exact ((IsLocalRing.residue (OFlat (p := p))).comp ι).injective hres_eq
  -- By cyclicity of `kˣ`, `(u₁ / u₂) ^ geomPowSum p f = 1` implies `∃ c : kˣ, c ^ (p - 1) = u₁ / u₂`.
  let u₁k : kˣ := Units.map eq1.toMonoidHom u₁
  let u₂k : kˣ := Units.map eq1.toMonoidHom u₂
  have hratio_norm : (u₁k * u₂k⁻¹) ^ geomPowSum p f = 1 := by
    apply Units.ext
    have hval : ((u₁k * u₂k⁻¹) ^ geomPowSum p f).val = (eq1 u₁.val * (eq1 u₂.val)⁻¹) ^ geomPowSum p f := by
      simp [u₁k, u₂k]
    rw [hval, mul_pow, inv_pow, hnorm_eq, mul_inv_cancel₀ (pow_ne_zero _ (show eq1 u₂.val ≠ 0 from Units.ne_zero u₂k))]
    rfl
  classical
  obtain ⟨ξ, hξ⟩ := IsCyclic.exists_generator (α := kˣ)
  have hord_ξ : orderOf ξ = p ^ f - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hξ, Nat.card_eq_fintype_card, Fintype.card_units, hcard']
  obtain ⟨a, ha⟩ := Subgroup.mem_zpowers_iff.mp (hξ (u₁k * u₂k⁻¹))
  -- Reduce `a : ℤ` to `aNat : ℕ` mod `p^f - 1`.
  let ord := p ^ f - 1
  have hord_pos : 0 < ord := by
    have : 1 < p ^ f := one_lt_pow₀ hp.out.one_lt (by omega)
    omega
  let aNat : ℕ := (a % (ord : ℤ)).toNat
  have haNat_eq : ξ ^ aNat = u₁k * u₂k⁻¹ := by
    rw [← ha, ← zpow_natCast]
    have hmod : ((aNat : ℤ) - a) % (ord : ℤ) = 0 := by
      have hnn : 0 ≤ a % (ord : ℤ) := Int.emod_nonneg a (by omega)
      have hcast : (aNat : ℤ) = a % (ord : ℤ) := Int.toNat_of_nonneg hnn
      rw [hcast, Int.sub_emod, Int.emod_emod, sub_self, Int.zero_emod]
    rcases Int.dvd_of_emod_eq_zero hmod with ⟨q, hq⟩
    have ha_eq : (aNat : ℤ) = a + (ord : ℤ) * q := by linarith
    have hξord : ξ ^ (ord : ℤ) = 1 := by
      rw [zpow_natCast, show ord = orderOf ξ from hord_ξ.symm, pow_orderOf_eq_one]
    rw [ha_eq, zpow_add, zpow_mul, hξord, one_zpow, mul_one]
  have hdvd_a : p - 1 ∣ aNat := by
    have hpow1 : ξ ^ (aNat * geomPowSum p f) = 1 := by
      rw [pow_mul, haNat_eq, hratio_norm]
    have hdvd_ord : ord ∣ aNat * geomPowSum p f := by
      rw [show ord = orderOf ξ from hord_ξ.symm]; exact orderOf_dvd_of_pow_eq_one hpow1
    have hord_fac : ord = (p - 1) * geomPowSum p f := hgeom.symm
    rw [hord_fac] at hdvd_ord
    have hgeom_pos : 0 < geomPowSum p f := by
      by_contra h0
      have h0' : geomPowSum p f = 0 := by omega
      rw [h0', mul_zero] at hgeom
      omega
    exact (Nat.mul_dvd_mul_iff_right hgeom_pos).mp hdvd_ord
  rcases hdvd_a with ⟨b, hb⟩
  let ck : kˣ := ξ ^ b
  have hck_pow : ck.val ^ (p - 1) = eq1 u₁.val * (eq1 u₂.val)⁻¹ := by
    have h1 : ck ^ (p - 1) = u₁k * u₂k⁻¹ := by
      dsimp only [ck]; rw [← pow_mul, mul_comm, ← hb, haNat_eq]
    have h2 := congrArg Units.val h1
    simpa [u₁k, u₂k] using h2
  have hck_frob : eq1 u₂.val * ck.val ^ p = eq1 u₁.val * ck.val := by
    have hp_eq : p = (p - 1) + 1 := by have := hp.out.two_le; omega
    calc eq1 u₂.val * ck.val ^ p
        = eq1 u₂.val * (ck.val ^ (p - 1) * ck.val) := by rw [← pow_succ, ← hp_eq]
      _ = eq1 u₂.val * ((eq1 u₁.val * (eq1 u₂.val)⁻¹) * ck.val) := by rw [hck_pow]
      _ = eq1 u₁.val * (eq1 u₂.val * (eq1 u₂.val)⁻¹) * ck.val := by ring
      _ = eq1 u₁.val * ck.val := by rw [mul_inv_cancel₀ (show eq1 u₂.val ≠ 0 from Units.ne_zero u₂k), mul_one]
  -- Build explicit FL isomorphism `e : FLModule.Iso M N` given by multiplication by `cW = eq1.symm ck`.
  let cW : (WittMod p k 1)ˣ := Units.map eq1.symm.toMonoidHom ck
  have hcW_frob : u₂.val * WittMod.frob p k 1 cW.val = u₁.val * cW.val := by
    apply eq1.injective
    rw [map_mul, map_mul, WittMod.equivModOne_frob, frobenius_def]
    change eq1 u₂.val * (eq1 (eq1.symm ck.val)) ^ p = eq1 u₁.val * eq1 (eq1.symm ck.val)
    rw [RingEquiv.apply_symm_apply]
    exact hck_frob
  have hcW_inv_frob : u₁.val * WittMod.frob p k 1 cW.inv = u₂.val * cW.inv := by
    have h1 : WittMod.frob p k 1 cW.val * WittMod.frob p k 1 cW.inv = 1 := by
      rw [← map_mul, cW.val_inv, map_one]
    calc u₁.val * WittMod.frob p k 1 cW.inv
        = (u₁.val * (cW.val * cW.inv)) * WittMod.frob p k 1 cW.inv := by rw [cW.val_inv, mul_one]
      _ = (u₁.val * cW.val) * (cW.inv * WittMod.frob p k 1 cW.inv) := by ring
      _ = (u₂.val * WittMod.frob p k 1 cW.val) * (cW.inv * WittMod.frob p k 1 cW.inv) := by rw [hcW_frob]
      _ = u₂.val * cW.inv * (WittMod.frob p k 1 cW.val * WittMod.frob p k 1 cW.inv) := by ring
      _ = u₂.val * cW.inv := by rw [h1, mul_one]
  let e : FLModule.Iso M N :=
    { hom :=
        { toLinearMap := cW.val • LinearMap.id
          map_fil := fun i => by rintro _ ⟨x, hx, rfl⟩; exact Submodule.smul_mem _ _ hx
          comm_divFrob := fun i x => by
            by_cases hi : i ≤ r₁
            · simp only [M, N, FLModule.rankOneUnit, hi, ↓reduceDIte, LinearMap.coe_mk, AddHom.coe_mk,
                LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul, map_mul]
              have hmul : cW.val * (u₁.val * WittMod.frob p k 1 x.1) =
                  u₂.val * (WittMod.frob p k 1 cW.val * WittMod.frob p k 1 x.1) := by
                calc cW.val * (u₁.val * WittMod.frob p k 1 x.1)
                    = (u₁.val * cW.val) * WittMod.frob p k 1 x.1 := by ring
                  _ = (u₂.val * WittMod.frob p k 1 cW.val) * WittMod.frob p k 1 x.1 := by rw [hcW_frob]
                  _ = u₂.val * (WittMod.frob p k 1 cW.val * WittMod.frob p k 1 x.1) := by ring
              simp only [nsmul_eq_mul]
              linear_combination ((p ^ (r₁ - i) : ℕ) : WittMod p k 1) * hmul
            · simp [M, N, FLModule.rankOneUnit, hi] }
      inv :=
        { toLinearMap := cW.inv • LinearMap.id
          map_fil := fun i => by rintro _ ⟨x, hx, rfl⟩; exact Submodule.smul_mem _ _ hx
          comm_divFrob := fun i x => by
            by_cases hi : i ≤ r₁
            · simp only [M, N, FLModule.rankOneUnit, hi, ↓reduceDIte, LinearMap.coe_mk, AddHom.coe_mk,
                LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul, map_mul]
              have hmul : cW.inv * (u₂.val * WittMod.frob p k 1 x.1) =
                  u₁.val * (WittMod.frob p k 1 cW.inv * WittMod.frob p k 1 x.1) := by
                calc cW.inv * (u₂.val * WittMod.frob p k 1 x.1)
                    = (u₂.val * cW.inv) * WittMod.frob p k 1 x.1 := by ring
                  _ = (u₁.val * WittMod.frob p k 1 cW.inv) * WittMod.frob p k 1 x.1 := by rw [hcW_inv_frob]
                  _ = u₁.val * (WittMod.frob p k 1 cW.inv * WittMod.frob p k 1 x.1) := by ring
              simp only [nsmul_eq_mul]
              linear_combination ((p ^ (r₁ - i) : ℕ) : WittMod p k 1) * hmul
            · simp [M, N, FLModule.rankOneUnit, hi] }
      hom_inv := FLModule.Hom.ext fun x => by
        change cW.val * (cW.inv * x) = x
        rw [← mul_assoc, cW.val_inv, one_mul]
      inv_hom := FLModule.Hom.ext fun x => by
        change cW.inv * (cW.val * x) = x
        rw [← mul_assoc, cW.inv_val, one_mul] }
  -- Reduce to `TcrisHom.full_faithful_rankOneUnit_self` via `e`.
  have hself := (TcrisHom.full_faithful_rankOneUnit_self hperf ι r₁ hr₁ u₁ ψ hfix).2
  obtain ⟨v₀, hv₀⟩ := hself (α.comp (TcrisHom.map P e.inv))
  refine ⟨FLModule.Hom.comp e.hom v₀, ?_⟩
  ext t x
  have h1 := congrArg (fun F : TcrisHom M P →+ TcrisHom M P => (F (TcrisHom.map P e.hom t)).toLinearMap x) hv₀
  change (TcrisHom.map P (FLModule.Hom.comp e.hom v₀) t).toLinearMap x = (α t).toLinearMap x
  rw [TcrisHom.map_comp]
  change (TcrisHom.map P v₀ (TcrisHom.map P e.hom t)).toLinearMap x = (α t).toLinearMap x
  rw [h1]
  change (α (TcrisHom.map P e.inv (TcrisHom.map P e.hom t))).toLinearMap x = (α t).toLinearMap x
  rw [← TcrisHom.map_comp, e.hom_inv, TcrisHom.map_id_apply]

/-- **Coset Decomposition of `Gp p` on a Finite Field `k ↪ OFlat`:**
For any finite field `k` with `Fintype.card k = p ^ f` (`0 < f`), any `ι : k →+* OFlat`,
any Frobenius `frobG ∈ Gp p` (`IsFrob (intQpBar p) p frobG`), and any `g : Gp p`,
there exists `j : Fin f` such that `g • ι x = (frobG ^ j.val) • ι x` for all `x : k`. -/
lemma exists_isFrob_pow_eq_on_finite_field
    {k : Type*} [Field k] [CharP k p] [Fintype k]
    {f : ℕ} (hf : 0 < f) (hcard : Fintype.card k = p ^ f)
    (ι : k →+* OFlat (p := p))
    {frobG : Gp p} (hfrobG : IsFrob (intQpBar p) p frobG)
    (g : Gp p) :
    ∃ j : Fin f, ∀ x : k, g • ι x = (frobG ^ j.val) • ι x := by
  classical
  have : Fact p.Prime := ⟨hp.out⟩
  obtain ⟨ξ, hξ⟩ := IsCyclic.exists_generator (α := kˣ)
  -- Consider `P := ∏ j : Fin f, (X - C (ι (ξ.val ^ (p ^ j.val)))) ∈ OFlat[X]`.
  let P : Polynomial (OFlat (p := p)) :=
    ∏ j : Fin f, (Polynomial.X - Polynomial.C (ι (ξ.val ^ (p ^ j.val))))
  -- `P.map (frobenius (OFlat) p) = P`, so every coeff `c` of `P` satisfies `c ^ p = c`,
  -- hence `c = (m.val : OFlat)` for some `m : Fin p`, hence `g • c = c`; therefore `P` is fixed by
  -- mapping along `MulSemiringAction.toRingHom (Gp p) OFlat g`.
  have hP_frob : P.map (frobenius (OFlat (p := p)) p) = P := by
    simp only [P, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      frobenius_def, ← map_pow, ← pow_mul, ← pow_succ]
    let eShift : Fin f ≃ Fin f :=
      { toFun := finNext hf
        invFun := finPrev hf
        left_inv := finPrev_finNext hf
        right_inv := finNext_finPrev hf }
    refine Fintype.prod_equiv eShift _ _ fun j => ?_
    congr 2
    by_cases hlast : j.val + 1 = f
    · have hnext0 : (eShift j).val = 0 := by simp [eShift, finNext, hlast]
      rw [hnext0, pow_zero, pow_one, hlast, ← hcard, FiniteField.pow_card]
    · have hlt : j.val + 1 < f := by omega
      have hnext : (eShift j).val = j.val + 1 := by simp [eShift, finNext, Nat.mod_eq_of_lt hlt]
      rw [hnext]
  have hP_g : P.map (MulSemiringAction.toRingHom (Gp p) (OFlat (p := p)) g) = P := by
    ext n
    rw [Polynomial.coeff_map]
    have hcf : (P.coeff n) ^ p = P.coeff n := by
      have h1 := congrArg (fun Q : Polynomial (OFlat (p := p)) => Q.coeff n) hP_frob
      rw [Polynomial.coeff_map, frobenius_def] at h1
      exact h1
    let K := FractionRing (OFlat (p := p))
    have hpowK : (algebraMap (OFlat (p := p)) K (P.coeff n)) ^ p = algebraMap (OFlat (p := p)) K (P.coeff n) := by
      rw [← map_pow, hcf]
    obtain ⟨m, hm⟩ := eq_natCast_of_pow_prime_eq_self (p := p) _ hpowK
    have hm_oflat : (m.val : OFlat (p := p)) = P.coeff n :=
      IsFractionRing.injective (OFlat (p := p)) K (by simpa using hm)
    rw [← hm_oflat, map_natCast]
  -- Evaluate `P` at `g • ι ξ.val`: since `P.eval (ι ξ.val) = 0`, `P.eval (g • ι ξ.val) = 0`.
  have heval0 : P.eval (ι ξ.val) = 0 := by
    rw [Polynomial.eval_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ (⟨0, hf⟩ : Fin f)) ?_
    simp
  have hgeval0 : P.eval (g • ι ξ.val) = 0 := by
    have h1 := congrArg (MulSemiringAction.toRingHom (Gp p) (OFlat (p := p)) g) heval0
    rw [map_zero, ← Polynomial.eval₂_at_apply, ← Polynomial.eval_map, hP_g] at h1
    exact h1
  rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hgeval0
  obtain ⟨j, _, hj0⟩ := hgeval0
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hj0
  refine ⟨j, fun x => ?_⟩
  rw [isFrob_pow_smul_oflat_of_finite_field ι hfrobG j.val x]
  by_cases hx0 : x = 0
  · subst hx0; simp [zero_pow (pow_ne_zero j.val hp.out.ne_zero)]
  · let xu : kˣ := Units.mk0 x hx0
    obtain ⟨a, ha⟩ := Subgroup.mem_zpowers_iff.mp (hξ xu)
    -- Reduce `a : ℤ` to `aNat : ℕ`.
    let ord := p ^ f - 1
    have hord_ξ : orderOf ξ = ord := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hξ, Nat.card_eq_fintype_card, Fintype.card_units, hcard]
    have hord_pos : 0 < ord := by
      have : 1 < p ^ f := one_lt_pow₀ hp.out.one_lt (by omega)
      omega
    let aNat : ℕ := (a % (ord : ℤ)).toNat
    have haNat : ξ ^ aNat = xu := by
      rw [← ha, ← zpow_natCast]
      have hmod : ((aNat : ℤ) - a) % (ord : ℤ) = 0 := by
        have hnn : 0 ≤ a % (ord : ℤ) := Int.emod_nonneg a (by omega)
        have hcast : (aNat : ℤ) = a % (ord : ℤ) := Int.toNat_of_nonneg hnn
        rw [hcast, Int.sub_emod, Int.emod_emod, sub_self, Int.zero_emod]
      rcases Int.dvd_of_emod_eq_zero hmod with ⟨q, hq⟩
      have ha_eq : (aNat : ℤ) = a + (ord : ℤ) * q := by linarith
      have hξord : ξ ^ (ord : ℤ) = 1 := by
        rw [zpow_natCast, show ord = orderOf ξ from hord_ξ.symm, pow_orderOf_eq_one]
      rw [ha_eq, zpow_add, zpow_mul, hξord, one_zpow, mul_one]
    have hx_eq : x = ξ.val ^ aNat := by
      have := congrArg Units.val haNat
      simpa [xu] using this.symm
    rw [hx_eq, map_pow, smul_pow', hj0, ← map_pow, ← pow_mul, mul_comm, pow_mul]

/-- **Additive Hilbert 90 for Finite Fields (`im (Frob - id) = ker Tr`):**
In a finite field `k` of characteristic `p` with `Fintype.card k = p ^ f` (`0 < f`),
an element `c₀ : k` is of the form `z ^ p - z` iff `∑ j ∈ Finset.range f, c₀ ^ (p ^ j) = 0`. -/
lemma finiteField_mem_range_frob_sub_id_iff_trace_eq_zero
    {k : Type*} [Field k] [CharP k p] [Fintype k]
    {f : ℕ} (hf : 0 < f) (hcard : Fintype.card k = p ^ f) (c₀ : k) :
    (∃ z : k, z ^ p - z = c₀) ↔ ∑ j ∈ Finset.range f, c₀ ^ (p ^ j) = 0 := by
  classical
  have : Fact p.Prime := ⟨hp.out⟩
  let L : k →+ k :=
    { toFun := fun z => z ^ p - z
      map_zero' := by simp [zero_pow hp.out.ne_zero]
      map_add' := fun a b => by rw [add_pow_char]; ring }
  let Tr : k →+ k :=
    { toFun := fun c => ∑ j ∈ Finset.range f, c ^ (p ^ j)
      map_zero' := by
        refine Finset.sum_eq_zero fun j _ => zero_pow (pow_ne_zero j hp.out.ne_zero)
      map_add' := fun a b => by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => add_pow_char_pow a b p j }
  have hle : L.range ≤ Tr.ker := by
    rintro _ ⟨z, rfl⟩
    rw [AddMonoidHom.mem_ker]
    change ∑ j ∈ Finset.range f, (z ^ p - z) ^ (p ^ j) = 0
    have hterm : ∀ j : ℕ, (z ^ p - z) ^ (p ^ j) = z ^ (p ^ (j + 1)) - z ^ (p ^ j) := fun j => by
      rw [sub_pow_char_pow, ← pow_mul, ← _root_.pow_succ']
    calc ∑ j ∈ Finset.range f, (z ^ p - z) ^ (p ^ j)
        = ∑ j ∈ Finset.range f, (z ^ (p ^ (j + 1)) - z ^ (p ^ j)) := Finset.sum_congr rfl fun j _ => hterm j
      _ = z ^ (p ^ f) - z ^ (p ^ 0) := Finset.sum_range_sub (fun j => z ^ (p ^ j)) f
      _ = 0 := by rw [pow_zero, pow_one, ← hcard, FiniteField.pow_card, sub_self]
  -- Bound `card (ker L) ≤ p` via roots of `X ^ p - X`.
  have hkerL_le : Fintype.card L.ker ≤ p := by
    let Q : Polynomial k := Polynomial.X ^ p - Polynomial.X
    have hQ_ne : Q ≠ 0 := by
      intro h0
      have h1 := congrArg (fun R : Polynomial k => R.coeff p) h0
      simp only [Q, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_zero,
        ↓reduceIte] at h1
      have hp1 : 1 ≠ p := hp.out.ne_one.symm
      rw [if_neg hp1, sub_zero] at h1
      exact one_ne_zero h1
    have hQ_deg : Q.natDegree ≤ p :=
      le_trans (Polynomial.natDegree_sub_le _ _) (max_le (Polynomial.natDegree_X_pow_le p) (by
        have := Polynomial.natDegree_X_le (R := k); have := hp.out.two_le; omega))
    have hsub : ∀ x : L.ker, x.1 ∈ Q.roots.toFinset := fun x => by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ_ne, Polynomial.IsRoot.def]
      have hx : x.1 ^ p - x.1 = 0 := AddMonoidHom.mem_ker.mp x.2
      simpa [Q] using hx
    calc Fintype.card L.ker
        ≤ Fintype.card Q.roots.toFinset :=
          Fintype.card_le_of_injective (fun x : L.ker => (⟨x.1, hsub x⟩ : Q.roots.toFinset))
            (fun x y h => Subtype.ext (congrArg (fun z : Q.roots.toFinset => z.1) h))
      _ = Q.roots.toFinset.card := Fintype.card_coe _
      _ ≤ Q.roots.card := Multiset.toFinset_card_le _
      _ ≤ Q.natDegree := Polynomial.card_roots' Q
      _ ≤ p := hQ_deg
  -- Bound `card (ker Tr) ≤ p ^ (f - 1)` via roots of `∑ j ∈ range f, X ^ (p ^ j)`.
  have hkerTr_le : Fintype.card Tr.ker ≤ p ^ (f - 1) := by
    let Q : Polynomial k := ∑ j ∈ Finset.range f, Polynomial.X ^ (p ^ j)
    have hQ_coeff : Q.coeff (p ^ (f - 1)) = 1 := by
      rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single (f - 1)]
      · simp [Polynomial.coeff_X_pow]
      · intro j hj hne
        rw [Finset.mem_range] at hj
        have hlt : j < f - 1 := by omega
        have hpow_ne : p ^ (f - 1) ≠ p ^ j := (_root_.ne_of_lt (Nat.pow_lt_pow_right hp.out.one_lt hlt)).symm
        simp [Polynomial.coeff_X_pow, hpow_ne]
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    have hQ_ne : Q ≠ 0 := fun h0 => one_ne_zero (by rw [← hQ_coeff, h0, Polynomial.coeff_zero])
    have hQ_deg : Q.natDegree ≤ p ^ (f - 1) := by
      refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le _, fun j hj => ?_⟩
      rw [Finset.mem_range] at hj
      exact le_trans (Polynomial.natDegree_X_pow_le _) (Nat.pow_le_pow_right hp.out.pos (by omega))
    have hsub : ∀ x : Tr.ker, x.1 ∈ Q.roots.toFinset := fun x => by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ_ne, Polynomial.IsRoot.def]
      have hx : ∑ j ∈ Finset.range f, x.1 ^ (p ^ j) = 0 := AddMonoidHom.mem_ker.mp x.2
      simpa [Q, Polynomial.eval_finsetSum] using hx
    calc Fintype.card Tr.ker
        ≤ Fintype.card Q.roots.toFinset :=
          Fintype.card_le_of_injective (fun x : Tr.ker => (⟨x.1, hsub x⟩ : Q.roots.toFinset))
            (fun x y h => Subtype.ext (congrArg (fun z : Q.roots.toFinset => z.1) h))
      _ = Q.roots.toFinset.card := Fintype.card_coe _
      _ ≤ Q.roots.card := Multiset.toFinset_card_le _
      _ ≤ Q.natDegree := Polynomial.card_roots' Q
      _ ≤ p ^ (f - 1) := hQ_deg
  -- Compare cardinalities: `p ^ f = card (range L) * card (ker L) ≤ card (ker Tr) * p ≤ p ^ (f - 1) * p = p ^ f`.
  have hprod : Fintype.card L.range * Fintype.card L.ker = p ^ f := by
    have heq := QuotientAddGroup.quotientKerEquivRange L
    have h1 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup L.ker
    have hcard_q : Fintype.card (k ⧸ L.ker) = Fintype.card L.range :=
      Fintype.card_congr heq.toEquiv
    rw [← hcard]
    simpa [Nat.card_eq_fintype_card, hcard_q] using h1.symm
  have hrange_ge : p ^ (f - 1) ≤ Fintype.card L.range := by
    have hpf : p ^ f = p ^ (f - 1) * p := by
      conv_lhs => rw [← Nat.sub_add_cancel hf, pow_succ]
    have h1 : p ^ (f - 1) * p ≤ Fintype.card L.range * p := by
      calc p ^ (f - 1) * p = Fintype.card L.range * Fintype.card L.ker := by rw [hprod, hpf]
        _ ≤ Fintype.card L.range * p := Nat.mul_le_mul_left _ hkerL_le
    exact Nat.le_of_mul_le_mul_right h1 hp.out.pos
  have heq_sub : L.range = Tr.ker := by
    have hfin : Finset.univ.filter (· ∈ L.range) = Finset.univ.filter (· ∈ Tr.ker) := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact hle hx
      · rw [← Fintype.card_subtype, ← Fintype.card_subtype]
        exact le_trans hkerTr_le hrange_ge
    ext x
    have hx := Finset.ext_iff.mp hfin x
    simpa [Finset.mem_filter] using hx
  constructor
  · intro ⟨z, hz⟩
    exact AddMonoidHom.mem_ker.mp (hle ⟨z, hz⟩)
  · intro htr
    have hmem : c₀ ∈ L.range := heq_sub ▸ AddMonoidHom.mem_ker.mpr htr
    exact hmem

set_option maxHeartbeats 2400000 in
/-- **Finite-Field `r = s` `A_cris` Trace Lemma (all primes `p`, via `Acris.p_dvd_of_divFrob_sub_self_mod_p_eq`):**
If `x ∈ Acris.pdFil r` (`r < p - 1`) satisfies `divFrob r x - x ≡ [ι c₀] * tPrim^r (mod p)`
and `g • x ≡ χ(g)^r • x (mod p)` for all `g : Gp p` fixing `ι(k)`, then `Tr_{k/𝔽_p}(c₀) = 0`. -/
theorem Acris.trace_eq_zero_of_divFrob_sub_self_mod_p_eq_finite
    {k : Type*} [Field k] [CharP k p] [Fintype k]
    {f : ℕ} (hf : 0 < f) (hcard : Fintype.card k = p ^ f)
    (ι : k →+* OFlat (p := p))
    {r : ℕ} (hr : r < p - 1) (c₀ : k)
    {x : Acris (p := p)} (hx : x ∈ Acris.pdFil (p := p) r)
    (hfrob : (p : Acris (p := p)) ∣
      Acris.divFrob r (Nat.le_of_lt hr) ⟨x, hx⟩ - x -
        Acris.ofWitt ι (WittVector.teichmuller p c₀) * Acris.tPrim (p := p) ^ r)
    (hgal : ∀ g : Gp p, (∀ a : k, g • ι a = ι a) →
      (p : Acris (p := p)) ∣ Acris.galAct g x - ((cyclotomicGp g : ℤ_[p]) ^ r) • x) :
    ∑ j ∈ Finset.range f, c₀ ^ (p ^ j) = 0 := by
  have : Fact p.Prime := ⟨hp.out⟩
  obtain ⟨frobG, hfrobG_frob⟩ := (isLocalGalois_padic (p := p)).frobenius_spec.1
  have hfrobG : IsFrob (intQpBar p) p frobG := by simpa [Selmer.residueCard_padic] using hfrobG_frob
  -- Trace `c_tr = ∑_{j < f} c₀^(p^j)` is fixed by `frobenius k p`, hence `= (m.val : k)` for some `m : Fin p`.
  set c_tr : k := ∑ j ∈ Finset.range f, c₀ ^ (p ^ j)
  have htr_frob : c_tr ^ p = c_tr := by
    have hpow_sum : c_tr ^ p = ∑ j ∈ Finset.range f, c₀ ^ (p ^ (j + 1)) := by
      change frobenius k p (∑ j ∈ Finset.range f, c₀ ^ (p ^ j)) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [frobenius_def, ← pow_mul, ← pow_succ]
    rw [hpow_sum]
    have hsplit : ∑ j ∈ Finset.range f, c₀ ^ (p ^ (j + 1)) - ∑ j ∈ Finset.range f, c₀ ^ (p ^ j) =
        c₀ ^ (p ^ f) - c₀ ^ (p ^ 0) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_range_sub (fun j => c₀ ^ (p ^ j)) f
    rw [pow_zero, pow_one, ← hcard, FiniteField.pow_card, sub_self] at hsplit
    exact sub_eq_zero.mp hsplit
  obtain ⟨m, hm⟩ := eq_natCast_of_pow_prime_eq_self (p := p) c_tr htr_frob
  -- Define the twisted trace `X := ∑ i : Fin f, (χ(frobG^i)^r)⁻¹ • Acris.galAct (frobG^i) x ∈ Acris.pdFil r`.
  let χInv (i : Fin f) : ℤ_[p] := (((cyclotomicGp (frobG ^ i.val))⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) ^ r
  have hχ_mul : ∀ i : Fin f, χInv i * (cyclotomicGp (frobG ^ i.val) : ℤ_[p]) ^ r = 1 := fun i => by
    dsimp only [χInv]
    rw [← mul_pow]
    have : (((cyclotomicGp (frobG ^ i.val))⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * (cyclotomicGp (frobG ^ i.val) : ℤ_[p]) = 1 := by
      exact Units.inv_val (cyclotomicGp (frobG ^ i.val))
    rw [this, one_pow]
  let term (i : Fin f) : Acris (p := p) := χInv i • Acris.galAct (frobG ^ i.val) x
  have hterm_pd : ∀ i : Fin f, term i ∈ Acris.pdFil (p := p) r := fun i => by
    dsimp only [term]
    rw [Algebra.smul_def]
    exact Ideal.mul_mem_left _ _ (Acris.galAct_mem_pdFil (frobG ^ i.val) r hx)
  let X : Acris (p := p) := ∑ i : Fin f, term i
  have hX_pd : X ∈ Acris.pdFil (p := p) r := Submodule.sum_mem _ fun i _ => hterm_pd i
  -- Step 1: Show `(p : Acris) ∣ divFrob r X - X - (m.val : ℤ_[p]) • tPrim^r`.
  have hX_frob : (p : Acris (p := p)) ∣
      Acris.divFrob r (Nat.le_of_lt hr) ⟨X, hX_pd⟩ - X - (m.val : ℤ_[p]) • Acris.tPrim (p := p) ^ r := by
    have hdiv_X : Acris.divFrob r (Nat.le_of_lt hr) ⟨X, hX_pd⟩ =
        ∑ i : Fin f, χInv i • Acris.galAct (frobG ^ i.val) (Acris.divFrob r (Nat.le_of_lt hr) ⟨x, hx⟩) := by
      have hsub : (⟨X, hX_pd⟩ : Acris.pdFil (p := p) r) = ∑ i : Fin f, ⟨term i, hterm_pd i⟩ := by
        apply Subtype.ext; change (∑ i : Fin f, term i) = (∑ i : Fin f, (⟨term i, hterm_pd i⟩ : Acris.pdFil (p := p) r)).1
        rw [Submodule.coe_sum]
      rw [hsub, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hsub_i : (⟨term i, hterm_pd i⟩ : Acris.pdFil (p := p) r) =
          χInv i • ⟨Acris.galAct (frobG ^ i.val) x, Acris.galAct_mem_pdFil (frobG ^ i.val) r hx⟩ := Subtype.ext rfl
      rw [hsub_i, map_smul, ← Acris.galAct_divFrob (frobG ^ i.val) r (Nat.le_of_lt hr) ⟨x, hx⟩]
    -- Each term satisfies `(p : Acris) ∣ divFrob r (term i) - term i - [ι (c₀^(p^i))] * tPrim^r`.
    have hterm_frob : ∀ i : Fin f, (p : Acris (p := p)) ∣
        χInv i • Acris.galAct (frobG ^ i.val) (Acris.divFrob r (Nat.le_of_lt hr) ⟨x, hx⟩) - term i -
          Acris.ofWitt ι (WittVector.teichmuller p (c₀ ^ (p ^ i.val))) * Acris.tPrim (p := p) ^ r := by
      intro i
      rcases hfrob with ⟨w, hw⟩
      refine ⟨χInv i • Acris.galAct (frobG ^ i.val) w, ?_⟩
      have hact := congrArg (fun a : Acris (p := p) => χInv i • Acris.galAct (frobG ^ i.val) a) hw
      rw [map_sub, map_sub, map_mul, map_mul, map_natCast, Acris.galAct_tPrim_pow r (frobG ^ i.val),
        smul_sub, smul_sub, ← mul_smul_comm, smul_smul, hχ_mul i, one_smul] at hact
      have ht_act : Acris.galAct (frobG ^ i.val) (Acris.ofWitt ι (WittVector.teichmuller p c₀)) =
          Acris.ofWitt ι (WittVector.teichmuller p (c₀ ^ (p ^ i.val))) := by
        change Acris.galAct (frobG ^ i.val) (Acris.ofAinf (WittVector.map ι (WittVector.teichmuller p c₀))) =
          Acris.ofAinf (WittVector.map ι (WittVector.teichmuller p (c₀ ^ (p ^ i.val))))
        rw [Acris.galAct, Acris.act_ofAinf]
        congr 1
        rw [WittVector.map_teichmuller, WittVector.map_teichmuller]
        have h1 : (frobG ^ i.val) • WittVector.teichmuller p (ι c₀) =
            WittVector.teichmuller p ((frobG ^ i.val) • ι c₀) :=
          WittVector.map_teichmuller p (MulSemiringAction.toRingHom (Gp p) (OFlat (p := p)) (frobG ^ i.val)) (ι c₀)
        rw [show ((1, frobG ^ i.val) : FrobGal (p := p)) • WittVector.teichmuller p (ι c₀) =
          (frobG ^ i.val) • WittVector.teichmuller p (ι c₀) from rfl, h1,
          isFrob_pow_smul_oflat_of_finite_field ι hfrobG i.val c₀]
      rw [ht_act] at hact
      have hmul_p : χInv i • ((p : Acris (p := p)) * Acris.galAct (frobG ^ i.val) w) =
          (p : Acris (p := p)) * (χInv i • Acris.galAct (frobG ^ i.val) w) := by
        rw [Algebra.smul_def, Algebra.smul_def]; ring
      rw [hmul_p] at hact
      exact hact
    -- Sum over `i : Fin f`: `(p : Acris) ∣ divFrob r X - X - (∑ i, [ι (c₀^(p^i))]) * tPrim^r`.
    have hsum_dvd : (p : Acris (p := p)) ∣
        Acris.divFrob r (Nat.le_of_lt hr) ⟨X, hX_pd⟩ - X -
          (∑ i : Fin f, Acris.ofWitt ι (WittVector.teichmuller p (c₀ ^ (p ^ i.val)))) * Acris.tPrim (p := p) ^ r := by
      have heq : Acris.divFrob r (Nat.le_of_lt hr) ⟨X, hX_pd⟩ - X -
            (∑ i : Fin f, Acris.ofWitt ι (WittVector.teichmuller p (c₀ ^ (p ^ i.val)))) * Acris.tPrim (p := p) ^ r =
          ∑ i : Fin f, (χInv i • Acris.galAct (frobG ^ i.val) (Acris.divFrob r (Nat.le_of_lt hr) ⟨x, hx⟩) - term i -
            Acris.ofWitt ι (WittVector.teichmuller p (c₀ ^ (p ^ i.val))) * Acris.tPrim (p := p) ^ r) := by
        rw [hdiv_X, Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
      rw [heq]
      exact Finset.dvd_sum fun i _ => hterm_frob i
    -- Show `(p : Acris) ∣ (∑ i : Fin f, [ι (c₀^(p^i))]) - (m.val : Acris)` (same constantCoeff in `Ainf`).
    have hsum_m : (p : Acris (p := p)) ∣
        (∑ i : Fin f, Acris.ofWitt ι (WittVector.teichmuller p (c₀ ^ (p ^ i.val)))) - (m.val : Acris (p := p)) := by
      let wA : Ainf (p := p) :=
        (∑ i : Fin f, WittVector.map ι (WittVector.teichmuller p (c₀ ^ (p ^ i.val)))) - (m.val : Ainf (p := p))
      have hcc0 : wA.coeff 0 = 0 := by
        change WittVector.constantCoeff wA = 0
        simp only [wA, map_sub, map_sum, map_natCast, WittVector.map_teichmuller]
        have h1 : ∀ i : Fin f, WittVector.constantCoeff (WittVector.teichmuller p (ι (c₀ ^ (p ^ i.val)))) =
            ι (c₀ ^ (p ^ i.val)) := fun i => WittVector.teichmuller_coeff_zero p _
        simp only [h1, ← map_sum, Fin.sum_univ_eq_sum_range (fun j => c₀ ^ (p ^ j)) f]
        change ι c_tr - (m.val : OFlat (p := p)) = 0
        rw [← hm, map_natCast, sub_self]
      let w' : Ainf (p := p) := WittVector.mk p (fun n => wA.coeff (n + 1))
      have hwV : WittVector.verschiebung w' = wA := by
        ext n; cases n with
        | zero => rw [WittVector.verschiebung_coeff_zero]; exact hcc0.symm
        | succ n => rw [WittVector.verschiebung_coeff_succ, WittVector.coeff_mk]
      have hperf_OFlat : Function.Surjective (frobenius (OFlat (p := p)) p) := by
        intro z
        haveI : IsAbsIntegrallyClosed (OFlat (p := p)) := OFlat.isAbsIntegrallyClosed
        let Q : Polynomial (OFlat (p := p)) := Polynomial.X ^ p - Polynomial.C z
        have hQm : Q.Monic :=
          (Polynomial.monic_X_pow p).sub_of_left
            (lt_of_le_of_lt Polynomial.degree_C_le (by simp; exact_mod_cast hp.out.pos))
        have hQnd : Q.natDegree = p := by
          refine Polynomial.natDegree_eq_of_degree_eq_some ?_
          rw [Polynomial.degree_sub_eq_left_of_degree_lt]
          · simp
          · exact lt_of_le_of_lt Polynomial.degree_C_le (by simp; exact_mod_cast hp.out.pos)
        obtain ⟨r₀, hr₀⟩ := IsAbsIntegrallyClosed.exists_root Q hQm (by rw [hQnd]; exact hp.out.pos)
        exact ⟨r₀, sub_eq_zero.mp (by simpa [Q, Polynomial.IsRoot.def, frobenius_def] using hr₀)⟩
      obtain ⟨w'', hw''⟩ := WittVector.frobenius_surjective_of_perfect p hperf_OFlat w'
      have hpw : wA = (p : Ainf (p := p)) * w'' := by
        rw [← hwV, ← hw'', WittVector.verschiebung_frobenius, mul_comm]
      refine ⟨Acris.ofAinf w'', ?_⟩
      have h := congrArg (Acris.ofAinf (p := p)) hpw
      change Acris.ofAinf ((∑ i : Fin f, WittVector.map ι (WittVector.teichmuller p (c₀ ^ p ^ i.val))) - (m.val : Ainf (p := p))) =
        Acris.ofAinf ((p : Ainf (p := p)) * w'') at h
      rw [map_sub, map_sum, map_mul, map_natCast, map_natCast] at h
      exact h
    rcases hsum_dvd with ⟨w1, hw1⟩
    rcases hsum_m with ⟨w2, hw2⟩
    refine ⟨w1 + w2 * Acris.tPrim (p := p) ^ r, ?_⟩
    have hsm : (m.val : ℤ_[p]) • Acris.tPrim (p := p) ^ r = (m.val : Acris (p := p)) * Acris.tPrim (p := p) ^ r := by
      rw [Algebra.smul_def, map_natCast]
    rw [hsm]
    linear_combination hw1 + hw2 * Acris.tPrim (p := p) ^ r
  -- Step 2: Show `∀ g : Gp p, (p : Acris) ∣ Acris.galAct g X - χ(g)^r • X`.
  have hX_gal : ∀ g : Gp p, (p : Acris (p := p)) ∣
      Acris.galAct g X - ((cyclotomicGp g : ℤ_[p]) ^ r) • X := by
    intro g
    obtain ⟨j, hj⟩ := exists_isFrob_pow_eq_on_finite_field hf hcard ι hfrobG g
    let ePerm : Fin f ≃ Fin f :=
      { toFun := fun i => ⟨(i.val + j.val) % f, Nat.mod_lt _ hf⟩
        invFun := fun i => ⟨(i.val + (f - j.val)) % f, Nat.mod_lt _ hf⟩
        left_inv := fun i => by
          ext; dsimp only
          have : (i.val + j.val) % f + (f - j.val) ≡ i.val + j.val + (f - j.val) [MOD f] :=
            Nat.ModEq.add_right _ (Nat.mod_modEq _ _)
          rw [Nat.ModEq] at this
          rw [this, show i.val + j.val + (f - j.val) = i.val + f by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt i.isLt]
        right_inv := fun i => by
          ext; dsimp only
          have : (i.val + (f - j.val)) % f + j.val ≡ i.val + (f - j.val) + j.val [MOD f] :=
            Nat.ModEq.add_right _ (Nat.mod_modEq _ _)
          rw [Nat.ModEq] at this
          rw [this, show i.val + (f - j.val) + j.val = i.val + f by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt i.isLt] }
    have hreidx : ((cyclotomicGp g : ℤ_[p]) ^ r) • X =
        ∑ i : Fin f, ((cyclotomicGp g : ℤ_[p]) ^ r) • term (ePerm i) := by
      dsimp only [X]
      rw [Finset.smul_sum, ← Equiv.sum_comp ePerm]
    have hact_X : Acris.galAct g X = ∑ i : Fin f, Acris.galAct g (term i) := map_sum _ _ _
    rw [hact_X, hreidx, ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun i _ => ?_
    let h : Gp p := (frobG ^ (ePerm i).val)⁻¹ * (g * frobG ^ i.val)
    have hh_fix : ∀ a : k, h • ι a = ι a := fun a => by
      have h1 : (g * frobG ^ i.val) • ι a = (frobG ^ (ePerm i).val) • ι a := by
        rw [mul_smul, isFrob_pow_smul_oflat_of_finite_field ι hfrobG i.val a,
          hj _, isFrob_pow_smul_oflat_of_finite_field ι hfrobG j.val _,
          isFrob_pow_smul_oflat_of_finite_field ι hfrobG (ePerm i).val a, ← pow_mul, ← pow_add]
        -- `a ^ (p ^ (i + j)) = a ^ (p ^ ((i + j) % f))` since `a ^ (p ^ f) = a`.
        have hpow_mod : ∀ n : ℕ, a ^ (p ^ n) = a ^ (p ^ (n % f)) := by
          intro n
          have hdiv : n = f * (n / f) + n % f := (Nat.div_add_mod n f).symm
          have hstep : ∀ q : ℕ, a ^ (p ^ (f * q)) = a := fun q => by
            induction q with
            | zero => simp
            | succ q ih =>
              rw [Nat.mul_succ, pow_add, pow_mul, ih, ← hcard, FiniteField.pow_card]
          conv_lhs => rw [hdiv, pow_add, pow_mul, hstep (n / f)]
        have he : (ePerm i).val = (i.val + j.val) % f := rfl
        rw [he, hpow_mod (i.val + j.val)]
      dsimp only [h]
      rw [mul_smul, h1, inv_smul_smul]
    rcases hgal h hh_fix with ⟨wh, hwh⟩
    have hcoeff : χInv i * (cyclotomicGp h : ℤ_[p]) ^ r = (cyclotomicGp g : ℤ_[p]) ^ r * χInv (ePerm i) := by
      have hgh : g * frobG ^ i.val = frobG ^ (ePerm i).val * h := by
        dsimp only [h]; group
      have hcyc := congrArg (fun u : Gp p => (cyclotomicGp u : ℤ_[p]) ^ r) hgh
      simp only [map_mul, Units.val_mul, mul_pow] at hcyc
      calc χInv i * (cyclotomicGp h : ℤ_[p]) ^ r
          = χInv i * ((cyclotomicGp (frobG ^ (ePerm i).val) : ℤ_[p]) ^ r * χInv (ePerm i)) *
              (cyclotomicGp h : ℤ_[p]) ^ r := by rw [mul_comm _ (χInv (ePerm i)), hχ_mul (ePerm i), mul_one]
        _ = χInv i * ((cyclotomicGp (frobG ^ (ePerm i).val) : ℤ_[p]) ^ r * (cyclotomicGp h : ℤ_[p]) ^ r) *
              χInv (ePerm i) := by ring
        _ = χInv i * ((cyclotomicGp g : ℤ_[p]) ^ r * (cyclotomicGp (frobG ^ i.val) : ℤ_[p]) ^ r) *
              χInv (ePerm i) := by rw [← hcyc]
        _ = (cyclotomicGp g : ℤ_[p]) ^ r * (χInv i * (cyclotomicGp (frobG ^ i.val) : ℤ_[p]) ^ r) *
              χInv (ePerm i) := by ring
        _ = (cyclotomicGp g : ℤ_[p]) ^ r * χInv (ePerm i) := by rw [hχ_mul i, mul_one]
    have hact_eq : Acris.galAct g (term i) =
        χInv i • Acris.galAct (frobG ^ (ePerm i).val) (Acris.galAct h x) := by
      dsimp only [term]
      rw [map_smul]
      congr 1
      have hgh : g * frobG ^ i.val = frobG ^ (ePerm i).val * h := by dsimp only [h]; group
      have h1 : Acris.galAct g (Acris.galAct (frobG ^ i.val) x) =
          Acris.act ((1, g) * (1, frobG ^ i.val)) x := by
        rw [Acris.act_mul]; rfl
      have h2 : Acris.galAct (frobG ^ (ePerm i).val) (Acris.galAct h x) =
          Acris.act ((1, frobG ^ (ePerm i).val) * (1, h)) x := by
        rw [Acris.act_mul]; rfl
      have hpair : ((1, g) : FrobGal (p := p)) * (1, frobG ^ i.val) =
          (1, frobG ^ (ePerm i).val) * (1, h) := by
        ext <;> simp [hgh]
      rw [h1, h2, hpair]
    refine ⟨χInv i • Acris.galAct (frobG ^ (ePerm i).val) wh, ?_⟩
    rw [hact_eq]
    have hwh' := congrArg (fun a : Acris (p := p) => χInv i • Acris.galAct (frobG ^ (ePerm i).val) a) hwh
    rw [map_sub, map_smul, smul_sub, smul_smul, hcoeff, map_mul, map_natCast] at hwh'
    have hmul_p : χInv i • ((p : Acris (p := p)) * Acris.galAct (frobG ^ (ePerm i).val) wh) =
        (p : Acris (p := p)) * (χInv i • Acris.galAct (frobG ^ (ePerm i).val) wh) := by
      rw [Algebra.smul_def, Algebra.smul_def]; ring
    rw [hmul_p] at hwh'
    have hrhs : ((cyclotomicGp g : ℤ_[p]) ^ r) • term (ePerm i) =
        ((cyclotomicGp g : ℤ_[p]) ^ r * χInv (ePerm i)) • Acris.galAct (frobG ^ (ePerm i).val) x := by
      dsimp only [term]; rw [smul_smul]
    rw [hrhs]
    exact hwh'
  -- Step 3: Apply `Acris.p_dvd_of_divFrob_sub_self_mod_p_eq` to conclude `p ∣ m.val`, hence `c_tr = 0`.
  have hp_dvd_m : (p : ℤ_[p]) ∣ (m.val : ℤ_[p]) :=
    Acris.p_dvd_of_divFrob_sub_self_mod_p_eq hr hX_pd hX_frob hX_gal
  rcases hp_dvd_m with ⟨q, hq⟩
  have h0 : PadicInt.toZModPow (p := p) 1 (m.val : ℤ_[p]) = 0 := by
    have hp0 : (p : ZMod (p ^ 1)) = 0 := by rw [pow_one]; exact ZMod.natCast_self p
    rw [hq, map_mul, map_natCast, hp0, zero_mul]
  rw [map_natCast] at h0
  have hdvd : p ∣ m.val := by simpa [pow_one] using (ZMod.natCast_eq_zero_iff m.val (p ^ 1)).mp h0
  have hm0 : m.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd m.isLt
  rw [← hm, hm0, Nat.cast_zero]

set_option maxHeartbeats 2400000 in
/-- Helper: if `e₀ ∈ E.fil r` lifts `1 ∈ rankOneUnit r u` and satisfies `E.divFrob r ⟨e₀, _⟩ = u • e₀`,
then `S : StrictShortExact A E (rankOneUnit r u)` splits in `FLModule`. -/
private lemma rankOneUnit_splitOfFixed
    {R : Type*} [CommRing R] {σ : R →+* R} {q : ℕ}
    {A E : FLModule R σ q} {r : ℕ} (hr : r < q - 1) (u : Rˣ)
    (S : FLModule.StrictShortExact A E (FLModule.rankOneUnit R σ q r hr u))
    (e₀ : E.Carrier) (he₀_fil : e₀ ∈ E.fil r) (he₀_π : S.π.toLinearMap e₀ = 1)
    (he₀_fix : E.divFrob r ⟨e₀, he₀_fil⟩ = u.val • e₀) :
    ∃ s : FLModule.Hom (FLModule.rankOneUnit R σ q r hr u) E,
      S.π.comp s = FLModule.Hom.id (FLModule.rankOneUnit R σ q r hr u) := by
  let B := FLModule.rankOneUnit R σ q r hr u
  refine ⟨{
    toLinearMap :=
      { toFun := fun c => c • e₀
        map_add' := fun c₁ c₂ => add_smul c₁ c₂ e₀
        map_smul' := fun r' c => by simp [smul_eq_mul, mul_smul] }
    map_fil := fun j => by
      rintro _ ⟨c, hc, rfl⟩
      by_cases hj : j ≤ r
      · exact Submodule.smul_mem _ c (E.fil_antitone hj he₀_fil)
      · have hc0 : c = 0 := by
          have : c ∈ (⊥ : Submodule R R) := by simpa [B, FLModule.rankOneUnit, hj] using hc
          exact (Submodule.mem_bot _).mp this
        change c • e₀ ∈ E.fil j
        rw [hc0, zero_smul]; exact Submodule.zero_mem _
    comm_divFrob := fun j c => by
      by_cases hj : j ≤ r
      · have hE_eq : E.divFrob j ⟨c.1 • e₀, Submodule.smul_mem _ c.1 (E.fil_antitone hj he₀_fil)⟩ =
            σ c.1 • E.divFrob j ⟨e₀, E.fil_antitone hj he₀_fil⟩ := by
          have hsub' : (⟨c.1 • e₀, Submodule.smul_mem _ c.1 (E.fil_antitone hj he₀_fil)⟩ : E.fil j) =
              c.1 • ⟨e₀, E.fil_antitone hj he₀_fil⟩ := Subtype.ext rfl
          rw [hsub', map_smulₛₗ]
        have hE_p : E.divFrob j ⟨e₀, E.fil_antitone hj he₀_fil⟩ =
            q ^ (r - j) • E.divFrob r ⟨e₀, he₀_fil⟩ := by
          have hrec : ∀ (n : ℕ) (hjn : j + n ≤ r),
              E.divFrob j ⟨e₀, E.fil_antitone hj he₀_fil⟩ =
                q ^ n • E.divFrob (j + n) ⟨e₀, E.fil_antitone hjn he₀_fil⟩ := by
            intro n
            induction n with
            | zero => intro _; exact (one_nsmul _).symm
            | succ n ih =>
              intro hjn
              have hsucc := E.divFrob_succ (j + n) ⟨e₀, E.fil_antitone hjn he₀_fil⟩
              rw [ih (by omega), hsucc, ← mul_nsmul', ← pow_succ]; rfl
          have h1 := hrec (r - j) (by omega)
          have h2 : ∀ (m : ℕ) (hm : m ≤ r) (heq : m = r),
              E.divFrob m ⟨e₀, E.fil_antitone hm he₀_fil⟩ = E.divFrob r ⟨e₀, he₀_fil⟩ := by
            intro m hm heq; subst heq; rfl
          rw [h1, h2 (j + (r - j)) (by omega) (Nat.add_sub_of_le hj)]
        change (B.divFrob j c) • e₀ = E.divFrob j ⟨c.1 • e₀, _⟩
        rw [hE_eq, hE_p, he₀_fix]
        simp only [B, FLModule.rankOneUnit, hj, ↓reduceDIte, LinearMap.coe_mk, AddHom.coe_mk]
        rw [smul_comm (σ c.1) (q ^ (r - j)), smul_smul, ← smul_assoc, mul_comm (σ c.1) u.val]
      · have hc0 : c.1 = 0 := by
          have : c.1 ∈ (⊥ : Submodule R R) := by simpa [B, FLModule.rankOneUnit, hj] using c.2
          exact (Submodule.mem_bot _).mp this
        have hB : B.divFrob j c = 0 := by simp [B, FLModule.rankOneUnit, hj]
        have hsub0 : (⟨c.1 • e₀, by
            change c.1 • e₀ ∈ E.fil j; rw [hc0, zero_smul]; exact Submodule.zero_mem _⟩ : E.fil j) = 0 :=
          Subtype.ext (by change c.1 • e₀ = 0; rw [hc0, zero_smul])
        calc (B.divFrob j c) • e₀
            = (0 : R) • e₀ := by rw [hB]
          _ = 0 := zero_smul _ _
          _ = E.divFrob j 0 := (map_zero _).symm
          _ = E.divFrob j ⟨c.1 • e₀, _⟩ := congrArg (E.divFrob j) hsub0.symm
  }, FLModule.Hom.ext fun c => by
    change S.π.toLinearMap (c • e₀) = c
    rw [map_smul, he₀_π, smul_eq_mul, mul_one]⟩

set_option maxHeartbeats 2400000 in
/-- **Equal-Weight Self `UnramExt1Injective` for `FLModule.rankOneUnit` over any Finite Field `k`
(all primes `p`, all `r < p - 1`, all units `u`):** -/
theorem TcrisHom.unram_ext1Injective_rankOneUnit_self_finite
    {k : Type*} [Field k] [CharP k p] [Fintype k]
    (ι : k →+* OFlat (p := p))
    {Γ : Type*} [Group Γ] (ψ : Γ →* Gp p)
    (hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x)
    (hψ_K0 : ∀ g : Gp p, (∀ x : k, g • ι x = ι x) → g ∈ Set.range ψ)
    {r : ℕ} (hr : r < p - 1)
    (u₂ : (@WittMod p ⟨hp.out⟩ k _ 1)ˣ) :
    letI : Fact p.Prime := ⟨hp.out⟩
    let P := AcrisModUnramTarget (p := p) ι 1 ψ hfix
    TcrisHom.UnramExt1Injective P
      (FLModule.rankOneUnit (WittMod p k 1) (WittMod.frob p k 1) p r hr u₂)
      (FLModule.rankOneUnit (WittMod p k 1) (WittMod.frob p k 1) p r hr u₂) := by
  classical
  have : Fact p.Prime := ⟨hp.out⟩
  let hperf : Function.Surjective (frobenius k p) := Finite.surjective_of_injective (frobenius_inj k p)
  let eq1 : WittMod p k 1 ≃+* k := WittMod.equivModOne p hperf
  let P := AcrisModUnramTarget (p := p) ι 1 ψ hfix
  let A₂ := FLModule.rankOneUnit (WittMod p k 1) (WittMod.frob p k 1) p r hr u₂
  dsimp only
  refine fun E S ⟨τ, hτ_gal, hτ_sec⟩ => by
      have hA₂_dev : FLModule.HasCyclicSimpleDevissage (p := p) hperf A₂ :=
        FLModule.HasCyclicSimpleDevissage.rankOneUnit A₂ r hr u₂
          ⟨FLModule.Hom.id A₂, FLModule.Hom.id A₂, FLModule.Hom.ext (fun _ => rfl), FLModule.Hom.ext (fun _ => rfl)⟩
      obtain ⟨_, hSE_exact, hSE_surj⟩ :=
        TcrisHom.shortExact_unram_of_cyclicSimpleDevissage (p := p) hperf ι ψ hfix S hA₂_dev
      have hkill : ∀ h : TcrisHom E P, TcrisHom.map P S.ι h = 0 → τ h = 0 → h = 0 := by
        intro h hι hτ
        obtain ⟨f', rfl⟩ := (hSE_exact h).mp hι
        have hf0 : f' = 0 := by rw [← hτ_sec f', hτ]
        rw [hf0, map_zero]
      obtain ⟨α, hα_pow, _, _⟩ :=
        TcrisHom.exists_linearEquiv_rankOneUnit_zpModOne (p := p) hperf ι r hr u₂ ψ hfix
      let tαA : Acris (p := p) := Acris.ofAinf (WittVector.teichmuller p α.val)
      let tαInvA : Acris (p := p) := Acris.ofAinf (WittVector.teichmuller p α.inv)
      have htα_inv : tαA * tαInvA = 1 := by simp only [tαA, tαInvA, ← map_mul, α.val_inv, map_one]
      let u₀ : kˣ := Units.map eq1.toMonoidHom u₂
      have hα_frob : α.val ^ p = ι u₀.val * α.val := by
        have hp_eq : p = (p - 1) + 1 := by have := hp.out.two_le; omega
        calc α.val ^ p = α.val ^ ((p - 1) + 1) := congrArg (α.val ^ ·) hp_eq
          _ = α.val ^ (p - 1) * α.val := pow_succ _ _
          _ = ι u₀.val * α.val := by rw [hα_pow]; rfl
      have htα_frob : Acris.frob tαA = Acris.ofWitt ι (WittVector.teichmuller p u₀.val) * tαA := by
        rw [Acris.frob, Acris.act_ofAinf]
        change Acris.ofAinf (frobEnd (WittVector.teichmuller p α.val)) =
          Acris.ofAinf (WittVector.map ι (WittVector.teichmuller p u₀.val)) *
            Acris.ofAinf (WittVector.teichmuller p α.val)
        rw [← map_mul]; congr 1
        rw [frobEnd_eq_frobenius, WittVector.map_teichmuller]
        ext m; by_cases hm : m = 0
        · subst hm
          rw [WittVector.coeff_frobenius_charP, WittVector.teichmuller_coeff_zero,
            WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero, WittVector.teichmuller_coeff_zero]
          exact hα_frob
        · have htmul : WittVector.teichmuller p (ι u₀.val) * WittVector.teichmuller p α.val =
              WittVector.teichmuller p (ι u₀.val * α.val) :=
            (map_mul (WittVector.teichmuller p) (ι u₀.val) α.val).symm
          rw [htmul, WittVector.coeff_frobenius_charP, WittVector.teichmuller_coeff_pos p α.val m (by omega),
            zero_pow hp.out.ne_zero, WittVector.teichmuller_coeff_pos p _ m (by omega)]
      have hu_mk : AcrisMod.ofWittMod (p := p) ι 1 u₂.val =
          AcrisMod.mk 1 (Acris.ofWitt ι (WittVector.teichmuller p u₀.val)) := by
        have heq : u₂.val = WittMod.mk p k 1 (WittVector.teichmuller p u₀.val) := by
          apply eq1.injective; rw [WittMod.equivModOne_mk, WittVector.teichmuller_coeff_zero]; rfl
        rw [heq, AcrisMod.ofWittMod_mk]
      have htαInv_frob : Acris.frob tαInvA * Acris.ofWitt ι (WittVector.teichmuller p u₀.val) = tαInvA := by
        have h1 := congrArg (Acris.frob (p := p)) htα_inv
        rw [map_mul, map_one, htα_frob] at h1
        have h2 : (Acris.frob tαInvA * Acris.ofWitt ι (WittVector.teichmuller p u₀.val)) * tαA = 1 := by
          linear_combination h1
        calc Acris.frob tαInvA * Acris.ofWitt ι (WittVector.teichmuller p u₀.val)
            = (Acris.frob tαInvA * Acris.ofWitt ι (WittVector.teichmuller p u₀.val)) * (tαA * tαInvA) := by
                rw [htα_inv, mul_one]
          _ = ((Acris.frob tαInvA * Acris.ofWitt ι (WittVector.teichmuller p u₀.val)) * tαA) * tαInvA := by ring
          _ = tαInvA := by rw [h2, one_mul]
      let xgen : AcrisMod (p := p) 1 := AcrisMod.mk 1 (tαA * Acris.tPrim (p := p) ^ r)
      have hgen_fil : xgen ∈ P.fil r := by
        change xgen ∈ AcrisMod.fil (p := p) 1 r
        exact Ideal.mem_map_of_mem _ (Ideal.mul_mem_left _ _ (Acris.tPrim_pow_mem_pdFil r))
      have hgen_fix : P.divFrob r (Nat.le_of_lt hr) ⟨xgen, hgen_fil⟩ =
          @HSMul.hSMul (WittMod p k 1) P.Carrier P.Carrier instHSMul u₂.val xgen := by
        change AcrisMod.divFrob 1 r (Nat.le_of_lt hr) ⟨xgen, hgen_fil⟩ =
          AcrisMod.ofWittMod (p := p) ι 1 u₂.val * xgen
        have hsub : (⟨xgen, hgen_fil⟩ : (AcrisMod.fil (p := p) 1 r).restrictScalars ℤ_[p]) =
            ⟨AcrisMod.mk 1 (Acris.tPrim (p := p) ^ r * tαA),
              Ideal.mem_map_of_mem (AcrisMod.mk (p := p) 1).toRingHom (Ideal.mul_mem_right _ _ (Acris.tPrim_pow_mem_pdFil r))⟩ :=
          Subtype.ext (congrArg (AcrisMod.mk 1) (mul_comm _ _))
        rw [hsub, AcrisMod.divFrob_mk 1 r (Nat.le_of_lt hr) ⟨Acris.tPrim (p := p) ^ r * tαA, Ideal.mul_mem_right _ _ (Acris.tPrim_pow_mem_pdFil r)⟩,
          Acris.divFrob_mul_right r (Nat.le_of_lt hr) ⟨Acris.tPrim (p := p) ^ r, Acris.tPrim_pow_mem_pdFil r⟩ tαA,
          Acris.divFrob_tPrim_pow r (Nat.le_of_lt hr), htα_frob, hu_mk]
        change AcrisMod.mk 1 (Acris.tPrim (p := p) ^ r * (Acris.ofWitt ι (WittVector.teichmuller p u₀.val) * tαA)) =
          AcrisMod.mk 1 (Acris.ofWitt ι (WittVector.teichmuller p u₀.val)) *
            AcrisMod.mk 1 (tαA * Acris.tPrim (p := p) ^ r)
        rw [← map_mul]; congr 1; ring
      let genA : TcrisHom A₂ P := (TcrisHom.equivRankOneUnit P r hr u₂).symm ⟨⟨xgen, hgen_fil⟩, hgen_fix⟩
      have hgenA_one : (genA.toLinearMap 1 : AcrisMod (p := p) 1) = xgen := by
        change AcrisMod.ofWittMod (p := p) ι 1 (1 : WittMod p k 1) * xgen = xgen
        rw [map_one, one_mul]
      obtain ⟨f₀, hf₀⟩ := hSE_surj genA
      let fMap : TcrisHom E P := f₀ - TcrisHom.map P S.π (τ f₀)
      have hf_ι : TcrisHom.map P S.ι fMap = genA := by
        change TcrisHom.map P S.ι (f₀ - TcrisHom.map P S.π (τ f₀)) = genA
        rw [map_sub, hf₀, (hSE_exact _).mpr ⟨τ f₀, rfl⟩, sub_zero]
      have hf_τ : τ fMap = 0 := by
        change τ (f₀ - TcrisHom.map P S.π (τ f₀)) = 0; rw [map_sub, hτ_sec, sub_self]
      -- Pick filtered lift `e₀ ∈ E.fil r` of `1 ∈ A₂.fil r`, get `a₀` with `E.divFrob r e₀ - u₂ • e₀ = S.ι a₀`.
      have h1_mem : (1 : WittMod p k 1) ∈ Submodule.map S.π.toLinearMap (E.fil r) := by
        rw [S.strict_π r]; simp [A₂, FLModule.rankOneUnit]
      rcases h1_mem with ⟨e₀, he₀_fil, he₀_π⟩
      have hdiff_ker : E.divFrob r ⟨e₀, he₀_fil⟩ - u₂.val • e₀ ∈ LinearMap.ker S.π.toLinearMap := by
        rw [LinearMap.mem_ker, map_sub, map_smul, S.π.comm_divFrob r ⟨e₀, he₀_fil⟩]
        have hsub : (⟨S.π.toLinearMap e₀, S.π.map_fil r ⟨e₀, he₀_fil, rfl⟩⟩ : A₂.fil r) =
            ⟨(1 : WittMod p k 1), by simp [A₂, FLModule.rankOneUnit]⟩ := Subtype.ext he₀_π
        rw [hsub, he₀_π]; simp [A₂, FLModule.rankOneUnit]
      rw [← S.exact] at hdiff_ker
      rcases hdiff_ker with ⟨a₀, ha₀⟩
      let c₀ : k := eq1 (u₂.inv * a₀)
      let fe₀ : AcrisMod (p := p) 1 := fMap.toLinearMap e₀
      have hfe₀_fil : fe₀ ∈ AcrisMod.fil (p := p) 1 r := fMap.map_fil r (Nat.le_of_lt hr) ⟨e₀, he₀_fil, rfl⟩
      let y : AcrisMod (p := p) 1 := AcrisMod.mk 1 tαInvA * fe₀
      have hy_fil : y ∈ AcrisMod.fil (p := p) 1 r := Ideal.mul_mem_left _ _ hfe₀_fil
      obtain ⟨x, hx_pd, hx_mk⟩ := (AcrisMod.mem_fil_iff 1 r y).mp hy_fil
      -- Frobenius congruence on `x`: `(p : Acris) ∣ divFrob r x - x - [ι c₀] * tPrim^r`.
      have hfrob_x : (p : Acris (p := p)) ∣
          Acris.divFrob r (Nat.le_of_lt hr) ⟨x, hx_pd⟩ - x -
            Acris.ofWitt ι (WittVector.teichmuller p c₀) * Acris.tPrim (p := p) ^ r := by
        have hdiv_tαInv : AcrisMod.divFrob 1 r (Nat.le_of_lt hr) ⟨y, hy_fil⟩ =
            AcrisMod.mk 1 (Acris.frob tαInvA) * AcrisMod.divFrob 1 r (Nat.le_of_lt hr) ⟨fe₀, hfe₀_fil⟩ := by
          obtain ⟨a, ha, hax⟩ := (AcrisMod.mem_fil_iff 1 r fe₀).mp hfe₀_fil
          have hL : (⟨y, hy_fil⟩ : (AcrisMod.fil (p := p) 1 r).restrictScalars ℤ_[p]) =
              ⟨AcrisMod.mk 1 (a * tαInvA), Ideal.mem_map_of_mem (AcrisMod.mk (p := p) 1).toRingHom (Ideal.mul_mem_right _ _ ha)⟩ :=
            Subtype.ext (by change AcrisMod.mk 1 tαInvA * fe₀ = AcrisMod.mk 1 (a * tαInvA); rw [← hax, mul_comm, map_mul])
          have hR : (⟨fe₀, hfe₀_fil⟩ : (AcrisMod.fil (p := p) 1 r).restrictScalars ℤ_[p]) =
              ⟨AcrisMod.mk 1 a, Ideal.mem_map_of_mem (AcrisMod.mk (p := p) 1).toRingHom ha⟩ := Subtype.ext hax.symm
          rw [(congrArg (AcrisMod.divFrob 1 r (Nat.le_of_lt hr)) hL).trans
                (AcrisMod.divFrob_mk 1 r (Nat.le_of_lt hr) ⟨a * tαInvA, Ideal.mul_mem_right _ _ ha⟩),
              (congrArg (AcrisMod.divFrob 1 r (Nat.le_of_lt hr)) hR).trans
                (AcrisMod.divFrob_mk 1 r (Nat.le_of_lt hr) ⟨a, ha⟩),
              Acris.divFrob_mul_right r (Nat.le_of_lt hr) ⟨a, ha⟩ tαInvA, map_mul, mul_comm]
        have hdiv_f : AcrisMod.divFrob 1 r (Nat.le_of_lt hr) ⟨fe₀, hfe₀_fil⟩ =
            AcrisMod.ofWittMod (p := p) ι 1 u₂.val * fe₀ + AcrisMod.ofWittMod (p := p) ι 1 a₀ * xgen := by
          have hc : AcrisMod.divFrob 1 r (Nat.le_of_lt hr) ⟨fe₀, hfe₀_fil⟩ = fMap.toLinearMap (E.divFrob r ⟨e₀, he₀_fil⟩) :=
            (fMap.comm_divFrob r (Nat.le_of_lt hr) ⟨e₀, he₀_fil⟩).symm
          have he : E.divFrob r ⟨e₀, he₀_fil⟩ = u₂.val • e₀ + S.ι.toLinearMap a₀ := by rw [ha₀]; abel
          rw [hc, he, map_add, map_smul]
          have hfa : fMap.toLinearMap (S.ι.toLinearMap a₀) = genA.toLinearMap a₀ :=
            congrArg (fun t : TcrisHom A₂ P => t.toLinearMap a₀) hf_ι
          rw [hfa]
          have hgen_a : (genA.toLinearMap a₀ : AcrisMod (p := p) 1) = AcrisMod.ofWittMod (p := p) ι 1 a₀ * xgen := by
            have h1 := map_smul genA.toLinearMap a₀ (1 : WittMod p k 1)
            rw [smul_eq_mul, mul_one] at h1
            exact h1.trans (congrArg (AcrisMod.ofWittMod (p := p) ι 1 a₀ * ·) hgenA_one)
          rw [hgen_a]; rfl
        have hmk_eq : AcrisMod.divFrob 1 r (Nat.le_of_lt hr) ⟨y, hy_fil⟩ - y =
            AcrisMod.mk 1 (Acris.ofWitt ι (WittVector.teichmuller p c₀) * Acris.tPrim (p := p) ^ r) := by
          rw [hdiv_tαInv, hdiv_f, mul_add, hu_mk]
          have hterm1 : AcrisMod.mk 1 (Acris.frob tαInvA) *
              (AcrisMod.mk 1 (Acris.ofWitt ι (WittVector.teichmuller p u₀.val)) * fe₀) = y := by
            rw [← mul_assoc, ← map_mul, htαInv_frob]
          rw [hterm1, add_sub_cancel_left]
          have huInv_mk : AcrisMod.ofWittMod (p := p) ι 1 u₂.inv *
              AcrisMod.mk 1 (Acris.ofWitt ι (WittVector.teichmuller p u₀.val)) = 1 := by
            rw [← hu_mk, ← map_mul, u₂.inv_val, map_one]
          have hfrob_inv : AcrisMod.mk (p := p) 1 (Acris.frob tαInvA) =
              AcrisMod.mk 1 tαInvA * AcrisMod.ofWittMod (p := p) ι 1 u₂.inv := by
            have h1 : AcrisMod.mk 1 (Acris.ofWitt ι (WittVector.teichmuller p u₀.val)) *
                AcrisMod.ofWittMod (p := p) ι 1 u₂.inv = 1 := by rw [mul_comm, huInv_mk]
            calc AcrisMod.mk (p := p) 1 (Acris.frob tαInvA)
                = AcrisMod.mk 1 (Acris.frob tαInvA) *
                    (AcrisMod.mk 1 (Acris.ofWitt ι (WittVector.teichmuller p u₀.val)) *
                      AcrisMod.ofWittMod (p := p) ι 1 u₂.inv) := by rw [h1, mul_one]
              _ = (AcrisMod.mk 1 (Acris.frob tαInvA) *
                    AcrisMod.mk 1 (Acris.ofWitt ι (WittVector.teichmuller p u₀.val))) *
                    AcrisMod.ofWittMod (p := p) ι 1 u₂.inv := by ring
              _ = AcrisMod.mk 1 tαInvA * AcrisMod.ofWittMod (p := p) ι 1 u₂.inv := by rw [← map_mul, htαInv_frob]
          rw [hfrob_inv]
          have hc₀_mk : AcrisMod.ofWittMod (p := p) ι 1 (u₂.inv * a₀) =
              AcrisMod.mk 1 (Acris.ofWitt ι (WittVector.teichmuller p c₀)) := by
            have h1 : u₂.inv * a₀ = WittMod.mk p k 1 (WittVector.teichmuller p c₀) := by
              apply eq1.injective; rw [WittMod.equivModOne_mk, WittVector.teichmuller_coeff_zero]
            rw [h1, AcrisMod.ofWittMod_mk]
          have hprod : AcrisMod.mk (p := p) 1 tαInvA * AcrisMod.mk 1 tαA = 1 := by
            rw [← map_mul, mul_comm tαInvA tαA, htα_inv, map_one]
          have hxgen_eq : xgen = AcrisMod.mk 1 tαA * AcrisMod.mk 1 (Acris.tPrim (p := p) ^ r) :=
            map_mul (AcrisMod.mk (p := p) 1) tαA (Acris.tPrim (p := p) ^ r)
          rw [hxgen_eq, map_mul (AcrisMod.mk (p := p) 1)]
          calc (AcrisMod.mk 1 tαInvA * AcrisMod.ofWittMod (p := p) ι 1 u₂.inv) *
                (AcrisMod.ofWittMod (p := p) ι 1 a₀ * (AcrisMod.mk 1 tαA * AcrisMod.mk 1 (Acris.tPrim (p := p) ^ r)))
              = (AcrisMod.mk 1 tαInvA * AcrisMod.mk 1 tαA) *
                  (AcrisMod.ofWittMod (p := p) ι 1 u₂.inv * AcrisMod.ofWittMod (p := p) ι 1 a₀) *
                  AcrisMod.mk 1 (Acris.tPrim (p := p) ^ r) := by ring
            _ = AcrisMod.ofWittMod (p := p) ι 1 (u₂.inv * a₀) * AcrisMod.mk 1 (Acris.tPrim (p := p) ^ r) := by
                  rw [hprod, one_mul, ← map_mul]
            _ = AcrisMod.mk 1 (Acris.ofWitt ι (WittVector.teichmuller p c₀)) * AcrisMod.mk 1 (Acris.tPrim (p := p) ^ r) := by
                  rw [hc₀_mk]
        have hmk0 : AcrisMod.mk (p := p) 1
            (Acris.divFrob r (Nat.le_of_lt hr) ⟨x, hx_pd⟩ - x -
              Acris.ofWitt ι (WittVector.teichmuller p c₀) * Acris.tPrim (p := p) ^ r) = 0 := by
          have hsub : (⟨y, hy_fil⟩ : (AcrisMod.fil (p := p) 1 r).restrictScalars ℤ_[p]) =
              ⟨AcrisMod.mk 1 x, Ideal.mem_map_of_mem (AcrisMod.mk (p := p) 1).toRingHom hx_pd⟩ := Subtype.ext hx_mk.symm
          have hdiv_x : AcrisMod.mk (p := p) 1 (Acris.divFrob r (Nat.le_of_lt hr) ⟨x, hx_pd⟩) =
              AcrisMod.divFrob 1 r (Nat.le_of_lt hr) ⟨y, hy_fil⟩ := by
            rw [hsub, AcrisMod.divFrob_mk 1 r (Nat.le_of_lt hr) ⟨x, hx_pd⟩]
          rw [map_sub, map_sub, hdiv_x, hx_mk, hmk_eq, sub_self]
        change Ideal.Quotient.mk (Ideal.span {(p : Acris (p := p)) ^ 1}) _ = 0 at hmk0
        simpa [pow_one] using Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hmk0)
      -- Galois congruence on `x` for all `g ∈ G_{K_0}`.
      have hgal_x : ∀ g : Gp p, (∀ a : k, g • ι a = ι a) →
          (p : Acris (p := p)) ∣ Acris.galAct g x - ((cyclotomicGp g : ℤ_[p]) ^ r) • x := by
        intro g hg
        obtain ⟨γ, hγ⟩ := hψ_K0 g hg
        have hpow_g : (g • α.val * α.inv) ^ p = g • α.val * α.inv := by
          have h1 : (g • α.val) ^ (p - 1) = α.val ^ (p - 1) := by
            have hsm : (g • α.val) ^ (p - 1) = g • (α.val ^ (p - 1)) :=
              (map_pow (MulSemiringAction.toRingHom (Gp p) (OFlat (p := p)) g) α.val (p - 1)).symm
            rw [hsm, hα_pow, hg (eq1 u₂.val)]
          have h2 : (g • α.val * α.inv) ^ (p - 1) = 1 := by rw [mul_pow, h1, ← mul_pow, α.val_inv, one_pow]
          have hp_eq : p = (p - 1) + 1 := by have := hp.out.two_le; omega
          calc (g • α.val * α.inv) ^ p = (g • α.val * α.inv) ^ ((p - 1) + 1) := congrArg (_ ^ ·) hp_eq
            _ = (g • α.val * α.inv) ^ (p - 1) * (g • α.val * α.inv) := pow_succ _ _
            _ = g • α.val * α.inv := by rw [h2, one_mul]
        let K := FractionRing (OFlat (p := p))
        obtain ⟨m, hm⟩ := eq_natCast_of_pow_prime_eq_self (p := p) (algebraMap (OFlat (p := p)) K (g • α.val * α.inv))
          (by rw [← map_pow, hpow_g])
        have hm_mul : g • α.val = (m.val : OFlat (p := p)) * α.val := by
          have hmO : (m.val : OFlat (p := p)) = g • α.val * α.inv :=
            IsFractionRing.injective (OFlat (p := p)) K (by simpa using hm)
          calc g • α.val = (g • α.val * α.inv) * α.val := by rw [mul_assoc, α.inv_val, mul_one]
            _ = (m.val : OFlat (p := p)) * α.val := by rw [hmO]
        have htα_gal : AcrisMod.galAct 1 g (AcrisMod.mk 1 tαA) = m.val • AcrisMod.mk 1 tαA :=
          acrisMod_galAct_teichmuller_of_smul_nat g α.val m hm_mul
        set kC : ℕ := (PadicInt.toZModPow (p := p) 1 ((cyclotomicGp g : ℤ_[p]) ^ r)).val
        have hkC_eq : AcrisMod.mk (p := p) 1 (((cyclotomicGp g : ℤ_[p]) ^ r) • Acris.tPrim (p := p) ^ r) =
            kC • AcrisMod.mk (p := p) 1 (Acris.tPrim (p := p) ^ r) := by
          rw [map_smul, ← Nat.cast_smul_eq_nsmul ℤ_[p], ← sub_eq_zero, ← sub_smul]
          have hdvd : (p : ℤ_[p]) ∣ ((cyclotomicGp g : ℤ_[p]) ^ r - (kC : ℤ_[p])) := by
            have hker : ((cyclotomicGp g : ℤ_[p]) ^ r - (kC : ℤ_[p])) ∈ RingHom.ker (PadicInt.toZModPow (p := p) 1) := by
              rw [RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
            rw [PadicInt.ker_toZModPow (p := p) 1, Ideal.mem_span_singleton, pow_one] at hker; exact hker
          have hp0 : (p : AcrisMod (p := p) 1) = 0 := by simpa [pow_one] using AcrisMod.natCast_p_pow_eq_zero' (p := p) 1
          rcases hdvd with ⟨q, hq⟩
          rw [hq, mul_smul, Nat.cast_smul_eq_nsmul, nsmul_eq_mul, hp0, zero_mul]
        have hgenA_gal : TcrisHom.galAction A₂ P γ genA = m.val • (kC • genA) := by
          apply (TcrisHom.equivRankOneUnit P r hr u₂).injective
          apply Subtype.ext; apply Subtype.ext
          have hns : ∀ (n : ℕ) (h : TcrisHom A₂ P), (n • h).toLinearMap 1 = n • (h.toLinearMap 1) := by
            intro n h; induction n with
            | zero => simp; rfl
            | succ n ih => rw [succ_nsmul, succ_nsmul, ← ih]; rfl
          change AcrisMod.galAct 1 (ψ γ) (genA.toLinearMap 1) = (m.val • (kC • genA)).toLinearMap 1
          rw [hns, hns, hgenA_one, hγ]
          change AcrisMod.galAct 1 g (AcrisMod.mk 1 (tαA * Acris.tPrim (p := p) ^ r)) =
            m.val • (kC • AcrisMod.mk 1 (tαA * Acris.tPrim (p := p) ^ r))
          rw [map_mul (AcrisMod.mk (p := p) 1), map_mul (AcrisMod.galAct (p := p) 1 g),
            htα_gal, AcrisMod.galAct_mk, Acris.galAct_tPrim_pow r g, hkC_eq, smul_mul_assoc, mul_smul_comm]
        have hf_gal : TcrisHom.galAction E P γ fMap = m.val • (kC • fMap) := by
          apply sub_eq_zero.mp; apply hkill
          · rw [map_sub, TcrisHom.map_galAction, hf_ι, map_nsmul, map_nsmul, hf_ι, hgenA_gal, sub_self]
          · rw [map_sub, hτ_gal γ fMap, map_nsmul, map_nsmul, hf_τ, smul_zero, smul_zero, sub_zero, TcrisHom.galAction_zero]
        have hfe₀_gal : AcrisMod.galAct 1 g fe₀ = m.val • (kC • fe₀) := by
          have h1 := congrArg (fun t : TcrisHom E P => (t.toLinearMap e₀ : AcrisMod (p := p) 1)) hf_gal
          have hns : ∀ (n : ℕ) (h : TcrisHom E P), (n • h).toLinearMap e₀ = n • (h.toLinearMap e₀) := by
            intro n h; induction n with
            | zero => simp; rfl
            | succ n ih => rw [succ_nsmul, succ_nsmul, ← ih]; rfl
          rw [hns, hns] at h1
          change AcrisMod.galAct 1 (ψ γ) fe₀ = m.val • (kC • fe₀) at h1
          rwa [hγ] at h1
        have htαInv_gal : (m.val : AcrisMod (p := p) 1) * AcrisMod.galAct 1 g (AcrisMod.mk 1 tαInvA) =
            AcrisMod.mk 1 tαInvA := by
          have hprod1 : AcrisMod.mk (p := p) 1 tαA * AcrisMod.mk 1 tαInvA = 1 := by rw [← map_mul, htα_inv, map_one]
          have hprod2 : AcrisMod.mk (p := p) 1 tαInvA * AcrisMod.mk 1 tαA = 1 := by
            rw [← map_mul, mul_comm tαInvA tαA, htα_inv, map_one]
          have h1 : AcrisMod.galAct 1 g (AcrisMod.mk 1 tαA) * AcrisMod.galAct 1 g (AcrisMod.mk 1 tαInvA) = 1 := by
            rw [← map_mul (AcrisMod.galAct (p := p) 1 g), hprod1, map_one]
          rw [htα_gal, nsmul_eq_mul] at h1
          calc (m.val : AcrisMod (p := p) 1) * AcrisMod.galAct 1 g (AcrisMod.mk 1 tαInvA)
              = (AcrisMod.mk 1 tαInvA * AcrisMod.mk 1 tαA) *
                  ((m.val : AcrisMod (p := p) 1) * AcrisMod.galAct 1 g (AcrisMod.mk 1 tαInvA)) := by rw [hprod2, one_mul]
            _ = AcrisMod.mk 1 tαInvA * (((m.val : AcrisMod (p := p) 1) * AcrisMod.mk 1 tαA) *
                  AcrisMod.galAct 1 g (AcrisMod.mk 1 tαInvA)) := by ring
            _ = AcrisMod.mk 1 tαInvA := by rw [h1, mul_one]
        have hy_gal : AcrisMod.galAct 1 g y = kC • y := by
          have hm1 : AcrisMod.galAct 1 g y = AcrisMod.galAct 1 g (AcrisMod.mk 1 tαInvA) * AcrisMod.galAct 1 g fe₀ :=
            map_mul (AcrisMod.galAct (p := p) 1 g) (AcrisMod.mk 1 tαInvA) fe₀
          rw [hm1, hfe₀_gal, nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul]
          calc AcrisMod.galAct 1 g (AcrisMod.mk 1 tαInvA) * ((m.val : AcrisMod (p := p) 1) * ((kC : AcrisMod (p := p) 1) * fe₀))
              = (kC : AcrisMod (p := p) 1) * (((m.val : AcrisMod (p := p) 1) * AcrisMod.galAct 1 g (AcrisMod.mk 1 tαInvA)) * fe₀) := by ring
            _ = (kC : AcrisMod (p := p) 1) * y := by rw [htαInv_gal]
        have hkC_smul : kC • y = ((cyclotomicGp g : ℤ_[p]) ^ r) • y := by
          rw [← Nat.cast_smul_eq_nsmul ℤ_[p], ← sub_eq_zero, ← sub_smul]
          have hdvd : (p : ℤ_[p]) ∣ ((kC : ℤ_[p]) - (cyclotomicGp g : ℤ_[p]) ^ r) := by
            have hker : ((kC : ℤ_[p]) - (cyclotomicGp g : ℤ_[p]) ^ r) ∈ RingHom.ker (PadicInt.toZModPow (p := p) 1) := by
              rw [RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
            rw [PadicInt.ker_toZModPow (p := p) 1, Ideal.mem_span_singleton, pow_one] at hker; exact hker
          have hp0 : (p : AcrisMod (p := p) 1) = 0 := by simpa [pow_one] using AcrisMod.natCast_p_pow_eq_zero' (p := p) 1
          rcases hdvd with ⟨q, hq⟩
          rw [hq, mul_smul, Nat.cast_smul_eq_nsmul, nsmul_eq_mul, hp0, zero_mul]
        have hmk0 : AcrisMod.mk (p := p) 1 (Acris.galAct g x - ((cyclotomicGp g : ℤ_[p]) ^ r) • x) = 0 := by
          rw [map_sub, map_smul, ← AcrisMod.galAct_mk, hx_mk, hy_gal, hkC_smul, sub_self]
        change Ideal.Quotient.mk (Ideal.span {(p : Acris (p := p)) ^ 1}) _ = 0 at hmk0
        simpa [pow_one] using Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hmk0)
      -- Apply `Acris.trace_eq_zero_of_divFrob_sub_self_mod_p_eq_finite` and additive Hilbert 90.
      obtain ⟨fP, _, hcard⟩ := FiniteField.card k p
      have htr0 : ∑ j ∈ Finset.range fP.val, c₀ ^ (p ^ j) = 0 :=
        Acris.trace_eq_zero_of_divFrob_sub_self_mod_p_eq_finite fP.pos hcard ι hr c₀ hx_pd hfrob_x hgal_x
      have htr_neg : ∑ j ∈ Finset.range fP.val, (-c₀) ^ (p ^ j) = 0 := by
        have h1 : ∀ j : ℕ, (-c₀) ^ (p ^ j) = -(c₀ ^ (p ^ j)) := fun j => by
          rw [neg_eq_neg_one_mul, mul_pow]
          have hneg1 : (-1 : k) ^ (p ^ j) = -1 := by
            rcases hp.out.eq_two_or_odd with hp2 | hodd
            · subst hp2
              have h2 : (-1 : k) = 1 := by
                have h20 : ((2 : ℕ) : k) = 0 := CharP.cast_eq_zero k 2
                have h11 : (1 : k) + 1 = 0 := by simpa [one_add_one_eq_two] using h20
                linear_combination -h11
              rw [h2, one_pow]
            · exact Odd.neg_one_pow (Odd.pow (Nat.odd_iff.mpr hodd))
          rw [hneg1, neg_one_mul]
        simp_rw [h1, Finset.sum_neg_distrib, htr0, neg_zero]
      obtain ⟨zk, hzk⟩ := (finiteField_mem_range_frob_sub_id_iff_trace_eq_zero fP.pos hcard (-c₀)).mpr htr_neg
      let z : WittMod p k 1 := eq1.symm zk
      have hz_eq : a₀ + u₂.val * WittMod.frob p k 1 z = u₂.val * z := by
        have h1 : WittMod.frob p k 1 z - z = -(u₂.inv * a₀) := by
          apply eq1.injective
          rw [map_sub, map_neg, WittMod.equivModOne_frob, frobenius_def, RingEquiv.apply_symm_apply]
          exact hzk
        calc a₀ + u₂.val * WittMod.frob p k 1 z
            = u₂.val * (u₂.inv * a₀) + u₂.val * WittMod.frob p k 1 z := by rw [← mul_assoc, u₂.val_inv, one_mul]
          _ = u₂.val * (u₂.inv * a₀ + WittMod.frob p k 1 z) := by ring
          _ = u₂.val * z := by congr 1; linear_combination h1
      let e₀' : E.Carrier := e₀ + S.ι.toLinearMap z
      have hz_fil : z ∈ A₂.fil r := by simp [A₂, FLModule.rankOneUnit]
      have he₀'_fil : e₀' ∈ E.fil r := Submodule.add_mem _ he₀_fil (S.ι.map_fil r ⟨z, hz_fil, rfl⟩)
      have he₀'_π : S.π.toLinearMap e₀' = 1 := by
        have hπι : S.π.toLinearMap (S.ι.toLinearMap z) = 0 := LinearMap.mem_ker.mp (S.exact ▸ ⟨z, rfl⟩)
        rw [map_add, he₀_π, hπι, add_zero]
      have he₀'_fix : E.divFrob r ⟨e₀', he₀'_fil⟩ = u₂.val • e₀' := by
        have hsub : (⟨e₀', he₀'_fil⟩ : E.fil r) = ⟨e₀, he₀_fil⟩ + ⟨S.ι.toLinearMap z, S.ι.map_fil r ⟨z, hz_fil, rfl⟩⟩ :=
          Subtype.ext rfl
        have hAz : A₂.divFrob r ⟨z, hz_fil⟩ = u₂.val * WittMod.frob p k 1 z := by simp [A₂, FLModule.rankOneUnit]
        rw [hsub, map_add, ← S.ι.comm_divFrob r ⟨z, hz_fil⟩, hAz]
        have h1 : E.divFrob r ⟨e₀, he₀_fil⟩ = u₂.val • e₀ + S.ι.toLinearMap a₀ := by rw [ha₀]; abel
        rw [h1, add_assoc, ← map_add, hz_eq, ← smul_eq_mul, map_smul, ← smul_add]
      -- Split `S` from the fixed filtered lift `e₀'`.
      exact rankOneUnit_splitOfFixed hr u₂ S e₀' he₀'_fil he₀'_π he₀'_fix

set_option maxHeartbeats 1200000 in
/-- **Equal-Weight `UnramExt1Injective` for `FLModule.rankOneUnit` over any Finite Field `k`
(all primes `p`, all `r < p - 1`, all units `u₁, u₂`):** -/
theorem TcrisHom.unram_ext1Injective_rankOneUnit_eq_finite
    {k : Type*} [Field k] [CharP k p] [Fintype k]
    (ι : k →+* OFlat (p := p))
    {Γ : Type*} [Group Γ] (ψ : Γ →* Gp p)
    (hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x)
    (hψ_K0 : ∀ g : Gp p, (∀ x : k, g • ι x = ι x) → g ∈ Set.range ψ)
    {r : ℕ} (hr : r < p - 1)
    (u₁ u₂ : (@WittMod p ⟨hp.out⟩ k _ 1)ˣ) :
    letI : Fact p.Prime := ⟨hp.out⟩
    let P := AcrisModUnramTarget (p := p) ι 1 ψ hfix
    TcrisHom.UnramExt1Injective P
      (FLModule.rankOneUnit (WittMod p k 1) (WittMod.frob p k 1) p r hr u₂)
      (FLModule.rankOneUnit (WittMod p k 1) (WittMod.frob p k 1) p r hr u₁) := by
  classical
  have : Fact p.Prime := ⟨hp.out⟩
  let hperf : Function.Surjective (frobenius k p) := Finite.surjective_of_injective (frobenius_inj k p)
  let eq1 : WittMod p k 1 ≃+* k := WittMod.equivModOne p hperf
  let P := AcrisModUnramTarget (p := p) ι 1 ψ hfix
  by_cases hsurj : Function.Surjective (fun z : WittMod p k 1 => u₁.val * WittMod.frob p k 1 z - u₂.val * z)
  · exact TcrisHom.unram_ext1Injective_rankOneUnit_eq_of_surj hr u₁ u₂ hsurj P
  · have hfinW : Finite (WittMod p k 1) := Finite.of_equiv k eq1.symm.toEquiv
    have hnot_inj : ¬ Function.Injective (fun z : WittMod p k 1 => u₁.val * WittMod.frob p k 1 z - u₂.val * z) :=
      fun hinj => hsurj (Finite.surjective_of_injective hinj)
    rw [Function.Injective] at hnot_inj
    push Not at hnot_inj
    obtain ⟨z₁, z₂, hzeq, hzne⟩ := hnot_inj
    let c : WittMod p k 1 := z₁ - z₂
    have hc_ne : c ≠ 0 := sub_ne_zero.mpr hzne
    have hc_frob : u₁.val * WittMod.frob p k 1 c = u₂.val * c := by
      have hsub : (u₁.val * WittMod.frob p k 1 z₁ - u₂.val * z₁) -
          (u₁.val * WittMod.frob p k 1 z₂ - u₂.val * z₂) = 0 := sub_eq_zero.mpr hzeq
      have h1 : u₁.val * WittMod.frob p k 1 c - u₂.val * c = 0 := by
        dsimp only [c]; rw [map_sub]; linear_combination hsub
      exact sub_eq_zero.mp h1
    let ck : kˣ := Units.mk0 (eq1 c) (fun h0 => hc_ne (eq1.injective (h0.trans (map_zero eq1).symm)))
    let cW : (WittMod p k 1)ˣ := Units.map eq1.symm.toMonoidHom ck
    have hcW_val : cW.val = c := eq1.symm_apply_apply c
    have hcW_frob : u₁.val * WittMod.frob p k 1 cW.val = u₂.val * cW.val := hcW_val.symm ▸ hc_frob
    have hcW_inv_frob : u₂.val * WittMod.frob p k 1 cW.inv = u₁.val * cW.inv := by
      have h1 : WittMod.frob p k 1 cW.val * WittMod.frob p k 1 cW.inv = 1 := by
        rw [← map_mul, cW.val_inv, map_one]
      calc u₂.val * WittMod.frob p k 1 cW.inv
          = (u₂.val * (cW.val * cW.inv)) * WittMod.frob p k 1 cW.inv := by rw [cW.val_inv, mul_one]
        _ = (u₂.val * cW.val) * (cW.inv * WittMod.frob p k 1 cW.inv) := by ring
        _ = (u₁.val * WittMod.frob p k 1 cW.val) * (cW.inv * WittMod.frob p k 1 cW.inv) := by rw [hcW_frob]
        _ = u₁.val * cW.inv * (WittMod.frob p k 1 cW.val * WittMod.frob p k 1 cW.inv) := by ring
        _ = u₁.val * cW.inv := by rw [h1, mul_one]
    let A₁ := FLModule.rankOneUnit (WittMod p k 1) (WittMod.frob p k 1) p r hr u₁
    let A₂ := FLModule.rankOneUnit (WittMod p k 1) (WittMod.frob p k 1) p r hr u₂
    let eIso : FLModule.Iso A₂ A₁ :=
      { hom :=
          { toLinearMap := cW.val • LinearMap.id
            map_fil := fun i => by rintro _ ⟨x, hx, rfl⟩; exact Submodule.smul_mem _ _ hx
            comm_divFrob := fun i x => by
              by_cases hi : i ≤ r
              · simp only [A₁, A₂, FLModule.rankOneUnit, hi, ↓reduceDIte, LinearMap.coe_mk, AddHom.coe_mk,
                  LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul, map_mul]
                have hmul : cW.val * (u₂.val * WittMod.frob p k 1 x.1) =
                    u₁.val * (WittMod.frob p k 1 cW.val * WittMod.frob p k 1 x.1) := by
                  calc cW.val * (u₂.val * WittMod.frob p k 1 x.1)
                      = (u₂.val * cW.val) * WittMod.frob p k 1 x.1 := by ring
                    _ = (u₁.val * WittMod.frob p k 1 cW.val) * WittMod.frob p k 1 x.1 := by rw [hcW_frob]
                    _ = u₁.val * (WittMod.frob p k 1 cW.val * WittMod.frob p k 1 x.1) := by ring
                simp only [nsmul_eq_mul]
                linear_combination ((p ^ (r - i) : ℕ) : WittMod p k 1) * hmul
              · simp [A₁, A₂, FLModule.rankOneUnit, hi] }
        inv :=
          { toLinearMap := cW.inv • LinearMap.id
            map_fil := fun i => by rintro _ ⟨x, hx, rfl⟩; exact Submodule.smul_mem _ _ hx
            comm_divFrob := fun i x => by
              by_cases hi : i ≤ r
              · simp only [A₁, A₂, FLModule.rankOneUnit, hi, ↓reduceDIte, LinearMap.coe_mk, AddHom.coe_mk,
                  LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul, map_mul]
                have hmul : cW.inv * (u₁.val * WittMod.frob p k 1 x.1) =
                    u₂.val * (WittMod.frob p k 1 cW.inv * WittMod.frob p k 1 x.1) := by
                  calc cW.inv * (u₁.val * WittMod.frob p k 1 x.1)
                      = (u₁.val * cW.inv) * WittMod.frob p k 1 x.1 := by ring
                    _ = (u₂.val * WittMod.frob p k 1 cW.inv) * WittMod.frob p k 1 x.1 := by rw [hcW_inv_frob]
                    _ = u₂.val * (WittMod.frob p k 1 cW.inv * WittMod.frob p k 1 x.1) := by ring
                simp only [nsmul_eq_mul]
                linear_combination ((p ^ (r - i) : ℕ) : WittMod p k 1) * hmul
              · simp [A₁, A₂, FLModule.rankOneUnit, hi] }
        hom_inv := FLModule.Hom.ext fun x => by change cW.val * (cW.inv * x) = x; rw [← mul_assoc, cW.val_inv, one_mul]
        inv_hom := FLModule.Hom.ext fun x => by change cW.inv * (cW.val * x) = x; rw [← mul_assoc, cW.inv_val, one_mul] }
    exact TcrisHom.unram_ext1Injective_of_iso P
      ⟨FLModule.Hom.id A₂, FLModule.Hom.id A₂, FLModule.Hom.ext (fun _ => rfl), FLModule.Hom.ext (fun _ => rfl)⟩
      ⟨eIso.inv, eIso.hom, eIso.inv_hom, eIso.hom_inv⟩
      (TcrisHom.unram_ext1Injective_rankOneUnit_self_finite ι ψ hfix hψ_K0 hr u₂)

/-! ### Section 2d: Strict-Inequality `r < s` over any Finite Field `k` (all `u₁, u₂`, `5 ≤ p`) -/

/-- `PreTilt.untilt` is `Gp p`-equivariant. -/
private lemma untilt_smul_oflat (g : Gp p) (x : OFlat (p := p)) :
    (g • x).untilt = g • x.untilt := by
  have : Fact p.Prime := ⟨hp.out⟩
  have h1 : theta (p := p) (WittVector.teichmuller p (g • x)) = (g • x).untilt :=
    theta_teichmuller (g • x)
  have h2 : WittVector.teichmuller p (g • x) = g • WittVector.teichmuller p x := by
    ext m
    change (WittVector.teichmuller p (g • x)).coeff m = g • (WittVector.teichmuller p x).coeff m
    rcases m with _ | m
    · simp [WittVector.teichmuller_coeff_zero]
    · simp [WittVector.teichmuller_coeff_pos p _ (m + 1) (Nat.succ_pos m)]
  rw [← h1, h2, theta_smul, theta_teichmuller]

/-- `(x.untiltRoot 1) ^ p = x.untilt`. -/
private lemma untiltRoot_one_pow_local (x : OFlat (p := p)) :
    (x.untiltRoot 1) ^ p = x.untilt := by
  have : Fact p.Prime := ⟨hp.out⟩
  change (PreTilt.untilt ((frobeniusEquiv (PreTilt (OC (p := p)) p) p).symm x)) ^ p = PreTilt.untilt x
  rw [← map_pow]
  congr 1
  exact (frobeniusEquiv (PreTilt (OC (p := p)) p) p).apply_symm_apply x

/-- `(g • x).coeff 1 = mk (g • x.untiltRoot 1)` in `OC / (p)`. -/
private lemma coeff_one_smul_oflat_local (g : Gp p) (x : OFlat (p := p)) :
    (g • x).coeff 1 = Ideal.Quotient.mk (Ideal.span {(p : OC (p := p))}) (g • x.untiltRoot 1) := by
  have : Fact p.Prime := ⟨hp.out⟩
  have hsm : g • x = tiltMap (MulSemiringAction.toRingHom (Gp p) (OC (p := p)) g) x := pow_one _
  exact (congrArg (fun y : OFlat (p := p) => y.coeff 1) hsm).trans
    (coeff_tiltMap _ (x.mk_untiltRoot 1)).symm

/-- `((WittVector.constantCoeff xi) ^ p).coeff 1 = 0`. -/
private lemma xi_constantCoeff_p_coeff_one :
    ((WittVector.constantCoeff (xi (p := p))) ^ p).coeff 1 = 0 := by
  have : Fact p.Prime := ⟨hp.out⟩
  have hdvd2 : (p : OC (p := p)) ∣ (WittVector.constantCoeff (xi (p := p))).untilt := by
    obtain ⟨u, hu⟩ : ∃ u : (Ainf (p := p))ˣ,
        (p : Ainf (p := p)) * u.val =
          xi (p := p) - WittVector.teichmuller p (WittVector.constantCoeff (xi (p := p))) :=
      associated_p_xi_sub_teichmuller
    have hth := congrArg (theta (p := p)) hu
    rw [map_mul, map_natCast, map_sub, theta_xi, zero_sub, theta_teichmuller] at hth
    exact ⟨-theta u.val, by linear_combination hth⟩
  rw [map_pow, PreTilt.coeff_pow_p, ← OFlat.mk_untiltRoot 0]
  change Ideal.Quotient.mk (Ideal.span {(p : OC (p := p))}) (WittVector.constantCoeff (xi (p := p))).untilt = 0
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  exact hdvd2

/-- The `A_inf` + `pdFil p` decomposition of `frob (ofAinf xi)`. -/
private lemma frob_ofAinf_xi_decomp_local :
    ∃ (u₀ : (Ainf (p := p))ˣ) (w : Acris (p := p)) (z : Acris (p := p)),
      z ∈ Acris.pdFil (p := p) p ∧
      IsLocalRing.residue (OFlat (p := p)) (WittVector.constantCoeff u₀.val) = 1 ∧
      Acris.frob (Acris.ofAinf (xi (p := p))) =
        (p : Acris (p := p)) * (Acris.ofAinf u₀.val + (p : Acris (p := p)) * w + z) := by
  have : Fact p.Prime := ⟨hp.out⟩
  set t : Ainf (p := p) := WittVector.teichmuller p (WittVector.constantCoeff (xi (p := p)))
  obtain ⟨u, hu⟩ : ∃ u : (Ainf (p := p))ˣ, (p : Ainf (p := p)) * u.val = xi (p := p) - t :=
    associated_p_xi_sub_teichmuller
  have hres_u : IsLocalRing.residue (OFlat (p := p)) (WittVector.constantCoeff u.val) = 1 := by
    have h_teich : toWittResidue (WittVector.teichmuller p (epsRoot (p := p))) = 1 := by
      simpa [tau, sub_eq_zero] using toWittResidue_tau (p := p)
    have h_xi : toWittResidue (xi (p := p)) =
        (p : WittVector p (IsLocalRing.ResidueField (OFlat (p := p)))) := by
      simp [xi, h_teich]
    have h_res_xi : IsLocalRing.residue (OFlat (p := p)) (WittVector.constantCoeff (xi (p := p))) = 0 := by
      have h1 := congrArg WittVector.constantCoeff h_xi
      have h2 : WittVector.constantCoeff (toWittResidue (xi (p := p))) =
          IsLocalRing.residue (OFlat (p := p)) (WittVector.constantCoeff (xi (p := p))) := rfl
      rw [h2, map_natCast, CharP.cast_eq_zero] at h1
      exact h1
    have h_t : toWittResidue t = 0 := by
      change WittVector.map (IsLocalRing.residue (OFlat (p := p)))
          (WittVector.teichmuller p (WittVector.constantCoeff (xi (p := p)))) = 0
      rw [WittVector.map_teichmuller, h_res_xi, WittVector.teichmuller_zero]
    have h_red : (p : WittVector p (IsLocalRing.ResidueField (OFlat (p := p)))) * toWittResidue u.val =
        (p : WittVector p (IsLocalRing.ResidueField (OFlat (p := p)))) := by
      have h1 := congrArg (toWittResidue (p := p)) hu
      rw [map_mul, map_natCast, map_sub, h_xi, h_t, sub_zero] at h1
      exact h1
    have h_eq : toWittResidue u.val = 1 := by
      have hsub : (p : WittVector p (IsLocalRing.ResidueField (OFlat (p := p)))) *
          (toWittResidue u.val - 1) = 0 := by linear_combination h_red
      have hp_ne : (p : WittVector p (IsLocalRing.ResidueField (OFlat (p := p)))) ≠ 0 := by
        intro hp0
        have h1 := congrArg (fun v : WittVector p (IsLocalRing.ResidueField (OFlat (p := p))) => v.coeff 1) hp0
        simp [WittVector.coeff_p] at h1
      exact sub_eq_zero.mp (mul_left_cancel₀ hp_ne (hsub.trans (mul_zero _).symm))
    have h1 := congrArg WittVector.constantCoeff h_eq
    simpa [toWittResidue] using h1
  have hpow_diff : ((p : Ainf (p := p)) ^ 2) ∣ t ^ p - xi (p := p) ^ p := by
    have ht_eq : t = xi (p := p) + (-((p : Ainf (p := p)) * u.val)) := by linear_combination hu
    rw [ht_eq, add_pow, Finset.sum_range_succ]
    simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one, add_sub_cancel_right]
    refine Finset.dvd_sum fun k hk => ?_
    have hk_lt : k < p := Finset.mem_range.mp hk
    rw [neg_pow, mul_pow]
    by_cases hk0 : k = 0
    · rw [hk0, Nat.sub_zero]
      rcases pow_dvd_pow (p : Ainf (p := p)) hp.out.two_le with ⟨d, hd⟩
      refine ⟨d * (xi (p := p) ^ 0 * (-1 : Ainf (p := p)) ^ p * u.val ^ p * (Nat.choose p 0 : Ainf (p := p))), ?_⟩
      linear_combination (xi (p := p) ^ 0 * (-1 : Ainf (p := p)) ^ p * u.val ^ p * (Nat.choose p 0 : Ainf (p := p))) * hd
    · have h1 : (p : Ainf (p := p)) ∣ (Nat.choose p k : Ainf (p := p)) :=
        Nat.cast_dvd_cast (hp.out.dvd_choose_self hk0 hk_lt)
      have h2 : (p : Ainf (p := p)) ∣ (p : Ainf (p := p)) ^ (p - k) := dvd_pow_self _ (by omega)
      have h12 : (p : Ainf (p := p)) ^ 2 ∣
          (p : Ainf (p := p)) ^ (p - k) * (Nat.choose p k : Ainf (p := p)) := by
        rw [sq]; exact mul_dvd_mul h2 h1
      rcases h12 with ⟨d, hd⟩
      refine ⟨d * (xi (p := p) ^ k * ((-1 : Ainf (p := p)) ^ (p - k) * u.val ^ (p - k))), ?_⟩
      linear_combination (xi (p := p) ^ k * ((-1 : Ainf (p := p)) ^ (p - k) * u.val ^ (p - k))) * hd
  rcases hpow_diff with ⟨w₀, hw₀⟩
  let u₀ : (Ainf (p := p))ˣ := u.map (frobEnd (p := p)).toMonoidHom
  have hres_u₀ : IsLocalRing.residue (OFlat (p := p)) (WittVector.constantCoeff u₀.val) = 1 := by
    change IsLocalRing.residue (OFlat (p := p)) (WittVector.constantCoeff (frobEnd u.val)) = 1
    rw [constantCoeff_frobEnd, map_pow, hres_u, one_pow]
  set z : Acris (p := p) :=
    ((p - 1)! : Acris (p := p)) * Acris.pd p (Acris.ofAinf (xi (p := p))) Acris.ofAinf_xi_mem_pdIdeal
  have hz_pd : z ∈ Acris.pdFil (p := p) p :=
    Ideal.mul_mem_left _ _ (Acris.pd_xi_mem_pdFil p)
  refine ⟨u₀, Acris.ofAinf w₀, z, hz_pd, hres_u₀, ?_⟩
  have hfrob_t : Acris.frob (Acris.ofAinf t) = (Acris.ofAinf t) ^ p := by
    rw [Acris.frob, Acris.act_ofAinf]
    change Acris.ofAinf (frobEnd t) = (Acris.ofAinf t) ^ p
    rw [frobEnd_teichmuller, map_pow]
  have hxi_p : (Acris.ofAinf (xi (p := p))) ^ p = (p : Acris (p := p)) * z := by
    have hfac := Acris.factorial_mul_pd p (Acris.ofAinf (xi (p := p))) Acris.ofAinf_xi_mem_pdIdeal
    have hp_fac : ((p * (p - 1)! : ℕ) : Acris (p := p)) = (p ! : Acris (p := p)) :=
      congrArg (Nat.cast : ℕ → Acris (p := p)) (Nat.mul_factorial_pred hp.out.ne_zero)
    rw [← hfac, ← hp_fac]; simp only [z, Nat.cast_mul]; ring
  have hxi_split : Acris.ofAinf (xi (p := p)) =
      Acris.ofAinf t + (p : Acris (p := p)) * Acris.ofAinf u.val := by
    have h := congrArg (Acris.ofAinf (p := p)) (by linear_combination -hu : xi (p := p) = t + (p : Ainf (p := p)) * u.val)
    simpa [map_add, map_mul, map_natCast] using h
  have ht_p_eq : (Acris.ofAinf t) ^ p =
      (Acris.ofAinf (xi (p := p))) ^ p + (p : Acris (p := p)) ^ 2 * Acris.ofAinf w₀ := by
    have h := congrArg (Acris.ofAinf (p := p)) (by linear_combination hw₀ : t ^ p = xi (p := p) ^ p + (p : Ainf (p := p)) ^ 2 * w₀)
    simpa [map_add, map_mul, map_pow, map_natCast] using h
  have hfrob_u : Acris.frob (Acris.ofAinf u.val) = Acris.ofAinf u₀.val := by
    rw [Acris.frob, Acris.act_ofAinf]; rfl
  have hfrob_add : Acris.frob (Acris.ofAinf t + (p : Acris (p := p)) * Acris.ofAinf u.val) =
      Acris.frob (Acris.ofAinf t) + (p : Acris (p := p)) * Acris.frob (Acris.ofAinf u.val) := by
    have h1 := (Acris.frob (p := p)).map_add' (Acris.ofAinf t) ((p : Acris (p := p)) * Acris.ofAinf u.val)
    have h2 := (Acris.frob (p := p)).map_mul' (p : Acris (p := p)) (Acris.ofAinf u.val)
    change Acris.frob _ = Acris.frob (Acris.ofAinf t) + Acris.frob ((p : Acris (p := p)) * Acris.ofAinf u.val) at h1
    change Acris.frob ((p : Acris (p := p)) * Acris.ofAinf u.val) =
      Acris.frob (p : Acris (p := p)) * Acris.frob (Acris.ofAinf u.val) at h2
    rw [h1, h2, map_natCast]
  rw [hxi_split, hfrob_add, hfrob_t, ht_p_eq, hxi_p, hfrob_u]
  ring

set_option maxHeartbeats 1600000 in
/-- **Unramified Trace-Matrix Descent for the Ax 1970 Bound (`5 ≤ p`):**
For any finite field `k = 𝔽_{p^f}` embedded in `OFlat` via `ι`, if `z : ℂ_[p]` satisfies
`‖z‖ ^ p = ‖p‖ ^ k₀` (`1 ≤ k₀ ≤ p - 2`) and `‖g • z - z‖ ≤ ‖p‖` for all `g ∈ G_{K_0}`
(all `g : Gp p` fixing `ι(k)`), then we obtain a contradiction by forming the Moore-matrix
traces `T j = ∑ i : Fin f, (frobG^i • (ι (b j)).untilt) * (frobG^i • z)` and invoking
`not_exists_norm_pow_eq_p_pow_of_smul_sub_le`. -/
theorem not_exists_norm_pow_eq_p_pow_of_smul_sub_le_finite
    (hp5 : 5 ≤ p) {k : Type*} [Field k] [CharP k p] [Fintype k]
    (ι : k →+* OFlat (p := p))
    {k₀ : ℕ} (hk1 : 1 ≤ k₀) (hk2 : k₀ ≤ p - 2)
    (z : ℂ_[p]) (hnorm : ‖z‖ ^ p = ‖(p : ℂ_[p])‖ ^ k₀)
    (hgal : ∀ g : Gp p, (∀ x : k, g • ι x = ι x) → ‖g • z - z‖ ≤ ‖(p : ℂ_[p])‖) : False := by
  classical
  have : Fact p.Prime := ⟨hp.out⟩
  obtain ⟨fP, _, hcard⟩ := FiniteField.card k p
  let f : ℕ := fP.val
  have hf : 0 < f := fP.pos
  obtain ⟨frobG, hfrobG_frob⟩ := (isLocalGalois_padic (p := p)).frobenius_spec.1
  have hfrobG : IsFrob (intQpBar p) p frobG := by simpa [Selmer.residueCard_padic] using hfrobG_frob
  letI : Algebra (ZMod p) k := ZMod.algebra k p
  have hfinrank : Module.finrank (ZMod p) k = f := by
    have h1 : Nat.card k = (Nat.card (ZMod p)) ^ Module.finrank (ZMod p) k :=
      Module.natCard_eq_pow_finrank (K := ZMod p) (V := k)
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ZMod.card p, hcard] at h1
    exact (Nat.pow_right_injective hp.out.two_le h1).symm
  let b : Module.Basis (Fin f) (ZMod p) k := (Module.finBasis (ZMod p) k).reindex (finCongr hfinrank)
  let Mk : Matrix (Fin f) (Fin f) k := Matrix.of fun j i => (b j) ^ (p ^ i.val)
  have hMk_det_ne : Mk.det ≠ 0 := by
    intro hdet0
    obtain ⟨c, hc_ne, hMc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    let Q : Polynomial k := ∑ i : Fin f, Polynomial.C (c i) * Polynomial.X ^ (p ^ i.val)
    have hQ_ne : Q ≠ 0 := by
      intro hQ0
      apply hc_ne
      funext i
      have hcoeff := congrArg (fun P : Polynomial k => P.coeff (p ^ i.val)) hQ0
      rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single i] at hcoeff
      · simpa [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] using hcoeff
      · intro i' _ hne
        have hpow_ne : p ^ i.val ≠ p ^ i'.val := fun heq =>
          hne (Fin.ext (Nat.pow_right_injective hp.out.two_le heq).symm)
        simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hpow_ne]
      · intro h; exact absurd (Finset.mem_univ i) h
    have hQ_deg : Q.natDegree ≤ p ^ (f - 1) := by
      refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le _, fun i _ => ?_⟩
      refine le_trans (Polynomial.natDegree_C_mul_le (c i) (Polynomial.X ^ (p ^ i.val))) ?_
      exact le_trans (Polynomial.natDegree_X_pow_le _) (Nat.pow_le_pow_right hp.out.pos (by omega))
    have hQ_eval : ∀ x : k, Q.eval x = ∑ i : Fin f, c i * x ^ (p ^ i.val) := fun x => by
      simp [Q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow]
    have hQ_zero_all : ∀ x : k, Q.eval x = 0 := by
      intro x
      have hrepr : x = ∑ j : Fin f, b.repr x j • b j := (b.sum_repr x).symm
      rw [hQ_eval, hrepr]
      have hpow_sum : ∀ (i : Fin f),
          (∑ j : Fin f, b.repr x j • b j) ^ (p ^ i.val) =
            ∑ j : Fin f, (algebraMap (ZMod p) k (b.repr x j)) * (b j) ^ (p ^ i.val) := by
        intro i
        have h1 : (∑ j : Fin f, b.repr x j • b j) ^ (p ^ i.val) =
            ∑ j : Fin f, (b.repr x j • b j) ^ (p ^ i.val) := by
          have := map_sum (iterateFrobenius k p i.val) (fun j => b.repr x j • b j) Finset.univ
          simpa [iterateFrobenius_def] using this
        rw [h1]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Algebra.smul_def, mul_pow, ← map_pow]
        have hzmod : (b.repr x j) ^ (p ^ i.val) = b.repr x j := by
          induction i.val with
          | zero => simp
          | succ n ih => rw [pow_succ, pow_mul, ih, ZMod.pow_card]
        rw [hzmod]
      simp_rw [hpow_sum, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hj : ∑ i : Fin f, Mk j i * c i = 0 := congrFun hMc j
      calc ∑ i : Fin f, c i * (algebraMap (ZMod p) k (b.repr x j) * b j ^ p ^ i.val)
          = algebraMap (ZMod p) k (b.repr x j) * ∑ i : Fin f, Mk j i * c i := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; simp only [Mk, Matrix.of_apply]; ring
        _ = 0 := by rw [hj, mul_zero]
    have hcard_le : Fintype.card k ≤ Q.natDegree := by
      calc Fintype.card k
          = (Finset.univ : Finset k).card := rfl
        _ ≤ Q.roots.toFinset.card := Finset.card_le_card fun x _ =>
            Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQ_ne).mpr (hQ_zero_all x))
        _ ≤ Q.roots.card := Multiset.toFinset_card_le _
        _ ≤ Q.natDegree := Polynomial.card_roots' Q
    have hlt : p ^ (f - 1) < p ^ f := Nat.pow_lt_pow_right hp.out.one_lt (by omega)
    have hcard' : Fintype.card k = p ^ f := hcard
    omega
  let e : Fin f → OC (p := p) := fun j => (ι (b j)).untilt
  have hM_entry : ∀ (j i : Fin f), (frobG ^ i.val) • e j = (e j) ^ (p ^ i.val) := fun j i => by
    dsimp only [e]
    rw [← untilt_smul_oflat (frobG ^ i.val) (ι (b j)),
      isFrob_pow_smul_oflat_of_finite_field ι hfrobG i.val (b j), map_pow, map_pow]
  let M : Matrix (Fin f) (Fin f) (OC (p := p)) := Matrix.of fun j i => (frobG ^ i.val) • e j
  let resOC : OC (p := p) →+* IsLocalRing.ResidueField (OC (p := p)) := IsLocalRing.residue (OC (p := p))
  have hp_mem_max : (p : OC (p := p)) ∈ IsLocalRing.maximalIdeal (OC (p := p)) := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    obtain ⟨v, hv⟩ := hu.exists_right_inv
    have hmul : ‖(p : ℂ_[p])‖ * ‖((v : OC (p := p)) : ℂ_[p])‖ = 1 := by
      rw [← norm_mul]
      have hcast : (p : ℂ_[p]) * ((v : OC (p := p)) : ℂ_[p]) = 1 := by simpa using congrArg Subtype.val hv
      rw [hcast, norm_one]
    have hp_norm : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by
      have h1 : ‖(p : ℚ_[p])‖ = ‖(p : ℂ_[p])‖ := by simpa using (norm_algebraMap' ℂ_[p] (p : ℚ_[p])).symm
      rw [← h1, Padic.norm_p]
    have hle1 : ‖((v : OC (p := p)) : ℂ_[p])‖ ≤ 1 := mem_valRingCp.mp v.2
    have hlt1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.mpr hp.out.one_lt)
    rw [hp_norm] at hmul
    nlinarith [norm_nonneg ((v : OC (p := p)) : ℂ_[p]), inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) p)]
  let quotToRes : (OC (p := p) ⧸ Ideal.span {(p : OC (p := p))}) →+* IsLocalRing.ResidueField (OC (p := p)) :=
    Ideal.Quotient.lift (Ideal.span {(p : OC (p := p))}) resOC fun a ha => by
      rcases Ideal.mem_span_singleton.mp ha with ⟨q, rfl⟩
      rw [map_mul, (IsLocalRing.residue_eq_zero_iff _).mpr hp_mem_max, zero_mul]
  let phiRes : k →+* IsLocalRing.ResidueField (OC (p := p)) :=
    quotToRes.comp ((PreTilt.coeff 0 : OFlat (p := p) →+* _).comp ι)
  have hphiRes_eq : ∀ x : k, phiRes x = resOC ((ι x).untilt) := fun x => by
    change quotToRes ((ι x).coeff 0) = resOC ((ι x).untilt)
    rw [← OFlat.mk_untiltRoot 0 (ι x)]
    rfl
  have hM_det_unit : IsUnit M.det := by
    by_contra hnu
    have hres0 : resOC M.det = 0 :=
      (IsLocalRing.residue_eq_zero_iff _).mpr ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
    have hmap : M.map resOC = Mk.map phiRes := by
      ext j i
      simp only [M, Mk, Matrix.map_apply, Matrix.of_apply, hM_entry, map_pow, hphiRes_eq, e]
    have hdet_eq : resOC M.det = phiRes Mk.det := by
      rw [RingHom.map_det resOC M, RingHom.map_det phiRes Mk]
      change (M.map resOC).det = (Mk.map phiRes).det
      rw [hmap]
    rw [hdet_eq] at hres0
    exact hMk_det_ne (phiRes.injective (hres0.trans (map_zero phiRes).symm))
  have hdet_norm : ‖((M.det : OC (p := p)) : ℂ_[p])‖ = 1 := by
    obtain ⟨v, hv⟩ := hM_det_unit.exists_right_inv
    have hle1 : ‖((M.det : OC (p := p)) : ℂ_[p])‖ ≤ 1 := mem_valRingCp.mp M.det.2
    have hle2 : ‖((v : OC (p := p)) : ℂ_[p])‖ ≤ 1 := mem_valRingCp.mp v.2
    have hmul : ‖((M.det : OC (p := p)) : ℂ_[p])‖ * ‖((v : OC (p := p)) : ℂ_[p])‖ = 1 := by
      rw [← norm_mul]
      have hcast : ((M.det : OC (p := p)) : ℂ_[p]) * ((v : OC (p := p)) : ℂ_[p]) = 1 := by
        simpa using congrArg Subtype.val hv
      rw [hcast, norm_one]
    nlinarith [norm_nonneg ((M.det : OC (p := p)) : ℂ_[p]), norm_nonneg ((v : OC (p := p)) : ℂ_[p])]
  let T : Fin f → ℂ_[p] := fun j => ∑ i : Fin f, ((M j i : OC (p := p)) : ℂ_[p]) * ((frobG ^ i.val) • z)
  have hT_le : ∀ j : Fin f, ‖T j‖ ≤ ‖z‖ := fun j => by
    refine le_trans (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg z) fun i _ => ?_) le_rfl
    rw [norm_mul, norm_smul_Cp]
    calc ‖((M j i : OC (p := p)) : ℂ_[p])‖ * ‖z‖
        ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right (mem_valRingCp.mp (M j i).2) (norm_nonneg z)
      _ = ‖z‖ := one_mul _
  let i0 : Fin f := ⟨0, hf⟩
  have hcramer : ((M.det : OC (p := p)) : ℂ_[p]) * z =
      ∑ j : Fin f, ((M.adjugate i0 j : OC (p := p)) : ℂ_[p]) * T j := by
    have hsum : ∑ j : Fin f, ((M.adjugate i0 j : OC (p := p)) : ℂ_[p]) * T j =
        ∑ i : Fin f, (((M.adjugate * M) i0 i : OC (p := p)) : ℂ_[p]) * ((frobG ^ i.val) • z) := by
      simp_rw [T, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.mul_apply, AddSubmonoidClass.coe_finsetSum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      push_cast; ring
    rw [hsum, Matrix.adjugate_mul, Finset.sum_eq_single i0]
    · simp [i0]
    · intro i _ hne
      simp [Matrix.smul_apply, Matrix.one_apply, hne.symm]
    · intro h; exact absurd (Finset.mem_univ i0) h
  have hex_j0 : ∃ j₀ : Fin f, ‖T j₀‖ = ‖z‖ := by
    by_contra hnone
    push Not at hnone
    have hlt_all : ∀ j : Fin f, ‖T j‖ < ‖z‖ := fun j => lt_of_le_of_ne (hT_le j) (hnone j)
    have hle_max : ‖z‖ ≤ (Finset.univ.image (fun j : Fin f => ‖T j‖)).max' (Finset.image_nonempty.mpr ⟨i0, Finset.mem_univ _⟩) := by
      set B := (Finset.univ.image (fun j : Fin f => ‖T j‖)).max' (Finset.image_nonempty.mpr ⟨i0, Finset.mem_univ _⟩)
      have hB_nonneg : 0 ≤ B := le_trans (norm_nonneg (T i0))
        (Finset.le_max' (Finset.univ.image (fun j : Fin f => ‖T j‖)) ‖T i0‖
          (Finset.mem_image_of_mem (fun j : Fin f => ‖T j‖) (Finset.mem_univ i0)))
      have h1 : ‖((M.det : OC (p := p)) : ℂ_[p]) * z‖ ≤ B := by
        rw [hcramer]
        refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hB_nonneg fun j _ => ?_
        rw [norm_mul]
        calc ‖((M.adjugate i0 j : OC (p := p)) : ℂ_[p])‖ * ‖T j‖
            ≤ 1 * ‖T j‖ := mul_le_mul_of_nonneg_right (mem_valRingCp.mp (M.adjugate i0 j).2) (norm_nonneg _)
          _ = ‖T j‖ := one_mul _
          _ ≤ B := Finset.le_max' (Finset.univ.image (fun j : Fin f => ‖T j‖)) ‖T j‖
              (Finset.mem_image_of_mem (fun j : Fin f => ‖T j‖) (Finset.mem_univ j))
      rwa [norm_mul, hdet_norm, one_mul] at h1
    obtain ⟨j1, _, hj1⟩ := Finset.mem_image.mp (Finset.max'_mem (Finset.univ.image (fun j : Fin f => ‖T j‖)) _)
    linarith [hlt_all j1]
  obtain ⟨j₀, hj₀_norm⟩ := hex_j0
  have hT_norm : ‖T j₀‖ ^ p = ‖(p : ℂ_[p])‖ ^ k₀ := by rw [hj₀_norm, hnorm]
  have hT_gal : ∀ g : Gp p, ‖g • T j₀ - T j₀‖ ≤ ‖(p : ℂ_[p])‖ := by
    intro g
    obtain ⟨m, hm⟩ := exists_isFrob_pow_eq_on_finite_field hf hcard ι hfrobG g
    let ePerm : Fin f ≃ Fin f :=
      { toFun := fun i => ⟨(m.val + i.val) % f, Nat.mod_lt _ hf⟩
        invFun := fun i => ⟨(f - m.val % f + i.val) % f, Nat.mod_lt _ hf⟩
        left_inv := fun i => Fin.ext (by
          dsimp only
          have hi : i.val < f := i.isLt
          have hm' : m.val < f := m.isLt
          rw [Nat.mod_eq_of_lt hm']
          by_cases hsum : m.val + i.val < f
          · rw [Nat.mod_eq_of_lt hsum]
            have : f - m.val + (m.val + i.val) = f + i.val := by omega
            rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt hi]
          · have h1 : (m.val + i.val) % f = m.val + i.val - f := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
            rw [h1]
            have : f - m.val + (m.val + i.val - f) = i.val := by omega
            rw [this, Nat.mod_eq_of_lt hi])
        right_inv := fun i => Fin.ext (by
          dsimp only
          have hi : i.val < f := i.isLt
          have hm' : m.val < f := m.isLt
          rw [Nat.mod_eq_of_lt hm']
          by_cases hsum : f - m.val + i.val < f
          · rw [Nat.mod_eq_of_lt hsum]
            have : m.val + (f - m.val + i.val) = f + i.val := by omega
            rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt hi]
          · have h1 : (f - m.val + i.val) % f = f - m.val + i.val - f := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
            rw [h1]
            have : m.val + (f - m.val + i.val - f) = i.val := by omega
            rw [this, Nat.mod_eq_of_lt hi]) }
    have hT_reind : T j₀ = ∑ i : Fin f, ((M j₀ (ePerm i) : OC (p := p)) : ℂ_[p]) * ((frobG ^ (ePerm i).val) • z) :=
      (Equiv.sum_comp ePerm (fun i => ((M j₀ i : OC (p := p)) : ℂ_[p]) * ((frobG ^ i.val) • z))).symm
    have hdiff : g • T j₀ - T j₀ =
        ∑ i : Fin f, (g • (((M j₀ i : OC (p := p)) : ℂ_[p]) * ((frobG ^ i.val) • z)) -
          ((M j₀ (ePerm i) : OC (p := p)) : ℂ_[p]) * ((frobG ^ (ePerm i).val) • z)) := by
      have h1 : g • T j₀ = ∑ i : Fin f, g • (((M j₀ i : OC (p := p)) : ℂ_[p]) * ((frobG ^ i.val) • z)) :=
        Finset.smul_sum
      rw [h1, hT_reind, ← Finset.sum_sub_distrib]
    rw [hdiff]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun i _ => ?_
    let h : Gp p := (frobG ^ (ePerm i).val)⁻¹ * (g * frobG ^ i.val)
    have hh_fix : ∀ x : k, h • ι x = ι x := by
      intro x
      have h1 : (g * frobG ^ i.val) • ι x = (frobG ^ (ePerm i).val) • ι x := by
        rw [mul_smul, isFrob_pow_smul_oflat_of_finite_field ι hfrobG i.val x, hm,
          isFrob_pow_smul_oflat_of_finite_field ι hfrobG m.val,
          isFrob_pow_smul_oflat_of_finite_field ι hfrobG (ePerm i).val, ← pow_mul, ← pow_add]
        have hq : p ^ (m.val + i.val) = p ^ (ePerm i).val * (p ^ f) ^ ((m.val + i.val) / f) := by
          rw [← pow_mul, ← pow_add]
          congr 1
          have hdiv := Nat.div_add_mod (m.val + i.val) f
          change m.val + i.val = (m.val + i.val) % f + f * ((m.val + i.val) / f)
          omega
        congr 1
        rw [add_comm i.val m.val, hq, pow_mul]
        have hxpf : ∀ n : ℕ, (x ^ (p ^ (ePerm i).val)) ^ ((p ^ f) ^ n) = x ^ (p ^ (ePerm i).val) := by
          intro n
          induction n with
          | zero => simp
          | succ n ih =>
            rw [pow_succ, pow_mul, ih]
            have hcf := FiniteField.pow_card (x ^ (p ^ (ePerm i).val))
            rwa [hcard] at hcf
        exact hxpf ((m.val + i.val) / f)
      dsimp only [h]
      rw [mul_smul, h1, inv_smul_smul]
    have hgh : g * frobG ^ i.val = frobG ^ (ePerm i).val * h := by dsimp only [h]; group
    have hM_act : g • ((M j₀ i : OC (p := p)) : ℂ_[p]) = ((M j₀ (ePerm i) : OC (p := p)) : ℂ_[p]) := by
      have h1 : g • M j₀ i = M j₀ (ePerm i) := by
        simp only [M, Matrix.of_apply]
        rw [← mul_smul, hgh, mul_smul]
        congr 1
        dsimp only [e]
        rw [← untilt_smul_oflat h (ι (b j₀)), hh_fix (b j₀)]
      exact congrArg Subtype.val h1
    have hterm : g • (((M j₀ i : OC (p := p)) : ℂ_[p]) * ((frobG ^ i.val) • z)) -
        ((M j₀ (ePerm i) : OC (p := p)) : ℂ_[p]) * ((frobG ^ (ePerm i).val) • z) =
        ((M j₀ (ePerm i) : OC (p := p)) : ℂ_[p]) * ((frobG ^ (ePerm i).val) • (h • z - z)) := by
      rw [smul_mul', hM_act, ← mul_smul, hgh, mul_smul, smul_sub, mul_sub]
    rw [hterm, norm_mul, norm_smul_Cp]
    calc ‖((M j₀ (ePerm i) : OC (p := p)) : ℂ_[p])‖ * ‖h • z - z‖
        ≤ 1 * ‖(p : ℂ_[p])‖ := mul_le_mul (mem_valRingCp.mp (M j₀ (ePerm i)).2) (hgal h hh_fix) (norm_nonneg _) zero_le_one
      _ = ‖(p : ℂ_[p])‖ := one_mul _
  exact not_exists_norm_pow_eq_p_pow_of_smul_sub_le hp5 hk1 hk2 (T j₀) hT_norm hT_gal

set_option maxHeartbeats 2000000 in
/-- **Generalized `r = 0` Impossibility over any Finite Field `k` (`5 ≤ p`, arbitrary `λ` and nonzero `c₀`):**
For `5 ≤ p`, `1 ≤ k₀ < p - 1`, any `λ : k`, and any `c₀ : kˣ`, there is no `x ∈ Acris.pdFil k₀`
with `divFrob k₀ x - [ι λ] * x - [ι c₀] ≡ 0 (mod p)` and `g • x ≡ x (mod p)` for all `g ∈ G_{K_0}`. -/
theorem Acris.not_exists_divFrob_sub_unit_mul_self_of_five_le_finite
    (hp5 : 5 ≤ p) {k : Type*} [Field k] [CharP k p] [Fintype k]
    (ι : k →+* OFlat (p := p))
    {k₀ : ℕ} (hk1 : 1 ≤ k₀) (hk : k₀ < p - 1)
    (lam : k) (c₀ : kˣ)
    {x : Acris (p := p)} (hx : x ∈ Acris.pdFil (p := p) k₀)
    (hfrob : (p : Acris (p := p)) ∣
      Acris.divFrob k₀ (Nat.le_of_lt hk) ⟨x, hx⟩ -
        Acris.ofWitt ι (WittVector.teichmuller p lam) * x -
        Acris.ofWitt ι (WittVector.teichmuller p c₀.val))
    (hgal : ∀ g : Gp p, (∀ a : k, g • ι a = ι a) → (p : Acris (p := p)) ∣ Acris.galAct g x - x) :
    False := by
  have : Fact p.Prime := ⟨hp.out⟩
  obtain ⟨a, y, hy_pd, hx_eq⟩ := Acris.exists_ofAinf_add_mem_pdFil x
  have hy_k : y ∈ Acris.pdFil (p := p) k₀ := Acris.pdFil_antitone (by omega) hy_pd
  have ha_pd : Acris.ofAinf a ∈ Acris.pdFil (p := p) k₀ := by
    have := Submodule.sub_mem _ hx hy_k
    rwa [hx_eq, add_sub_cancel_right] at this
  have hdvd_bdr : (algebraMap Ainf BdRPlus (xi (p := p))) ^ k₀ ∣ algebraMap Ainf BdRPlus a := by
    simpa [Acris.fil, Ideal.mem_comap, Ideal.mem_span_singleton, Acris.toBdRPlus_ofAinf] using
      Acris.pdFil_le_fil k₀ ha_pd
  have hdvd_bplus : (algebraMap Ainf BPlus (xi (p := p))) ^ k₀ ∣ algebraMap Ainf BPlus a := by
    rw [IsScalarTower.algebraMap_apply Ainf BPlus BdRPlus] at hdvd_bdr
    exact BdRPlus.xi_pow_dvd_iff.mp hdvd_bdr
  obtain ⟨b, rfl⟩ : xi (p := p) ^ k₀ ∣ a := xi_pow_dvd_of_algebraMap_BPlus_dvd hdvd_bplus
  obtain ⟨u₀, w_xi, z_xi, hz_xi, hres_u₀, hfrob_xi⟩ := frob_ofAinf_xi_decomp_local (p := p)
  have hdiv_a : Acris.divFrob k₀ (Nat.le_of_lt hk) ⟨Acris.ofAinf (xi (p := p) ^ k₀ * b), ha_pd⟩ =
      (Acris.ofAinf u₀.val + (p : Acris (p := p)) * w_xi + z_xi) ^ k₀ * Acris.ofAinf (frobEnd b) := by
    apply Acris.p_pow_regular (p := p) k₀
    change (p : Acris (p := p)) ^ k₀ * Acris.divFrob k₀ (Nat.le_of_lt hk) ⟨Acris.ofAinf (xi (p := p) ^ k₀ * b), ha_pd⟩ =
      (p : Acris (p := p)) ^ k₀ * ((Acris.ofAinf u₀.val + (p : Acris (p := p)) * w_xi + z_xi) ^ k₀ * Acris.ofAinf (frobEnd b))
    rw [Acris.p_pow_mul_divFrob]
    change Acris.frob (Acris.ofAinf (xi (p := p) ^ k₀ * b)) = _
    have hmul : Acris.ofAinf (xi (p := p) ^ k₀ * b) = (Acris.ofAinf (xi (p := p))) ^ k₀ * Acris.ofAinf b := by
      rw [map_mul, map_pow]
    rw [hmul, map_mul, map_pow, hfrob_xi, mul_pow]
    have hf3 : Acris.frob (Acris.ofAinf b) = Acris.ofAinf (frobEnd b) := by
      rw [Acris.frob, Acris.act_ofAinf]; rfl
    rw [hf3, mul_assoc]
  have hexp_u : ∀ m : ℕ, ∃ (w₁ z₁ : Acris (p := p)), z₁ ∈ Acris.pdFil (p := p) p ∧
      (Acris.ofAinf u₀.val + (p : Acris (p := p)) * w_xi + z_xi) ^ m =
        Acris.ofAinf (u₀.val ^ m) + (p : Acris (p := p)) * w₁ + z₁ := by
    intro m
    induction m with
    | zero => exact ⟨0, 0, Submodule.zero_mem _, by simp⟩
    | succ j ih =>
      obtain ⟨w₁, z₁, hz₁, hj⟩ := ih
      refine ⟨(Acris.ofAinf (u₀.val ^ j) + (p : Acris (p := p)) * w₁ + z₁) * w_xi +
          w₁ * (Acris.ofAinf u₀.val + z_xi),
        Acris.ofAinf (u₀.val ^ j) * z_xi + z₁ * (Acris.ofAinf u₀.val + z_xi),
        Submodule.add_mem _ (Ideal.mul_mem_left _ _ hz_xi) (Ideal.mul_mem_right _ _ hz₁), ?_⟩
      have hu1 : Acris.ofAinf (u₀.val ^ (j + 1)) = Acris.ofAinf (u₀.val ^ j) * Acris.ofAinf u₀.val := by
        rw [pow_succ, map_mul]
      rw [pow_succ, hj, hu1]; ring
  obtain ⟨w₁, z₁, hz₁, hu_pow⟩ := hexp_u k₀
  have hdiv_x : Acris.divFrob k₀ (Nat.le_of_lt hk) ⟨x, hx⟩ =
      Acris.divFrob k₀ (Nat.le_of_lt hk) ⟨Acris.ofAinf (xi (p := p) ^ k₀ * b), ha_pd⟩ +
      Acris.divFrob k₀ (Nat.le_of_lt hk) ⟨y, hy_k⟩ := by
    have hsub : (⟨x, hx⟩ : Acris.pdFil (p := p) k₀) = ⟨Acris.ofAinf (xi (p := p) ^ k₀ * b), ha_pd⟩ + ⟨y, hy_k⟩ :=
      Subtype.ext hx_eq
    rw [hsub, map_add]
  obtain ⟨wy, hwy⟩ := Acris.p_dvd_divFrob_of_mem_pdFil_p hk hy_pd
  have hofW_lam : Acris.ofWitt ι (WittVector.teichmuller p lam) =
      Acris.ofAinf (WittVector.teichmuller p (ι lam)) := by
    change Acris.ofAinf (WittVector.map ι (WittVector.teichmuller p lam)) = _
    rw [WittVector.map_teichmuller]
  have hofW_c₀ : Acris.ofWitt ι (WittVector.teichmuller p c₀.val) =
      Acris.ofAinf (WittVector.teichmuller p (ι c₀.val)) := by
    change Acris.ofAinf (WittVector.map ι (WittVector.teichmuller p c₀.val)) = _
    rw [WittVector.map_teichmuller]
  have hfrob_oflat : (WittVector.constantCoeff (xi (p := p))) ^ p ∣
      WittVector.constantCoeff (u₀.val ^ k₀ * frobEnd b -
        WittVector.teichmuller p (ι lam) * (xi (p := p) ^ k₀ * b) -
        WittVector.teichmuller p (ι c₀.val)) := by
    have hmem_z : z₁ * Acris.ofAinf (frobEnd b) - Acris.ofWitt ι (WittVector.teichmuller p lam) * y ∈ Acris.pdFil (p := p) p :=
      Submodule.sub_mem _ (Ideal.mul_mem_right _ _ hz₁) (Ideal.mul_mem_left _ _ hy_pd)
    refine Acris.xi_pow_p_dvd_constantCoeff_of_mem_p_add_pdFil_p hmem_z ?_
    rcases hfrob with ⟨wf, hwf⟩
    refine ⟨wf - w₁ * Acris.ofAinf (frobEnd b) - wy, ?_⟩
    have hmap : Acris.ofAinf (u₀.val ^ k₀ * frobEnd b -
          WittVector.teichmuller p (ι lam) * (xi (p := p) ^ k₀ * b) -
          WittVector.teichmuller p (ι c₀.val)) =
        Acris.ofAinf (u₀.val ^ k₀) * Acris.ofAinf (frobEnd b) -
          Acris.ofWitt ι (WittVector.teichmuller p lam) * Acris.ofAinf (xi (p := p) ^ k₀ * b) -
          Acris.ofWitt ι (WittVector.teichmuller p c₀.val) := by
      simp only [map_sub, map_mul, hofW_lam, hofW_c₀]
    rw [hmap]
    rw [hdiv_x, hdiv_a, hu_pow, hwy, hx_eq] at hwf
    linear_combination hwf
  set ξ₀ := WittVector.constantCoeff (xi (p := p))
  set b₀ := WittVector.constantCoeff b
  have hb₀_unit : IsUnit b₀ := by
    have hres_xi : IsLocalRing.residue (OFlat (p := p)) ξ₀ = 0 := by
      have h_teich : toWittResidue (WittVector.teichmuller p (epsRoot (p := p))) = 1 := by
        simpa [tau, sub_eq_zero] using toWittResidue_tau (p := p)
      have h_xi : toWittResidue (xi (p := p)) =
          (p : WittVector p (IsLocalRing.ResidueField (OFlat (p := p)))) := by
        simp [xi, h_teich]
      have h1 := congrArg WittVector.constantCoeff h_xi
      have h2 : WittVector.constantCoeff (toWittResidue (xi (p := p))) =
          IsLocalRing.residue (OFlat (p := p)) ξ₀ := rfl
      rw [h2, map_natCast, CharP.cast_eq_zero] at h1
      exact h1
    rcases hfrob_oflat with ⟨q, hq⟩
    have hres := congrArg (IsLocalRing.residue (OFlat (p := p))) hq
    have htc : ∀ v : OFlat (p := p), WittVector.constantCoeff (WittVector.teichmuller p v) = v :=
      fun v => WittVector.teichmuller_coeff_zero p v
    simp only [map_sub, map_mul, map_pow, constantCoeff_frobEnd, hres_u₀, one_pow, one_mul, htc,
      show WittVector.constantCoeff (xi (p := p)) = ξ₀ from rfl,
      show WittVector.constantCoeff b = b₀ from rfl,
      hres_xi, zero_pow (by omega : k₀ ≠ 0), zero_pow hp.out.ne_zero, zero_mul, mul_zero, sub_zero] at hres
    have hc₀_unit : IsUnit (ι c₀.val) := c₀.isUnit.map ι
    have hc₀_res_ne : IsLocalRing.residue (OFlat (p := p)) (ι c₀.val) ≠ 0 := by
      intro h0
      exact ((IsLocalRing.mem_maximalIdeal _).mp ((IsLocalRing.residue_eq_zero_iff _).mp h0)) hc₀_unit
    have hne : IsLocalRing.residue (OFlat (p := p)) b₀ ≠ 0 := by
      intro h0; rw [h0, zero_pow hp.out.ne_zero, zero_sub] at hres
      exact hc₀_res_ne (neg_eq_zero.mp hres)
    by_contra hnu
    exact hne ((IsLocalRing.residue_eq_zero_iff _).mpr ((IsLocalRing.mem_maximalIdeal _).mpr hnu))
  set w : OFlat (p := p) := ξ₀ ^ k₀ * b₀
  set z : ℂ_[p] := ((w.untiltRoot 1 : OC (p := p)) : ℂ_[p])
  have hxi_norm : ‖((ξ₀.untilt : OC (p := p)) : ℂ_[p])‖ = ‖(p : ℂ_[p])‖ :=
    norm_untilt_constantCoeff_xi (p := p)
  have hb₀_norm : ‖((b₀.untilt : OC (p := p)) : ℂ_[p])‖ = 1 :=
    norm_untilt_eq_one_of_isUnit hb₀_unit
  have hz_norm : ‖z‖ ^ p = ‖(p : ℂ_[p])‖ ^ k₀ := by
    rw [← norm_pow]
    have hpow : z ^ p = ((w.untilt : OC (p := p)) : ℂ_[p]) := by
      simpa [z] using congrArg Subtype.val (untiltRoot_one_pow_local w)
    rw [hpow]
    have hw_untilt : ((w.untilt : OC (p := p)) : ℂ_[p]) =
        (((ξ₀.untilt : OC (p := p)) : ℂ_[p])) ^ k₀ * ((b₀.untilt : OC (p := p)) : ℂ_[p]) := by
      simp only [w, map_mul, map_pow]; push_cast; rfl
    rw [hw_untilt, norm_mul, norm_pow, hxi_norm, hb₀_norm, mul_one]
  have hz_gal : ∀ g : Gp p, (∀ a : k, g • ι a = ι a) → ‖g • z - z‖ ≤ ‖(p : ℂ_[p])‖ := by
    intro g hg_fix
    have hgal_x : (p : Acris (p := p)) ∣
        Acris.ofAinf (g • (xi (p := p) ^ k₀ * b) - xi (p := p) ^ k₀ * b) + (Acris.galAct g y - y) := by
      rcases hgal g hg_fix with ⟨wg, hwg⟩
      refine ⟨wg, ?_⟩
      have hmap : Acris.ofAinf (g • (xi (p := p) ^ k₀ * b) - xi (p := p) ^ k₀ * b) =
          Acris.galAct g (Acris.ofAinf (xi (p := p) ^ k₀ * b)) - Acris.ofAinf (xi (p := p) ^ k₀ * b) := by
        rw [map_sub]; congr 1; exact (Acris.act_ofAinf (1, g) _).symm
      rw [hmap]
      have hgx : Acris.galAct g x = Acris.galAct g (Acris.ofAinf (xi (p := p) ^ k₀ * b)) + Acris.galAct g y := by
        rw [hx_eq]; exact (Acris.galAct (p := p) g).map_add' _ _
      rw [hgx, hx_eq] at hwg
      linear_combination hwg
    have hy_gal : Acris.galAct g y - y ∈ Acris.pdFil (p := p) p :=
      Submodule.sub_mem _ (Acris.galAct_mem_pdFil g p hy_pd) hy_pd
    have hdvd := Acris.xi_pow_p_dvd_constantCoeff_of_mem_p_add_pdFil_p hy_gal hgal_x
    have hdvd_w : ξ₀ ^ p ∣ g • w - w := by
      have hcc_w : WittVector.constantCoeff (xi (p := p) ^ k₀ * b) = w := by
        simp only [w, ξ₀, b₀, map_mul, map_pow]
      have hcc_gw : WittVector.constantCoeff (g • (xi (p := p) ^ k₀ * b)) = g • w := by
        change g • WittVector.constantCoeff (xi (p := p) ^ k₀ * b) = g • w
        rw [hcc_w]
      rw [map_sub, hcc_gw, hcc_w] at hdvd
      exact hdvd
    have hcoeff_eq : (g • w).coeff 1 = w.coeff 1 := by
      rcases hdvd_w with ⟨q, hq⟩
      have h1 := congrArg (fun u : OFlat (p := p) => u.coeff 1) hq
      rw [map_sub, map_mul (PreTilt.coeff 1) (ξ₀ ^ p) q, xi_constantCoeff_p_coeff_one, zero_mul] at h1
      exact sub_eq_zero.mp h1
    have hp_dvd_oc : (p : OC (p := p)) ∣ g • w.untiltRoot 1 - w.untiltRoot 1 := by
      rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_sub,
        ← coeff_one_smul_oflat_local g w, OFlat.mk_untiltRoot 1, hcoeff_eq, sub_self]
    rcases hp_dvd_oc with ⟨q, hq⟩
    have hcast : g • z - z = (p : ℂ_[p]) * ((q : OC (p := p)) : ℂ_[p]) := by
      simpa [z] using congrArg Subtype.val hq
    rw [hcast, norm_mul]
    calc ‖(p : ℂ_[p])‖ * ‖((q : OC (p := p)) : ℂ_[p])‖
        ≤ ‖(p : ℂ_[p])‖ * 1 := mul_le_mul_of_nonneg_left (mem_valRingCp.mp q.2) (norm_nonneg _)
      _ = ‖(p : ℂ_[p])‖ := mul_one _
  exact not_exists_norm_pow_eq_p_pow_of_smul_sub_le_finite hp5 ι hk1 (by omega) z hz_norm hz_gal

/-- Helper: if `α : OFlatˣ` satisfies `α ^ (p - 1) = ι u`, then
`Acris.frob (ofAinf (teichmuller p α)) = ofWitt ι (teichmuller p u) * ofAinf (teichmuller p α)`. -/
private lemma acris_frob_teichmuller_of_pow_p_sub_one
    {k : Type*} [Field k] [CharP k p] (ι : k →+* OFlat (p := p))
    (α : (OFlat (p := p))ˣ) (u : k) (hα : α.val ^ (p - 1) = ι u) :
    Acris.frob (Acris.ofAinf (WittVector.teichmuller p α.val)) =
      Acris.ofWitt ι (WittVector.teichmuller p u) * Acris.ofAinf (WittVector.teichmuller p α.val) := by
  have : Fact p.Prime := ⟨hp.out⟩
  have hα_frob : α.val ^ p = ι u * α.val := by
    calc α.val ^ p = α.val ^ ((p - 1) + 1) := by rw [Nat.sub_add_cancel hp.out.pos]
      _ = α.val ^ (p - 1) * α.val := pow_succ _ _
      _ = ι u * α.val := by rw [hα]
  rw [Acris.frob, Acris.act_ofAinf]
  change Acris.ofAinf (frobEnd (WittVector.teichmuller p α.val)) =
    Acris.ofAinf (WittVector.map ι (WittVector.teichmuller p u)) * Acris.ofAinf (WittVector.teichmuller p α.val)
  rw [← map_mul, WittVector.map_teichmuller, ← map_mul (WittVector.teichmuller p), ← hα_frob]
  congr 1; ext m
  change (frobEnd (WittVector.teichmuller p α.val)).coeff m = (WittVector.teichmuller p (α.val ^ p)).coeff m
  rcases m with _ | m
  · rw [← WittVector.constantCoeff_apply, constantCoeff_frobEnd, WittVector.constantCoeff_apply,
      WittVector.teichmuller_coeff_zero, WittVector.teichmuller_coeff_zero]
  · have htmul : frobEnd (WittVector.teichmuller p α.val) =
        WittVector.frobenius (WittVector.teichmuller p α.val) := by
      rw [frobEnd_teichmuller]; ext k'
      rw [WittVector.coeff_frobenius_charP]
      rcases k' with _ | k'
      · rw [← WittVector.constantCoeff_apply, map_pow, WittVector.constantCoeff_apply,
          WittVector.teichmuller_coeff_zero]
      · have hpow : (WittVector.teichmuller p α.val) ^ p = WittVector.teichmuller p (α.val ^ p) := by
          rw [← map_pow (WittVector.teichmuller p)]
        rw [hpow, WittVector.teichmuller_coeff_pos p _ (k' + 1) (Nat.succ_pos k'),
          WittVector.teichmuller_coeff_pos p _ (k' + 1) (Nat.succ_pos k'), zero_pow hp.out.ne_zero]
    rw [htmul, WittVector.coeff_frobenius_charP, WittVector.teichmuller_coeff_pos p α.val (m + 1) (Nat.succ_pos m),
      zero_pow hp.out.ne_zero, WittVector.teichmuller_coeff_pos p _ (m + 1) (Nat.succ_pos m)]

set_option maxHeartbeats 2400000 in
/-- Helper for `unram_ext1Injective_rankOneUnit_lt_finite`: given `y ∈ AcrisMod.fil 1 s` with
`divFrob s y - lamW * y = cW * tPrim ^ r` (`r < s < p - 1`, `cW ≠ 0`) and
`g • y = χ(g)^r • y` for all `g ∈ G_{K_0}`, derive `False` for `5 ≤ p` by dividing by `tPrim ^ r`
and applying `Acris.not_exists_divFrob_sub_unit_mul_self_of_five_le_finite`. -/
private lemma acrisMod_not_exists_divFrob_sub_unit_mul_tPrim_pow_of_lt
    (hp5 : 5 ≤ p)
    {k : Type*} [Field k] [CharP k p] [Fintype k]
    (ι : k →+* OFlat (p := p))
    {Γ : Type*} [Group Γ] (ψ : Γ →* Gp p)
    (hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x)
    (hψ_K0 : ∀ g : Gp p, (∀ x : k, g • ι x = ι x) → g ∈ Set.range ψ)
    {r s : ℕ} (hrs : r < s) (hs : s < p - 1)
    (lamW : (@WittMod p ⟨hp.out⟩ k _ 1)ˣ) (cW : @WittMod p ⟨hp.out⟩ k _ 1) (hcW_ne : cW ≠ 0)
    (y : AcrisMod (p := p) 1) (hy_fil : y ∈ AcrisMod.fil (p := p) 1 s)
    (hdiv_y : AcrisMod.divFrob 1 s (Nat.le_of_lt hs) ⟨y, hy_fil⟩ -
      AcrisMod.ofWittMod (p := p) ι 1 lamW.val * y =
      AcrisMod.ofWittMod (p := p) ι 1 cW * AcrisMod.mk 1 (Acris.tPrim (p := p) ^ r))
    (hgal_y : ∀ g : Gp p, (∀ a : k, g • ι a = ι a) →
      AcrisMod.galAct (p := p) 1 g y = ((cyclotomicGp (p := p) g : ℤ_[p]) ^ r) • y) : False := by
  classical
  have : Fact p.Prime := ⟨hp.out⟩
  let hperf : Function.Surjective (frobenius k p) := Finite.surjective_of_injective (frobenius_inj k p)
  let eq1 : WittMod p k 1 ≃+* k := WittMod.equivModOne p hperf
  let P := AcrisModUnramTarget (p := p) ι 1 ψ hfix
  let c₀k : k := eq1 cW
  have hc₀k_ne : c₀k ≠ 0 := fun h0 => hcW_ne (eq1.injective (h0.trans (map_zero eq1).symm))
  let c₀u : kˣ := Units.mk0 c₀k hc₀k_ne
  let lamk : k := eq1 lamW.val
  have hsr_lt : s - r < p - 1 := by omega
  let vLam : (AcrisMod (p := p) 1)ˣ := Units.map (AcrisMod.ofWittMod (p := p) ι 1).toMonoidHom lamW
  obtain ⟨x₀Fun, hx₀Fun⟩ := AcrisMod.cyclic_divFrob_surjective (p := p) 1 1 (by omega)
    (fun _ => s - r) (fun _ => hsr_lt) (fun _ => vLam)
    (fun _ => AcrisMod.ofWittMod (p := p) ι 1 cW)
  let x₀ : (AcrisMod.fil (p := p) 1 (s - r)).restrictScalars ℤ_[p] := x₀Fun 0
  have hx₀_eq : AcrisMod.divFrob 1 (s - r) (Nat.le_of_lt hsr_lt) x₀ -
      AcrisMod.ofWittMod (p := p) ι 1 lamW.val * x₀.1 =
      AcrisMod.ofWittMod (p := p) ι 1 cW := by
    have h0 := hx₀Fun 0
    have hnext0 : finNext (by omega : 0 < 1) (0 : Fin 1) = 0 := Subsingleton.elim _ _
    rw [hnext0] at h0
    exact h0
  obtain ⟨x₀Lift, hx₀Lift_pd, hx₀Lift_mk⟩ :=
    (AcrisMod.mem_fil_iff (p := p) 1 (s - r) x₀.1).mp x₀.2
  have hxt_pd : x₀Lift * Acris.tPrim (p := p) ^ r ∈ Acris.pdFil (p := p) s := by
    have h1 := Acris.pdFil_mul_mem hx₀Lift_pd (Acris.tPrim_pow_mem_pdFil r)
    have hsum : s - r + r = s := Nat.sub_add_cancel (Nat.le_of_lt hrs)
    rwa [hsum] at h1
  have hxt_fil : x₀.1 * AcrisMod.mk 1 (Acris.tPrim (p := p) ^ r) ∈ AcrisMod.fil (p := p) 1 s := by
    rw [← hx₀Lift_mk, ← map_mul]
    exact Ideal.mem_map_of_mem (AcrisMod.mk (p := p) 1).toRingHom hxt_pd
  have hxt_divFrob : AcrisMod.divFrob 1 s (Nat.le_of_lt hs)
      ⟨x₀.1 * AcrisMod.mk 1 (Acris.tPrim (p := p) ^ r), hxt_fil⟩ =
      AcrisMod.divFrob 1 (s - r) (Nat.le_of_lt hsr_lt) x₀ * AcrisMod.mk 1 (Acris.tPrim (p := p) ^ r) := by
    have hsub1 : (⟨x₀.1 * AcrisMod.mk 1 (Acris.tPrim (p := p) ^ r), hxt_fil⟩ :
          (AcrisMod.fil (p := p) 1 s).restrictScalars ℤ_[p]) =
        ⟨AcrisMod.mk 1 (x₀Lift * Acris.tPrim (p := p) ^ r),
          Ideal.mem_map_of_mem (AcrisMod.mk (p := p) 1).toRingHom hxt_pd⟩ :=
      Subtype.ext (by change x₀.1 * AcrisMod.mk 1 (Acris.tPrim (p := p) ^ r) = AcrisMod.mk 1 (x₀Lift * Acris.tPrim (p := p) ^ r); rw [← hx₀Lift_mk, map_mul])
    have hsub2 : x₀ = ⟨AcrisMod.mk 1 x₀Lift,
          Ideal.mem_map_of_mem (AcrisMod.mk (p := p) 1).toRingHom hx₀Lift_pd⟩ :=
      Subtype.ext hx₀Lift_mk.symm
    rw [hsub1, AcrisMod.divFrob_mk 1 s (Nat.le_of_lt hs) ⟨x₀Lift * Acris.tPrim (p := p) ^ r, hxt_pd⟩]
    have hdiv_prod : Acris.divFrob s (Nat.le_of_lt hs) ⟨x₀Lift * Acris.tPrim (p := p) ^ r, hxt_pd⟩ =
        Acris.divFrob (s - r) (Nat.le_of_lt hsr_lt) ⟨x₀Lift, hx₀Lift_pd⟩ * Acris.tPrim (p := p) ^ r := by
      apply Acris.p_pow_regular (p := p) s
      change (p : Acris (p := p)) ^ s * Acris.divFrob s (Nat.le_of_lt hs) ⟨x₀Lift * Acris.tPrim (p := p) ^ r, hxt_pd⟩ =
        (p : Acris (p := p)) ^ s * (Acris.divFrob (s - r) (Nat.le_of_lt hsr_lt) ⟨x₀Lift, hx₀Lift_pd⟩ * Acris.tPrim (p := p) ^ r)
      rw [Acris.p_pow_mul_divFrob]
      change Acris.frob (x₀Lift * Acris.tPrim (p := p) ^ r) = _
      have hs_eq : (p : Acris (p := p)) ^ s = (p : Acris (p := p)) ^ (s - r) * (p : Acris (p := p)) ^ r := by
        rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt hrs)]
      rw [map_mul, map_pow, Acris.frob_tPrim, mul_pow, hs_eq]
      have h1 := Acris.p_pow_mul_divFrob (p := p) (s - r) (Nat.le_of_lt hsr_lt) ⟨x₀Lift, hx₀Lift_pd⟩
      change (p : Acris (p := p)) ^ (s - r) * Acris.divFrob (s - r) (Nat.le_of_lt hsr_lt) ⟨x₀Lift, hx₀Lift_pd⟩ =
        Acris.frob x₀Lift at h1
      rw [← h1]; ring
    rw [hdiv_prod, map_mul, hsub2, AcrisMod.divFrob_mk 1 (s - r) (Nat.le_of_lt hsr_lt) ⟨x₀Lift, hx₀Lift_pd⟩]
  let z_diff : AcrisMod (p := p) 1 := y - x₀.1 * AcrisMod.mk 1 (Acris.tPrim (p := p) ^ r)
  have hz_diff_fil : z_diff ∈ P.fil s := Submodule.sub_mem _ hy_fil hxt_fil
  have hz_diff_fix : P.divFrob s (Nat.le_of_lt hs) ⟨z_diff, hz_diff_fil⟩ =
      @HSMul.hSMul (WittMod p k 1) P.Carrier P.Carrier instHSMul lamW.val z_diff := by
    change AcrisMod.divFrob 1 s (Nat.le_of_lt hs) ⟨z_diff, hz_diff_fil⟩ =
      AcrisMod.ofWittMod (p := p) ι 1 lamW.val * z_diff
    have hsub : (⟨z_diff, hz_diff_fil⟩ : (AcrisMod.fil (p := p) 1 s).restrictScalars ℤ_[p]) =
        ⟨y, hy_fil⟩ - ⟨x₀.1 * AcrisMod.mk 1 (Acris.tPrim (p := p) ^ r), hxt_fil⟩ := Subtype.ext rfl
    rw [hsub, map_sub, hxt_divFrob]
    dsimp only [z_diff]
    linear_combination hdiv_y - hx₀_eq * AcrisMod.mk 1 (Acris.tPrim (p := p) ^ r)
  let tDiff : TcrisHom (FLModule.rankOneUnit (WittMod p k 1) (WittMod.frob p k 1) p s hs lamW) P :=
    (TcrisHom.equivRankOneUnit P s hs lamW).symm ⟨⟨z_diff, hz_diff_fil⟩, hz_diff_fix⟩
  obtain ⟨αL, hαL_pow, _, hL_span⟩ :=
    TcrisHom.exists_linearEquiv_rankOneUnit_zpModOne hperf ι s hs lamW ψ hfix
  obtain ⟨bZ, hbZ⟩ := hL_span tDiff
  have hz_diff_eq : z_diff = bZ • AcrisMod.mk 1 (Acris.ofAinf (WittVector.teichmuller p αL.val) * Acris.tPrim (p := p) ^ s) := by
    have h1 : (tDiff.toLinearMap 1 : AcrisMod (p := p) 1) = z_diff := by
      change AcrisMod.ofWittMod (p := p) ι 1 (1 : WittMod p k 1) * z_diff = z_diff
      rw [map_one, one_mul]
    rw [← h1]; exact hbZ
  let corr : AcrisMod (p := p) 1 :=
    bZ • AcrisMod.mk 1 (Acris.ofAinf (WittVector.teichmuller p αL.val) * Acris.tPrim (p := p) ^ (s - r))
  have hcorr_fil : corr ∈ AcrisMod.fil (p := p) 1 (s - r) := by
    have hmem : AcrisMod.mk 1 (Acris.ofAinf (WittVector.teichmuller p αL.val) * Acris.tPrim (p := p) ^ (s - r)) ∈
        AcrisMod.fil (p := p) 1 (s - r) :=
      Ideal.mem_map_of_mem (AcrisMod.mk (p := p) 1).toRingHom
        (Ideal.mul_mem_left _ _ (Acris.tPrim_pow_mem_pdFil (s - r)))
    exact Submodule.smul_mem ((AcrisMod.fil (p := p) 1 (s - r)).restrictScalars ℤ_[p]) bZ hmem
  have hlam_mk : AcrisMod.ofWittMod (p := p) ι 1 lamW.val =
      AcrisMod.mk 1 (Acris.ofWitt ι (WittVector.teichmuller p lamk)) := by
    have heq : lamW.val = WittMod.mk p k 1 (WittVector.teichmuller p lamk) := by
      apply eq1.injective; rw [WittMod.equivModOne_mk, WittVector.teichmuller_coeff_zero]
    rw [heq, AcrisMod.ofWittMod_mk]
  have hcorr_fix : AcrisMod.divFrob 1 (s - r) (Nat.le_of_lt hsr_lt) ⟨corr, hcorr_fil⟩ =
      AcrisMod.ofWittMod (p := p) ι 1 lamW.val * corr := by
    let tαLA : Acris (p := p) := Acris.ofAinf (WittVector.teichmuller p αL.val)
    have htαL_frob : Acris.frob tαLA = Acris.ofWitt ι (WittVector.teichmuller p lamk) * tαLA :=
      acris_frob_teichmuller_of_pow_p_sub_one ι αL lamk hαL_pow
    have hbase_fil : AcrisMod.mk 1 (Acris.tPrim (p := p) ^ (s - r) * tαLA) ∈ AcrisMod.fil (p := p) 1 (s - r) :=
      Ideal.mem_map_of_mem (AcrisMod.mk (p := p) 1).toRingHom
        (Ideal.mul_mem_right _ _ (Acris.tPrim_pow_mem_pdFil (s - r)))
    have hsub : (⟨corr, hcorr_fil⟩ : (AcrisMod.fil (p := p) 1 (s - r)).restrictScalars ℤ_[p]) =
        bZ • ⟨AcrisMod.mk 1 (Acris.tPrim (p := p) ^ (s - r) * tαLA), hbase_fil⟩ :=
      Subtype.ext (by
        change bZ • AcrisMod.mk 1 (tαLA * Acris.tPrim (p := p) ^ (s - r)) =
          bZ • AcrisMod.mk 1 (Acris.tPrim (p := p) ^ (s - r) * tαLA)
        rw [mul_comm tαLA])
    rw [hsub, map_smul, AcrisMod.divFrob_mk 1 (s - r) (Nat.le_of_lt hsr_lt) ⟨Acris.tPrim (p := p) ^ (s - r) * tαLA, Ideal.mul_mem_right _ _ (Acris.tPrim_pow_mem_pdFil (s - r))⟩,
      Acris.divFrob_mul_right (s - r) (Nat.le_of_lt hsr_lt) ⟨Acris.tPrim (p := p) ^ (s - r), Acris.tPrim_pow_mem_pdFil (s - r)⟩ tαLA,
      Acris.divFrob_tPrim_pow (s - r) (Nat.le_of_lt hsr_lt), htαL_frob, hlam_mk]
    dsimp only [corr, tαLA]
    rw [mul_smul_comm, ← map_mul]; congr 2; ring
  let x₀' : AcrisMod (p := p) 1 := x₀.1 + corr
  have hx₀'_fil : x₀' ∈ AcrisMod.fil (p := p) 1 (s - r) := Submodule.add_mem _ x₀.2 hcorr_fil
  have hx₀'_mul : x₀' * AcrisMod.mk 1 (Acris.tPrim (p := p) ^ r) = y := by
    have hcorr_mul : corr * AcrisMod.mk 1 (Acris.tPrim (p := p) ^ r) = z_diff := by
      rw [hz_diff_eq]
      dsimp only [corr]
      rw [smul_mul_assoc, ← map_mul, mul_assoc, ← pow_add, Nat.sub_add_cancel (Nat.le_of_lt hrs)]
    dsimp only [x₀']
    rw [add_mul, hcorr_mul]
    dsimp only [z_diff]; abel
  have hx₀'_divFrob : AcrisMod.divFrob 1 (s - r) (Nat.le_of_lt hsr_lt) ⟨x₀', hx₀'_fil⟩ -
      AcrisMod.ofWittMod (p := p) ι 1 lamW.val * x₀' =
      AcrisMod.ofWittMod (p := p) ι 1 cW := by
    have hsub : (⟨x₀', hx₀'_fil⟩ : (AcrisMod.fil (p := p) 1 (s - r)).restrictScalars ℤ_[p]) =
        x₀ + ⟨corr, hcorr_fil⟩ := Subtype.ext rfl
    rw [hsub, map_add, hcorr_fix]
    dsimp only [x₀']
    linear_combination hx₀_eq
  have hx₀'_gal : ∀ g : Gp p, (∀ a : k, g • ι a = ι a) → AcrisMod.galAct (p := p) 1 g x₀' = x₀' := by
    intro g hg_fix
    have hmul_eq : (AcrisMod.galAct (p := p) 1 g x₀' - x₀') * AcrisMod.mk 1 (Acris.tPrim (p := p) ^ r) = 0 := by
      have h1 : AcrisMod.galAct (p := p) 1 g (x₀' * AcrisMod.mk 1 (Acris.tPrim (p := p) ^ r)) =
          ((cyclotomicGp g : ℤ_[p]) ^ r) • (x₀' * AcrisMod.mk 1 (Acris.tPrim (p := p) ^ r)) := by
        rw [hx₀'_mul]; exact hgal_y g hg_fix
      rw [map_mul, AcrisMod.galAct_mk, Acris.galAct_tPrim_pow r g, map_smul, mul_smul_comm] at h1
      have h2 : ((cyclotomicGp g : ℤ_[p]) ^ r) •
          ((AcrisMod.galAct (p := p) 1 g x₀' - x₀') * AcrisMod.mk 1 (Acris.tPrim (p := p) ^ r)) = 0 := by
        rw [sub_mul, smul_sub, ← smul_mul_assoc, smul_mul_assoc, h1, sub_self]
      let uχ : ℤ_[p]ˣ := (cyclotomicGp (p := p) g) ^ r
      have h3 := congrArg (fun a : AcrisMod (p := p) 1 => uχ.inv • a) h2
      rw [smul_zero, smul_smul] at h3
      have hinv : uχ.inv * ((cyclotomicGp g : ℤ_[p]) ^ r) = 1 := uχ.inv_val
      rwa [hinv, one_smul] at h3
    let d : AcrisMod (p := p) 1 := AcrisMod.galAct (p := p) 1 g x₀' - x₀'
    have hd_fil : d ∈ P.fil (s - r) :=
      Submodule.sub_mem _ (AcrisMod.galAct_mem_fil 1 g (s - r) hx₀'_fil) hx₀'_fil
    have hgal_witt : ∀ w : WittMod p k 1,
        AcrisMod.galAct (p := p) 1 g (AcrisMod.ofWittMod (p := p) ι 1 w) =
          AcrisMod.ofWittMod (p := p) ι 1 w := by
      intro w
      obtain ⟨γ, hγ⟩ := hψ_K0 g hg_fix
      have h1 := (P.galAct γ).map_smul w (1 : AcrisMod (p := p) 1)
      change AcrisMod.galAct (p := p) 1 (ψ γ) (AcrisMod.ofWittMod (p := p) ι 1 w * 1) =
        AcrisMod.ofWittMod (p := p) ι 1 w * AcrisMod.galAct (p := p) 1 (ψ γ) 1 at h1
      rw [hγ, mul_one, map_one, mul_one] at h1
      exact h1
    have hd_fix : P.divFrob (s - r) (Nat.le_of_lt hsr_lt) ⟨d, hd_fil⟩ =
        @HSMul.hSMul (WittMod p k 1) P.Carrier P.Carrier instHSMul lamW.val d := by
      change AcrisMod.divFrob 1 (s - r) (Nat.le_of_lt hsr_lt) ⟨d, hd_fil⟩ =
        AcrisMod.ofWittMod (p := p) ι 1 lamW.val * d
      have hsub : (⟨d, hd_fil⟩ : (AcrisMod.fil (p := p) 1 (s - r)).restrictScalars ℤ_[p]) =
          ⟨AcrisMod.galAct (p := p) 1 g x₀', AcrisMod.galAct_mem_fil 1 g (s - r) hx₀'_fil⟩ -
            ⟨x₀', hx₀'_fil⟩ := Subtype.ext rfl
      rw [hsub, map_sub, ← AcrisMod.galAct_divFrob 1 g (s - r) (Nat.le_of_lt hsr_lt) ⟨x₀', hx₀'_fil⟩]
      have hg_eq := congrArg (AcrisMod.galAct (p := p) 1 g) hx₀'_divFrob
      rw [map_sub (AcrisMod.galAct (p := p) 1 g), map_mul (AcrisMod.galAct (p := p) 1 g),
        hgal_witt lamW.val, hgal_witt cW] at hg_eq
      dsimp only [d]
      linear_combination hg_eq - hx₀'_divFrob
    let tD : TcrisHom (FLModule.rankOneUnit (WittMod p k 1) (WittMod.frob p k 1) p (s - r) hsr_lt lamW) P :=
      (TcrisHom.equivRankOneUnit P (s - r) hsr_lt lamW).symm ⟨⟨d, hd_fil⟩, hd_fix⟩
    obtain ⟨αL', _, _, hL'_span⟩ :=
      TcrisHom.exists_linearEquiv_rankOneUnit_zpModOne hperf ι (s - r) hsr_lt lamW ψ hfix
    obtain ⟨cZ, hcZ⟩ := hL'_span tD
    have hd_eq : d = cZ • AcrisMod.mk 1 (Acris.ofAinf (WittVector.teichmuller p αL'.val) * Acris.tPrim (p := p) ^ (s - r)) := by
      have h1 : (tD.toLinearMap 1 : AcrisMod (p := p) 1) = d := by
        change AcrisMod.ofWittMod (p := p) ι 1 (1 : WittMod p k 1) * d = d
        rw [map_one, one_mul]
      rw [← h1]; exact hcZ
    have hcZ_tPrim_s : cZ • AcrisMod.mk (p := p) 1 (Acris.tPrim (p := p) ^ s) = 0 := by
      have h1 : AcrisMod.mk (p := p) 1 (Acris.ofAinf (WittVector.teichmuller p αL'.inv)) *
          (d * AcrisMod.mk 1 (Acris.tPrim (p := p) ^ r)) = 0 := by
        rw [hmul_eq, mul_zero]
      rw [hd_eq, smul_mul_assoc, mul_smul_comm, ← map_mul, ← map_mul] at h1
      have hprod : Acris.ofAinf (WittVector.teichmuller p αL'.inv) *
          (Acris.ofAinf (WittVector.teichmuller p αL'.val) * Acris.tPrim (p := p) ^ (s - r) * Acris.tPrim (p := p) ^ r) =
          Acris.tPrim (p := p) ^ s := by
        have hinv : Acris.ofAinf (WittVector.teichmuller p αL'.inv) *
            Acris.ofAinf (WittVector.teichmuller p αL'.val) = 1 := by
          rw [← map_mul, ← map_mul (WittVector.teichmuller p), αL'.inv_val,
            map_one (WittVector.teichmuller p), map_one]
        calc Acris.ofAinf (WittVector.teichmuller p αL'.inv) *
              (Acris.ofAinf (WittVector.teichmuller p αL'.val) * Acris.tPrim (p := p) ^ (s - r) * Acris.tPrim (p := p) ^ r)
            = (Acris.ofAinf (WittVector.teichmuller p αL'.inv) * Acris.ofAinf (WittVector.teichmuller p αL'.val)) *
                (Acris.tPrim (p := p) ^ (s - r) * Acris.tPrim (p := p) ^ r) := by ring
          _ = Acris.tPrim (p := p) ^ s := by rw [hinv, one_mul, ← pow_add, Nat.sub_add_cancel (Nat.le_of_lt hrs)]
      rwa [hprod] at h1
    have hp_dvd_cZ : (p : ℤ_[p]) ∣ cZ := by
      have h1 := (AcrisMod.smul_tPrim_pow_eq_zero_iff (p := p) 1 hs cZ).mp hcZ_tPrim_s
      rwa [pow_one] at h1
    rcases hp_dvd_cZ with ⟨q, hq⟩
    have hd0 : d = 0 := by
      rw [hd_eq, hq, mul_smul, Nat.cast_smul_eq_nsmul ℤ_[p], nsmul_eq_mul]
      have hp0 : (p : AcrisMod (p := p) 1) = 0 := by simpa [pow_one] using AcrisMod.natCast_p_pow_eq_zero' (p := p) 1
      rw [hp0, zero_mul]
    exact sub_eq_zero.mp hd0
  obtain ⟨x, hx_pd, hx_mk⟩ := (AcrisMod.mem_fil_iff (p := p) 1 (s - r) x₀').mp hx₀'_fil
  have hc₀_mk : AcrisMod.ofWittMod (p := p) ι 1 cW =
      AcrisMod.mk 1 (Acris.ofWitt ι (WittVector.teichmuller p c₀u.val)) := by
    have heq : cW = WittMod.mk p k 1 (WittVector.teichmuller p c₀u.val) := by
      apply eq1.injective; rw [WittMod.equivModOne_mk, WittVector.teichmuller_coeff_zero]; rfl
    rw [heq, AcrisMod.ofWittMod_mk]
  have hfrob_x : (p : Acris (p := p)) ∣
      Acris.divFrob (s - r) (Nat.le_of_lt hsr_lt) ⟨x, hx_pd⟩ -
        Acris.ofWitt ι (WittVector.teichmuller p lamk) * x -
        Acris.ofWitt ι (WittVector.teichmuller p c₀u.val) := by
    have hmk0 : AcrisMod.mk (p := p) 1 (Acris.divFrob (s - r) (Nat.le_of_lt hsr_lt) ⟨x, hx_pd⟩ -
        Acris.ofWitt ι (WittVector.teichmuller p lamk) * x -
        Acris.ofWitt ι (WittVector.teichmuller p c₀u.val)) = 0 := by
      rw [map_sub, map_sub, map_mul, hx_mk, ← hlam_mk, ← hc₀_mk,
        ← AcrisMod.divFrob_mk 1 (s - r) (Nat.le_of_lt hsr_lt) ⟨x, hx_pd⟩]
      have hsub : (⟨AcrisMod.mk 1 x, Ideal.mem_map_of_mem (AcrisMod.mk (p := p) 1).toRingHom hx_pd⟩ :
            (AcrisMod.fil (p := p) 1 (s - r)).restrictScalars ℤ_[p]) = ⟨x₀', hx₀'_fil⟩ :=
        Subtype.ext hx_mk
      rw [hsub, hx₀'_divFrob, sub_self]
    have hmem := Ideal.Quotient.eq_zero_iff_mem.mp hmk0
    rw [Ideal.mem_span_singleton, pow_one] at hmem; exact hmem
  have hgal_x : ∀ g : Gp p, (∀ a : k, g • ι a = ι a) → (p : Acris (p := p)) ∣ Acris.galAct g x - x := by
    intro g hg_fix
    have hmk0 : AcrisMod.mk (p := p) 1 (Acris.galAct g x - x) = 0 := by
      rw [map_sub, ← AcrisMod.galAct_mk, hx_mk, hx₀'_gal g hg_fix, sub_self]
    have hmem := Ideal.Quotient.eq_zero_iff_mem.mp hmk0
    rw [Ideal.mem_span_singleton, pow_one] at hmem; exact hmem
  exact Acris.not_exists_divFrob_sub_unit_mul_self_of_five_le_finite hp5 ι (by omega) hsr_lt lamk c₀u hx_pd hfrob_x hgal_x

set_option maxHeartbeats 1600000 in
/-- **`r < s` `UnramExt1Injective` for `FLModule.rankOneUnit` over any Finite Field `k`
(`5 ≤ p`, all `r < s < p - 1`, all units `u₁, u₂` including `u₁ ≠ u₂`):** -/
theorem TcrisHom.unram_ext1Injective_rankOneUnit_lt_finite
    (hp5 : 5 ≤ p)
    {k : Type*} [Field k] [CharP k p] [Fintype k]
    (ι : k →+* OFlat (p := p))
    {Γ : Type*} [Group Γ] (ψ : Γ →* Gp p)
    (hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x)
    (hψ_K0 : ∀ g : Gp p, (∀ x : k, g • ι x = ι x) → g ∈ Set.range ψ)
    {r s : ℕ} (hrs : r < s) (hr : r < p - 1) (hs : s < p - 1)
    (u₁ u₂ : (@WittMod p ⟨hp.out⟩ k _ 1)ˣ) :
    letI : Fact p.Prime := ⟨hp.out⟩
    let P := AcrisModUnramTarget (p := p) ι 1 ψ hfix
    TcrisHom.UnramExt1Injective P
      (FLModule.rankOneUnit (WittMod p k 1) (WittMod.frob p k 1) p s hs u₂)
      (FLModule.rankOneUnit (WittMod p k 1) (WittMod.frob p k 1) p r hr u₁) := by
  classical
  have : Fact p.Prime := ⟨hp.out⟩
  let hperf : Function.Surjective (frobenius k p) := Finite.surjective_of_injective (frobenius_inj k p)
  let eq1 : WittMod p k 1 ≃+* k := WittMod.equivModOne p hperf
  let P := AcrisModUnramTarget (p := p) ι 1 ψ hfix
  let A₁ := FLModule.rankOneUnit (WittMod p k 1) (WittMod.frob p k 1) p r hr u₁
  let A₂ := FLModule.rankOneUnit (WittMod p k 1) (WittMod.frob p k 1) p s hs u₂
  dsimp only
  intro E S ⟨τ, hτ_gal, hτ_sec⟩
  have hA₂_dev : FLModule.HasCyclicSimpleDevissage (p := p) hperf A₂ :=
    FLModule.HasCyclicSimpleDevissage.rankOneUnit A₂ s hs u₂
      ⟨FLModule.Hom.id A₂, FLModule.Hom.id A₂, FLModule.Hom.ext (fun _ => rfl), FLModule.Hom.ext (fun _ => rfl)⟩
  obtain ⟨_, hSE_exact, hSE_surj⟩ :=
    TcrisHom.shortExact_unram_of_cyclicSimpleDevissage (p := p) hperf ι ψ hfix S hA₂_dev
  have hkill : ∀ h : TcrisHom E P, TcrisHom.map P S.ι h = 0 → τ h = 0 → h = 0 := by
    intro h hι hτ0
    obtain ⟨g, hg⟩ := (hSE_exact h).mp hι
    have hg0 : g = 0 := by rw [← hτ_sec g, hg, hτ0]
    rw [← hg, hg0, map_zero]
  obtain ⟨α₁, hα₁_pow, _, _⟩ :=
    TcrisHom.exists_linearEquiv_rankOneUnit_zpModOne hperf ι r hr u₁ ψ hfix
  let tα₁A : Acris (p := p) := Acris.ofAinf (WittVector.teichmuller p α₁.val)
  let tα₁InvA : Acris (p := p) := Acris.ofAinf (WittVector.teichmuller p α₁.inv)
  have htα₁_inv : tα₁A * tα₁InvA = 1 := by
    dsimp only [tα₁A, tα₁InvA]
    rw [← map_mul, ← map_mul (WittVector.teichmuller p), α₁.val_inv, map_one (WittVector.teichmuller p), map_one]
  let u₁k : kˣ := Units.map eq1.toMonoidHom u₁
  have htα₁_frob : Acris.frob tα₁A = Acris.ofWitt ι (WittVector.teichmuller p u₁k.val) * tα₁A :=
    acris_frob_teichmuller_of_pow_p_sub_one ι α₁ u₁k.val hα₁_pow
  have hu₁_mk : AcrisMod.ofWittMod (p := p) ι 1 u₁.val =
      AcrisMod.mk 1 (Acris.ofWitt ι (WittVector.teichmuller p u₁k.val)) := by
    have heq : u₁.val = WittMod.mk p k 1 (WittVector.teichmuller p u₁k.val) := by
      apply eq1.injective; rw [WittMod.equivModOne_mk, WittVector.teichmuller_coeff_zero]; rfl
    rw [heq, AcrisMod.ofWittMod_mk]
  have htα₁Inv_frob : Acris.frob tα₁InvA * Acris.ofWitt ι (WittVector.teichmuller p u₁k.val) = tα₁InvA := by
    have h1 : Acris.frob tα₁A * Acris.frob tα₁InvA = 1 := by rw [← map_mul, htα₁_inv, map_one]
    calc Acris.frob tα₁InvA * Acris.ofWitt ι (WittVector.teichmuller p u₁k.val)
        = (Acris.ofWitt ι (WittVector.teichmuller p u₁k.val) * (tα₁A * tα₁InvA)) * Acris.frob tα₁InvA := by
            rw [htα₁_inv, mul_one]; ring
      _ = (Acris.ofWitt ι (WittVector.teichmuller p u₁k.val) * tα₁A) * Acris.frob tα₁InvA * tα₁InvA := by ring
      _ = (Acris.frob tα₁A * Acris.frob tα₁InvA) * tα₁InvA := by rw [htα₁_frob]
      _ = tα₁InvA := by rw [h1, one_mul]
  let xgen : AcrisMod (p := p) 1 := AcrisMod.mk 1 (tα₁A * Acris.tPrim (p := p) ^ r)
  have hgen_fil : xgen ∈ P.fil r :=
    Ideal.mem_map_of_mem (AcrisMod.mk (p := p) 1).toRingHom
      (Ideal.mul_mem_left _ _ (Acris.tPrim_pow_mem_pdFil r))
  have hgen_fix : P.divFrob r (Nat.le_of_lt hr) ⟨xgen, hgen_fil⟩ =
      @HSMul.hSMul (WittMod p k 1) P.Carrier P.Carrier instHSMul u₁.val xgen := by
    change AcrisMod.divFrob 1 r (Nat.le_of_lt hr) ⟨xgen, hgen_fil⟩ = AcrisMod.ofWittMod (p := p) ι 1 u₁.val * xgen
    have hsub : (⟨xgen, hgen_fil⟩ : (AcrisMod.fil (p := p) 1 r).restrictScalars ℤ_[p]) =
        ⟨AcrisMod.mk 1 (Acris.tPrim (p := p) ^ r * tα₁A),
          Ideal.mem_map_of_mem (AcrisMod.mk (p := p) 1).toRingHom (Ideal.mul_mem_right _ _ (Acris.tPrim_pow_mem_pdFil r))⟩ :=
      Subtype.ext (congrArg (AcrisMod.mk 1) (mul_comm _ _))
    rw [hsub, AcrisMod.divFrob_mk 1 r (Nat.le_of_lt hr) ⟨Acris.tPrim (p := p) ^ r * tα₁A, Ideal.mul_mem_right _ _ (Acris.tPrim_pow_mem_pdFil r)⟩,
      Acris.divFrob_mul_right r (Nat.le_of_lt hr) ⟨Acris.tPrim (p := p) ^ r, Acris.tPrim_pow_mem_pdFil r⟩ tα₁A,
      Acris.divFrob_tPrim_pow r (Nat.le_of_lt hr), htα₁_frob, hu₁_mk]
    dsimp only [xgen]; rw [← map_mul]; congr 1; ring
  let genA : TcrisHom A₁ P := (TcrisHom.equivRankOneUnit P r hr u₁).symm ⟨⟨xgen, hgen_fil⟩, hgen_fix⟩
  have hgenA_one : (genA.toLinearMap 1 : AcrisMod (p := p) 1) = xgen := by
    change AcrisMod.ofWittMod (p := p) ι 1 (1 : WittMod p k 1) * xgen = xgen
    rw [map_one, one_mul]
  obtain ⟨f₀, hf₀⟩ := hSE_surj genA
  let fMap : TcrisHom E P := f₀ - TcrisHom.map P S.π (τ f₀)
  have hf_ι : TcrisHom.map P S.ι fMap = genA := by
    change TcrisHom.map P S.ι (f₀ - TcrisHom.map P S.π (τ f₀)) = genA
    rw [map_sub, hf₀, (hSE_exact _).mpr ⟨τ f₀, rfl⟩, sub_zero]
  have hf_τ : τ fMap = 0 := by
    change τ (f₀ - TcrisHom.map P S.π (τ f₀)) = 0; rw [map_sub, hτ_sec, sub_self]
  have h1_fil : (1 : WittMod p k 1) ∈ A₂.fil s := by simp [A₂, FLModule.rankOneUnit]
  obtain ⟨e₀, he₀_fil, he₀_π⟩ : ∃ e₀ ∈ E.fil s, S.π.toLinearMap e₀ = (1 : WittMod p k 1) := by
    have hmem : (1 : WittMod p k 1) ∈ Submodule.map S.π.toLinearMap (E.fil s) := by
      rw [S.strict_π s]; exact h1_fil
    rcases hmem with ⟨e₀, he₀, hπ⟩; exact ⟨e₀, he₀, hπ⟩
  have hdiff_ker : E.divFrob s ⟨e₀, he₀_fil⟩ - u₂.val • e₀ ∈ LinearMap.ker S.π.toLinearMap := by
    rw [LinearMap.mem_ker, map_sub, map_smul, he₀_π]
    have hcomm := S.π.comm_divFrob s ⟨e₀, he₀_fil⟩
    change S.π.toLinearMap (E.divFrob s ⟨e₀, he₀_fil⟩) = A₂.divFrob s ⟨S.π.toLinearMap e₀, _⟩ at hcomm
    rw [hcomm]
    have hsub : (⟨S.π.toLinearMap e₀, S.π.map_fil s ⟨e₀, he₀_fil, rfl⟩⟩ : A₂.fil s) = ⟨1, h1_fil⟩ :=
      Subtype.ext he₀_π
    rw [hsub]
    simp [A₂, FLModule.rankOneUnit]
  rw [← S.exact] at hdiff_ker
  rcases hdiff_ker with ⟨a₀, ha₀⟩
  have ha₀_zero : a₀ = 0 := by
    by_contra ha₀_ne
    let c₀k : k := eq1 (u₁.inv * a₀)
    have hc₀k_ne : c₀k ≠ 0 := fun h0 => ha₀_ne (by
      have h1 : u₁.inv * a₀ = 0 := eq1.injective (h0.trans (map_zero eq1).symm)
      calc a₀ = u₁.val * (u₁.inv * a₀) := by rw [← mul_assoc, u₁.val_inv, one_mul]
        _ = 0 := by rw [h1, mul_zero])
    let c₀u : kˣ := Units.mk0 c₀k hc₀k_ne
    let lamW : (WittMod p k 1)ˣ := u₁⁻¹ * u₂
    let lamk : k := eq1 lamW.val
    let fe₀ : AcrisMod (p := p) 1 := fMap.toLinearMap e₀
    have hfe₀_fil : fe₀ ∈ AcrisMod.fil (p := p) 1 s := fMap.map_fil s (Nat.le_of_lt hs) ⟨e₀, he₀_fil, rfl⟩
    let y : AcrisMod (p := p) 1 := AcrisMod.mk 1 tα₁InvA * fe₀
    have hy_fil : y ∈ AcrisMod.fil (p := p) 1 s := Ideal.mul_mem_left _ _ hfe₀_fil
    have hdiv_fe₀ : AcrisMod.divFrob 1 s (Nat.le_of_lt hs) ⟨fe₀, hfe₀_fil⟩ -
        AcrisMod.ofWittMod (p := p) ι 1 u₂.val * fe₀ =
        AcrisMod.ofWittMod (p := p) ι 1 a₀ * xgen := by
      have hcomm : fMap.toLinearMap (E.divFrob s ⟨e₀, he₀_fil⟩) =
          AcrisMod.divFrob 1 s (Nat.le_of_lt hs) ⟨fe₀, hfe₀_fil⟩ :=
        fMap.comm_divFrob s (Nat.le_of_lt hs) ⟨e₀, he₀_fil⟩
      have hsub : fMap.toLinearMap (E.divFrob s ⟨e₀, he₀_fil⟩ - u₂.val • e₀) =
          fMap.toLinearMap (S.ι.toLinearMap a₀) := congrArg fMap.toLinearMap ha₀.symm
      rw [map_sub, map_smul] at hsub
      have hfι_a : fMap.toLinearMap (S.ι.toLinearMap a₀) = AcrisMod.ofWittMod (p := p) ι 1 a₀ * xgen := by
        have h1 : (TcrisHom.map P S.ι fMap).toLinearMap a₀ = genA.toLinearMap a₀ :=
          congrArg (fun t : TcrisHom A₁ P => t.toLinearMap a₀) hf_ι
        change fMap.toLinearMap (S.ι.toLinearMap a₀) = genA.toLinearMap a₀ at h1
        have ha1 : a₀ = a₀ • (1 : WittMod p k 1) := by rw [smul_eq_mul, mul_one]
        rw [h1, ha1, map_smul, hgenA_one, ← ha1]; rfl
      rw [hfι_a, hcomm] at hsub
      exact hsub
    have hdiv_y : AcrisMod.divFrob 1 s (Nat.le_of_lt hs) ⟨y, hy_fil⟩ -
        AcrisMod.ofWittMod (p := p) ι 1 lamW.val * y =
        AcrisMod.ofWittMod (p := p) ι 1 (u₁.inv * a₀) * AcrisMod.mk 1 (Acris.tPrim (p := p) ^ r) := by
      obtain ⟨fe_lift, hfe_pd, hfe_mk⟩ :=
        (AcrisMod.mem_fil_iff (p := p) 1 s fe₀).mp hfe₀_fil
      have hmul_pd : fe_lift * tα₁InvA ∈ Acris.pdFil (p := p) s :=
        Ideal.mul_mem_right _ _ hfe_pd
      have hy_sub : (⟨y, hy_fil⟩ : (AcrisMod.fil (p := p) 1 s).restrictScalars ℤ_[p]) =
          ⟨AcrisMod.mk 1 (fe_lift * tα₁InvA), Ideal.mem_map_of_mem (AcrisMod.mk (p := p) 1).toRingHom hmul_pd⟩ :=
        Subtype.ext (by dsimp only [y]; rw [map_mul, hfe_mk, mul_comm])
      have hfe_sub : (⟨fe₀, hfe₀_fil⟩ : (AcrisMod.fil (p := p) 1 s).restrictScalars ℤ_[p]) =
          ⟨AcrisMod.mk 1 fe_lift, Ideal.mem_map_of_mem (AcrisMod.mk (p := p) 1).toRingHom hfe_pd⟩ :=
        Subtype.ext hfe_mk.symm
      rw [hy_sub, AcrisMod.divFrob_mk 1 s (Nat.le_of_lt hs) ⟨fe_lift * tα₁InvA, hmul_pd⟩,
        Acris.divFrob_mul_right s (Nat.le_of_lt hs) ⟨fe_lift, hfe_pd⟩ tα₁InvA, map_mul]
      have hdiv_fe_eq : AcrisMod.mk 1 (Acris.divFrob s (Nat.le_of_lt hs) ⟨fe_lift, hfe_pd⟩) =
          AcrisMod.ofWittMod (p := p) ι 1 u₂.val * fe₀ + AcrisMod.ofWittMod (p := p) ι 1 a₀ * xgen := by
        have h1 := AcrisMod.divFrob_mk 1 s (Nat.le_of_lt hs) ⟨fe_lift, hfe_pd⟩
        rw [← hfe_sub] at h1; rw [← h1]; linear_combination hdiv_fe₀
      rw [hdiv_fe_eq]
      have hinv_frob : AcrisMod.mk (p := p) 1 (Acris.frob tα₁InvA) =
          AcrisMod.ofWittMod (p := p) ι 1 u₁.inv * AcrisMod.mk 1 tα₁InvA := by
        have h1 : AcrisMod.ofWittMod (p := p) ι 1 u₁.val * AcrisMod.mk 1 (Acris.frob tα₁InvA) =
            AcrisMod.mk 1 tα₁InvA := by
          rw [hu₁_mk, ← map_mul, mul_comm, htα₁Inv_frob]
        calc AcrisMod.mk (p := p) 1 (Acris.frob tα₁InvA)
            = (AcrisMod.ofWittMod (p := p) ι 1 u₁.inv * AcrisMod.ofWittMod (p := p) ι 1 u₁.val) *
                AcrisMod.mk 1 (Acris.frob tα₁InvA) := by rw [← map_mul, u₁.inv_val, map_one, one_mul]
          _ = AcrisMod.ofWittMod (p := p) ι 1 u₁.inv *
                (AcrisMod.ofWittMod (p := p) ι 1 u₁.val * AcrisMod.mk 1 (Acris.frob tα₁InvA)) := by ring
          _ = AcrisMod.ofWittMod (p := p) ι 1 u₁.inv * AcrisMod.mk 1 tα₁InvA := by rw [h1]
      rw [hinv_frob]
      have hlam_eq : AcrisMod.ofWittMod (p := p) ι 1 lamW.val =
          AcrisMod.ofWittMod (p := p) ι 1 u₁.inv * AcrisMod.ofWittMod (p := p) ι 1 u₂.val := by
        change AcrisMod.ofWittMod (p := p) ι 1 (u₁.inv * u₂.val) = _; rw [map_mul]
      have hprod_tα : AcrisMod.mk (p := p) 1 tα₁InvA * xgen = AcrisMod.mk 1 (Acris.tPrim (p := p) ^ r) := by
        dsimp only [xgen]; rw [← map_mul, ← mul_assoc, mul_comm tα₁InvA tα₁A, htα₁_inv, one_mul]
      rw [hlam_eq, map_mul]
      dsimp only [y]
      linear_combination (AcrisMod.ofWittMod (p := p) ι 1 u₁.inv * AcrisMod.ofWittMod (p := p) ι 1 a₀) * hprod_tα
    have hgal_y : ∀ g : Gp p, (∀ a : k, g • ι a = ι a) →
        AcrisMod.galAct (p := p) 1 g y = ((cyclotomicGp (p := p) g : ℤ_[p]) ^ r) • y := by
      intro g hg_fix
      obtain ⟨γ, hγ⟩ := hψ_K0 g hg_fix
      have hpow_g : (g • α₁.val * α₁.inv) ^ p = g • α₁.val * α₁.inv := by
        have h1 : (g • α₁.val) ^ (p - 1) = α₁.val ^ (p - 1) := by
          have hsp : (g • α₁.val) ^ (p - 1) = g • (α₁.val ^ (p - 1)) :=
            (map_pow (MulSemiringAction.toRingHom (Gp p) (OFlat (p := p)) g) α₁.val (p - 1)).symm
          rw [hsp, hα₁_pow, hg_fix]
        have h2 : (g • α₁.val * α₁.inv) ^ (p - 1) = 1 := by
          rw [mul_pow, h1, ← mul_pow, α₁.val_inv, one_pow]
        calc (g • α₁.val * α₁.inv) ^ p = (g • α₁.val * α₁.inv) ^ ((p - 1) + 1) := by rw [Nat.sub_add_cancel hp.out.pos]
          _ = (g • α₁.val * α₁.inv) ^ (p - 1) * (g • α₁.val * α₁.inv) := pow_succ _ _
          _ = g • α₁.val * α₁.inv := by rw [h2, one_mul]
      let K := FractionRing (OFlat (p := p))
      obtain ⟨m, hm⟩ := eq_natCast_of_pow_prime_eq_self (p := p) (algebraMap (OFlat (p := p)) K (g • α₁.val * α₁.inv))
        (by rw [← map_pow, hpow_g])
      have hm_mul : g • α₁.val = (m.val : OFlat (p := p)) * α₁.val := by
        have hmO : (m.val : OFlat (p := p)) = g • α₁.val * α₁.inv :=
          IsFractionRing.injective (OFlat (p := p)) K (by simpa using hm)
        calc g • α₁.val = (g • α₁.val * α₁.inv) * α₁.val := by rw [mul_assoc, α₁.inv_val, mul_one]
          _ = (m.val : OFlat (p := p)) * α₁.val := by rw [hmO]
      have htα_gal : AcrisMod.galAct 1 g (AcrisMod.mk 1 tα₁A) = m.val • AcrisMod.mk 1 tα₁A :=
        acrisMod_galAct_teichmuller_of_smul_nat g α₁.val m hm_mul
      set kC : ℕ := (PadicInt.toZModPow (p := p) 1 ((cyclotomicGp g : ℤ_[p]) ^ r)).val
      have hkC_eq : AcrisMod.mk (p := p) 1 (((cyclotomicGp g : ℤ_[p]) ^ r) • Acris.tPrim (p := p) ^ r) =
          kC • AcrisMod.mk (p := p) 1 (Acris.tPrim (p := p) ^ r) := by
        rw [map_smul, ← Nat.cast_smul_eq_nsmul ℤ_[p], ← sub_eq_zero, ← sub_smul]
        have hdvd : (p : ℤ_[p]) ∣ ((cyclotomicGp g : ℤ_[p]) ^ r - (kC : ℤ_[p])) := by
          have hker : ((cyclotomicGp g : ℤ_[p]) ^ r - (kC : ℤ_[p])) ∈ RingHom.ker (PadicInt.toZModPow (p := p) 1) := by
            rw [RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
          rw [PadicInt.ker_toZModPow (p := p) 1, Ideal.mem_span_singleton, pow_one] at hker; exact hker
        have hp0 : (p : AcrisMod (p := p) 1) = 0 := by simpa [pow_one] using AcrisMod.natCast_p_pow_eq_zero' (p := p) 1
        rcases hdvd with ⟨q, hq⟩
        rw [hq, mul_smul, Nat.cast_smul_eq_nsmul, nsmul_eq_mul, hp0, zero_mul]
      have hgenA_gal : TcrisHom.galAction A₁ P γ genA = m.val • (kC • genA) := by
        apply (TcrisHom.equivRankOneUnit P r hr u₁).injective
        apply Subtype.ext; apply Subtype.ext
        have hns : ∀ (n : ℕ) (h : TcrisHom A₁ P), (n • h).toLinearMap 1 = n • (h.toLinearMap 1) := by
          intro n h; induction n with
          | zero => simp; rfl
          | succ n ih => rw [succ_nsmul, succ_nsmul, ← ih]; rfl
        change AcrisMod.galAct 1 (ψ γ) (genA.toLinearMap 1) = (m.val • (kC • genA)).toLinearMap 1
        rw [hns, hns, hgenA_one, hγ]
        change AcrisMod.galAct 1 g (AcrisMod.mk 1 (tα₁A * Acris.tPrim (p := p) ^ r)) =
          m.val • (kC • AcrisMod.mk 1 (tα₁A * Acris.tPrim (p := p) ^ r))
        rw [map_mul (AcrisMod.mk (p := p) 1), map_mul (AcrisMod.galAct (p := p) 1 g),
          htα_gal, AcrisMod.galAct_mk, Acris.galAct_tPrim_pow r g, hkC_eq, smul_mul_assoc, mul_smul_comm]
      have hf_gal : TcrisHom.galAction E P γ fMap = m.val • (kC • fMap) := by
        apply sub_eq_zero.mp; apply hkill
        · rw [map_sub, TcrisHom.map_galAction, hf_ι, map_nsmul, map_nsmul, hf_ι, hgenA_gal, sub_self]
        · rw [map_sub, hτ_gal γ fMap, map_nsmul, map_nsmul, hf_τ, smul_zero, smul_zero, sub_zero, TcrisHom.galAction_zero]
      have hfe₀_gal : AcrisMod.galAct 1 g fe₀ = m.val • (kC • fe₀) := by
        have h1 := congrArg (fun t : TcrisHom E P => (t.toLinearMap e₀ : AcrisMod (p := p) 1)) hf_gal
        have hns : ∀ (n : ℕ) (h : TcrisHom E P), (n • h).toLinearMap e₀ = n • (h.toLinearMap e₀) := by
          intro n h; induction n with
          | zero => simp; rfl
          | succ n ih => rw [succ_nsmul, succ_nsmul, ← ih]; rfl
        rw [hns, hns] at h1
        change AcrisMod.galAct 1 (ψ γ) fe₀ = m.val • (kC • fe₀) at h1
        rwa [hγ] at h1
      have htαInv_gal : (m.val : AcrisMod (p := p) 1) * AcrisMod.galAct 1 g (AcrisMod.mk 1 tα₁InvA) =
          AcrisMod.mk 1 tα₁InvA := by
        have hprod1 : AcrisMod.mk (p := p) 1 tα₁A * AcrisMod.mk 1 tα₁InvA = 1 := by rw [← map_mul, htα₁_inv, map_one]
        have hprod2 : AcrisMod.mk (p := p) 1 tα₁InvA * AcrisMod.mk 1 tα₁A = 1 := by
          rw [← map_mul, mul_comm tα₁InvA tα₁A, htα₁_inv, map_one]
        have h1 : AcrisMod.galAct 1 g (AcrisMod.mk 1 tα₁A) * AcrisMod.galAct 1 g (AcrisMod.mk 1 tα₁InvA) = 1 := by
          rw [← map_mul (AcrisMod.galAct (p := p) 1 g), hprod1, map_one]
        rw [htα_gal, nsmul_eq_mul] at h1
        calc (m.val : AcrisMod (p := p) 1) * AcrisMod.galAct 1 g (AcrisMod.mk 1 tα₁InvA)
            = (AcrisMod.mk 1 tα₁InvA * AcrisMod.mk 1 tα₁A) *
                ((m.val : AcrisMod (p := p) 1) * AcrisMod.galAct 1 g (AcrisMod.mk 1 tα₁InvA)) := by rw [hprod2, one_mul]
          _ = AcrisMod.mk 1 tα₁InvA * (((m.val : AcrisMod (p := p) 1) * AcrisMod.mk 1 tα₁A) *
                AcrisMod.galAct 1 g (AcrisMod.mk 1 tα₁InvA)) := by ring
          _ = AcrisMod.mk 1 tα₁InvA := by rw [h1, mul_one]
      have hy_gal : AcrisMod.galAct 1 g y = kC • y := by
        have hm1 : AcrisMod.galAct 1 g y = AcrisMod.galAct 1 g (AcrisMod.mk 1 tα₁InvA) * AcrisMod.galAct 1 g fe₀ :=
          map_mul (AcrisMod.galAct (p := p) 1 g) (AcrisMod.mk 1 tα₁InvA) fe₀
        rw [hm1, hfe₀_gal, nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul]
        calc AcrisMod.galAct 1 g (AcrisMod.mk 1 tα₁InvA) * ((m.val : AcrisMod (p := p) 1) * ((kC : AcrisMod (p := p) 1) * fe₀))
            = (kC : AcrisMod (p := p) 1) * (((m.val : AcrisMod (p := p) 1) * AcrisMod.galAct 1 g (AcrisMod.mk 1 tα₁InvA)) * fe₀) := by ring
          _ = (kC : AcrisMod (p := p) 1) * y := by rw [htαInv_gal]
      have hkC_smul : kC • y = ((cyclotomicGp g : ℤ_[p]) ^ r) • y := by
        rw [← Nat.cast_smul_eq_nsmul ℤ_[p], ← sub_eq_zero, ← sub_smul]
        have hdvd : (p : ℤ_[p]) ∣ ((kC : ℤ_[p]) - (cyclotomicGp g : ℤ_[p]) ^ r) := by
          have hker : ((kC : ℤ_[p]) - (cyclotomicGp g : ℤ_[p]) ^ r) ∈ RingHom.ker (PadicInt.toZModPow (p := p) 1) := by
            rw [RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
          rw [PadicInt.ker_toZModPow (p := p) 1, Ideal.mem_span_singleton, pow_one] at hker; exact hker
        have hp0 : (p : AcrisMod (p := p) 1) = 0 := by simpa [pow_one] using AcrisMod.natCast_p_pow_eq_zero' (p := p) 1
        rcases hdvd with ⟨q, hq⟩
        rw [hq, mul_smul, Nat.cast_smul_eq_nsmul, nsmul_eq_mul, hp0, zero_mul]
      rw [hy_gal, hkC_smul]
    have hcW_ne : u₁.inv * a₀ ≠ 0 := fun h0 => ha₀_ne (by
      calc a₀ = u₁.val * (u₁.inv * a₀) := by rw [← mul_assoc, u₁.val_inv, one_mul]
        _ = 0 := by rw [h0, mul_zero])
    exact acrisMod_not_exists_divFrob_sub_unit_mul_tPrim_pow_of_lt hp5 ι ψ hfix hψ_K0 hrs hs
      lamW (u₁.inv * a₀) hcW_ne y hy_fil hdiv_y hgal_y
  have he₀_fix : E.divFrob s ⟨e₀, he₀_fil⟩ = u₂.val • e₀ := by
    have h1 := ha₀
    rw [ha₀_zero, map_zero] at h1
    exact sub_eq_zero.mp h1.symm
  exact rankOneUnit_splitOfFixed hs u₂ S e₀ he₀_fil he₀_π he₀_fix

/-! ### Section 2e: The Base Case `hBase_RR` (all Finite Fields `k`, `5 ≤ p`) -/

/-- **The Base Case `hBase_RR` over any Finite Field `k` (`5 ≤ p`):**
For all `r₁, r₂ < p - 1` and all units `u₁, u₂ : (WittMod p k 1)ˣ`, both `UnramIsFullOn`
and `UnramExt1Injective` hold for `(rankOneUnit r₁ u₁, rankOneUnit r₂ u₂)`. -/
theorem TcrisHom.unram_base_RR_finite
    (hp5 : 5 ≤ p)
    {k : Type*} [Field k] [CharP k p] [Fintype k]
    (ι : k →+* OFlat (p := p))
    {Γ : Type*} [Group Γ] (ψ : Γ →* Gp p)
    (hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x)
    (hψ_K0 : ∀ g : Gp p, (∀ x : k, g • ι x = ι x) → g ∈ Set.range ψ)
    (r₁ r₂ : ℕ) (hr₁ : r₁ < p - 1) (hr₂ : r₂ < p - 1)
    (u₁ u₂ : (@WittMod p ⟨hp.out⟩ k _ 1)ˣ) :
    letI : Fact p.Prime := ⟨hp.out⟩
    let P := AcrisModUnramTarget (p := p) ι 1 ψ hfix
    TcrisHom.UnramIsFullOn P
      (FLModule.rankOneUnit (WittMod p k 1) (WittMod.frob p k 1) p r₁ hr₁ u₁)
      (FLModule.rankOneUnit (WittMod p k 1) (WittMod.frob p k 1) p r₂ hr₂ u₂) ∧
    TcrisHom.UnramExt1Injective P
      (FLModule.rankOneUnit (WittMod p k 1) (WittMod.frob p k 1) p r₁ hr₁ u₁)
      (FLModule.rankOneUnit (WittMod p k 1) (WittMod.frob p k 1) p r₂ hr₂ u₂) := by
  have : Fact p.Prime := ⟨hp.out⟩
  refine ⟨TcrisHom.unram_isFullOn_rankOneUnit_finite ι ψ hfix hψ_K0 hr₁ hr₂ u₁ u₂, ?_⟩
  rcases lt_trichotomy r₁ r₂ with hlt | heq | hgt
  · exact TcrisHom.unram_ext1Injective_rankOneUnit_of_lt hlt hr₂ u₂ u₁
      (AcrisModUnramTarget (p := p) ι 1 ψ hfix)
  · subst heq
    exact TcrisHom.unram_ext1Injective_rankOneUnit_eq_finite ι ψ hfix hψ_K0 hr₁ u₂ u₁
  · exact TcrisHom.unram_ext1Injective_rankOneUnit_lt_finite hp5 ι ψ hfix hψ_K0 hgt hr₂ hr₁ u₂ u₁

/-- **Specialization of `unram_base_RR_finite` to `k = ZMod p` (`5 ≤ p`, surjective `ψ`):** -/
theorem TcrisHom.unram_base_RR_zmod
    (hp5 : 5 ≤ p)
    (ι : ZMod p →+* OFlat (p := p))
    {Γ : Type*} [Group Γ] (ψ : Γ →* Gp p)
    (hfix : ∀ (g : Γ) (x : ZMod p), ψ g • ι x = ι x)
    (hψ : Function.Surjective ψ)
    (r₁ r₂ : ℕ) (hr₁ : r₁ < p - 1) (hr₂ : r₂ < p - 1)
    (u₁ u₂ : (@WittMod p ⟨hp.out⟩ (ZMod p) _ 1)ˣ) :
    letI : Fact p.Prime := ⟨hp.out⟩
    let P := AcrisModUnramTarget (p := p) ι 1 ψ hfix
    TcrisHom.UnramIsFullOn P
      (FLModule.rankOneUnit (WittMod p (ZMod p) 1) (WittMod.frob p (ZMod p) 1) p r₁ hr₁ u₁)
      (FLModule.rankOneUnit (WittMod p (ZMod p) 1) (WittMod.frob p (ZMod p) 1) p r₂ hr₂ u₂) ∧
    TcrisHom.UnramExt1Injective P
      (FLModule.rankOneUnit (WittMod p (ZMod p) 1) (WittMod.frob p (ZMod p) 1) p r₁ hr₁ u₁)
      (FLModule.rankOneUnit (WittMod p (ZMod p) 1) (WittMod.frob p (ZMod p) 1) p r₂ hr₂ u₂) :=
  TcrisHom.unram_base_RR_finite hp5 ι ψ hfix (fun g _ => hψ g) r₁ r₂ hr₁ hr₂ u₁ u₂

end BaseRR

/-! ============================================================================================
## Section 3: Full Faithfulness on `HasRankOneUnitDevissageWitt`
## without `hFaith_sub` & `hBase_RR`, and Finite Galois Descent for Pure-Weight
## `hBase_RC`, `hBase_CR`, `hBase_CC`
============================================================================================ -/

section RankOneUnitDevissageAndGaloisDescent

variable {p : ℕ} [hp : ThePrime p]

/-- Dévissage by `FLModule.rankOneUnit` objects (closed under subsingleton, rank-1 unit twists,
and strict short exact sequences). Every `FLModule.pi` of rank-1 unit twists lies in this class. -/
inductive FLModule.HasRankOneUnitDevissageWitt.{u, v}
    {k : Type u} [Field k] [CharP k p] (hperf : Function.Surjective (frobenius k p)) :
    FLModule.{u, v} (@WittMod p ⟨hp.out⟩ k _ 1) (@WittMod.frob p ⟨hp.out⟩ k _ _ 1) p → Prop
  | zero (M : FLModule.{u, v} (@WittMod p ⟨hp.out⟩ k _ 1) (@WittMod.frob p ⟨hp.out⟩ k _ _ 1) p)
      (h : Subsingleton M.Carrier) : HasRankOneUnitDevissageWitt hperf M
  | rankOneUnit (M : FLModule.{u, v} (@WittMod p ⟨hp.out⟩ k _ 1) (@WittMod.frob p ⟨hp.out⟩ k _ _ 1) p)
      (r : ℕ) (hr : r < p - 1) (u : (@WittMod p ⟨hp.out⟩ k _ 1)ˣ)
      (e : FLModule.Iso M (FLModule.rankOneUnit (@WittMod p ⟨hp.out⟩ k _ 1) (@WittMod.frob p ⟨hp.out⟩ k _ _ 1) p r hr u)) :
      HasRankOneUnitDevissageWitt hperf M
  | ext {A E B : FLModule.{u, v} (@WittMod p ⟨hp.out⟩ k _ 1) (@WittMod.frob p ⟨hp.out⟩ k _ _ 1) p}
      (S : FLModule.StrictShortExact A E B)
      (hA : HasRankOneUnitDevissageWitt hperf A) (hB : HasRankOneUnitDevissageWitt hperf B) :
      HasRankOneUnitDevissageWitt hperf E

/-- Every `HasRankOneUnitDevissageWitt` object is in `HasCyclicSimpleDevissage`. -/
theorem FLModule.HasRankOneUnitDevissageWitt.toHasCyclicSimpleDevissage.{u, v}
    {k : Type u} [Field k] [CharP k p] {hperf : Function.Surjective (frobenius k p)}
    {M : FLModule.{u, v} (@WittMod p ⟨hp.out⟩ k _ 1) (@WittMod.frob p ⟨hp.out⟩ k _ _ 1) p}
    (hM : FLModule.HasRankOneUnitDevissageWitt (p := p) hperf M) :
    FLModule.HasCyclicSimpleDevissage (p := p) hperf M := by
  induction hM with
  | zero M h => exact FLModule.HasCyclicSimpleDevissage.zero M h
  | rankOneUnit M r hr u e => exact FLModule.HasCyclicSimpleDevissage.rankOneUnit M r hr u e
  | ext S _ _ ihA ihB => exact FLModule.HasCyclicSimpleDevissage.ext S ihA ihB

/-- Transport `HasRankOneUnitDevissageWitt` across an `FLModule.Iso`. -/
theorem FLModule.HasRankOneUnitDevissageWitt.of_iso.{u, v}
    {k : Type u} [Field k] [CharP k p] {hperf : Function.Surjective (frobenius k p)}
    {M N : FLModule.{u, v} (@WittMod p ⟨hp.out⟩ k _ 1) (@WittMod.frob p ⟨hp.out⟩ k _ _ 1) p}
    (e : FLModule.Iso M N) (hN : FLModule.HasRankOneUnitDevissageWitt (p := p) hperf N) :
    FLModule.HasRankOneUnitDevissageWitt (p := p) hperf M := by
  induction hN generalizing M with
  | zero N hsub =>
    exact FLModule.HasRankOneUnitDevissageWitt.zero M ⟨fun a b => by
      have h1 : e.hom.toLinearMap a = e.hom.toLinearMap b := hsub.elim _ _
      have ha : e.inv.toLinearMap (e.hom.toLinearMap a) = a :=
        congrArg (fun f : FLModule.Hom M M => f.toLinearMap a) e.inv_hom
      have hb : e.inv.toLinearMap (e.hom.toLinearMap b) = b :=
        congrArg (fun f : FLModule.Hom M M => f.toLinearMap b) e.inv_hom
      rw [← ha, ← hb, h1]⟩
  | rankOneUnit N r hr u eN =>
    exact FLModule.HasRankOneUnitDevissageWitt.rankOneUnit M r hr u
      ⟨eN.hom.comp e.hom, e.inv.comp eN.inv,
        FLModule.Hom.ext fun x => by
          have he : e.hom.toLinearMap (e.inv.toLinearMap (eN.inv.toLinearMap x)) = eN.inv.toLinearMap x :=
            congrArg (fun f : FLModule.Hom N N => f.toLinearMap (eN.inv.toLinearMap x)) e.hom_inv
          change eN.hom.toLinearMap (e.hom.toLinearMap (e.inv.toLinearMap (eN.inv.toLinearMap x))) = x
          rw [he]
          exact congrArg (fun f : FLModule.Hom _ _ => f.toLinearMap x) eN.hom_inv,
        FLModule.Hom.ext fun x => by
          have heN : eN.inv.toLinearMap (eN.hom.toLinearMap (e.hom.toLinearMap x)) = e.hom.toLinearMap x :=
            congrArg (fun f : FLModule.Hom N N => f.toLinearMap (e.hom.toLinearMap x)) eN.inv_hom
          change e.inv.toLinearMap (eN.inv.toLinearMap (eN.hom.toLinearMap (e.hom.toLinearMap x))) = x
          rw [heN]
          exact congrArg (fun f : FLModule.Hom M M => f.toLinearMap x) e.inv_hom⟩
  | @ext A E B S hA hB _ _ =>
    let S' : FLModule.StrictShortExact A M B :=
      { ι := e.inv.comp S.ι
        π := S.π.comp e.hom
        inj := fun a₁ a₂ h => S.inj (by
          have h1 := congrArg e.hom.toLinearMap h
          have he : ∀ x : E.Carrier, e.hom.toLinearMap (e.inv.toLinearMap x) = x := fun x =>
            congrArg (fun f : FLModule.Hom E E => f.toLinearMap x) e.hom_inv
          change e.hom.toLinearMap (e.inv.toLinearMap (S.ι.toLinearMap a₁)) =
            e.hom.toLinearMap (e.inv.toLinearMap (S.ι.toLinearMap a₂)) at h1
          rwa [he, he] at h1)
        surj := fun b => by
          obtain ⟨x, hx⟩ := S.surj b
          refine ⟨e.inv.toLinearMap x, ?_⟩
          have he : e.hom.toLinearMap (e.inv.toLinearMap x) = x :=
            congrArg (fun f : FLModule.Hom E E => f.toLinearMap x) e.hom_inv
          change S.π.toLinearMap (e.hom.toLinearMap (e.inv.toLinearMap x)) = b
          rw [he, hx]
        exact := by
          ext m
          constructor
          · rintro ⟨a, rfl⟩
            have he : e.hom.toLinearMap (e.inv.toLinearMap (S.ι.toLinearMap a)) = S.ι.toLinearMap a :=
              congrArg (fun f : FLModule.Hom E E => f.toLinearMap (S.ι.toLinearMap a)) e.hom_inv
            change S.π.toLinearMap (e.hom.toLinearMap (e.inv.toLinearMap (S.ι.toLinearMap a))) = 0
            rw [he]
            exact LinearMap.mem_ker.mp (S.exact ▸ ⟨a, rfl⟩)
          · intro hm
            have hker : e.hom.toLinearMap m ∈ LinearMap.ker S.π.toLinearMap := hm
            rw [← S.exact] at hker
            rcases hker with ⟨a, ha⟩
            refine ⟨a, ?_⟩
            have he : e.inv.toLinearMap (e.hom.toLinearMap m) = m :=
              congrArg (fun f : FLModule.Hom M M => f.toLinearMap m) e.inv_hom
            change e.inv.toLinearMap (S.ι.toLinearMap a) = m
            rw [ha, he]
        strict_ι := fun i => by
          ext m
          constructor
          · rintro ⟨a, ha, rfl⟩
            exact ⟨e.inv.map_fil i ⟨S.ι.toLinearMap a, S.ι.map_fil i ⟨a, ha, rfl⟩, rfl⟩, ⟨a, rfl⟩⟩
          · rintro ⟨hm_fil, ⟨a, ha_eq⟩⟩
            have h1 : e.hom.toLinearMap m ∈ E.fil i := e.hom.map_fil i ⟨m, hm_fil, rfl⟩
            have h2 : S.ι.toLinearMap a = e.hom.toLinearMap m := by
              have h3 := congrArg e.hom.toLinearMap ha_eq
              have he : e.hom.toLinearMap (e.inv.toLinearMap (S.ι.toLinearMap a)) = S.ι.toLinearMap a :=
                congrArg (fun f : FLModule.Hom E E => f.toLinearMap (S.ι.toLinearMap a)) e.hom_inv
              change e.hom.toLinearMap (e.inv.toLinearMap (S.ι.toLinearMap a)) = e.hom.toLinearMap m at h3
              rwa [he] at h3
            have hmem : e.hom.toLinearMap m ∈ Submodule.map S.ι.toLinearMap (A.fil i) := by
              rw [S.strict_ι i]; exact ⟨h1, ⟨a, h2⟩⟩
            rcases hmem with ⟨a', ha'_fil, ha'_eq⟩
            have haa' : a' = a := S.inj (ha'_eq.trans h2.symm)
            subst haa'
            exact ⟨a', ha'_fil, ha_eq⟩
        strict_π := fun i => by
          ext b
          constructor
          · rintro ⟨m, hm, rfl⟩
            exact S.π.map_fil i ⟨e.hom.toLinearMap m, e.hom.map_fil i ⟨m, hm, rfl⟩, rfl⟩
          · intro hb
            have hmem : b ∈ Submodule.map S.π.toLinearMap (E.fil i) := by
              rw [S.strict_π i]; exact hb
            rcases hmem with ⟨x, hx, hπx⟩
            refine ⟨e.inv.toLinearMap x, e.inv.map_fil i ⟨x, hx, rfl⟩, ?_⟩
            have he : e.hom.toLinearMap (e.inv.toLinearMap x) = x :=
              congrArg (fun f : FLModule.Hom E E => f.toLinearMap x) e.hom_inv
            change S.π.toLinearMap (e.hom.toLinearMap (e.inv.toLinearMap x)) = b
            rw [he, hπx] }
    exact FLModule.HasRankOneUnitDevissageWitt.ext S' hA hB

/-- Every finite direct product `FLModule.pi (fun j : Fin d => rankOneUnit (r j) (u j))`
has `HasRankOneUnitDevissageWitt`. -/
theorem FLModule.pi_rankOneUnit_hasRankOneUnitDevissage.{u}
    {k : Type u} [Field k] [CharP k p] (hperf : Function.Surjective (frobenius k p))
    (d : ℕ) (r : Fin d → ℕ) (hr : ∀ j : Fin d, r j < p - 1)
    (u : Fin d → (@WittMod p ⟨hp.out⟩ k _ 1)ˣ) :
    FLModule.HasRankOneUnitDevissageWitt (p := p) hperf
      (FLModule.pi fun j : Fin d =>
        FLModule.rankOneUnit (@WittMod p ⟨hp.out⟩ k _ 1) (@WittMod.frob p ⟨hp.out⟩ k _ _ 1) p (r j) (hr j) (u j)) := by
  induction d with
  | zero =>
    exact FLModule.HasRankOneUnitDevissageWitt.zero _ ⟨fun a b => funext fun j => Fin.elim0 j⟩
  | succ n ih =>
    let R := @WittMod p ⟨hp.out⟩ k _ 1
    let σ := @WittMod.frob p ⟨hp.out⟩ k _ _ 1
    let A := FLModule.rankOneUnit R σ p (r 0) (hr 0) (u 0)
    let E := FLModule.pi fun j : Fin (n + 1) => FLModule.rankOneUnit R σ p (r j) (hr j) (u j)
    let B := FLModule.pi fun j : Fin n => FLModule.rankOneUnit R σ p (r j.succ) (hr j.succ) (u j.succ)
    let S : FLModule.StrictShortExact A E B :=
      { ι :=
          { toLinearMap :=
              { toFun := fun a j => Fin.cases a (fun _ => 0) j
                map_add' := fun a₁ a₂ => funext fun j => Fin.cases rfl (fun _ => (add_zero 0).symm) j
                map_smul' := fun c a => funext fun j => Fin.cases rfl (fun _ => (smul_zero c).symm) j }
            map_fil := fun i => by
              rintro _ ⟨a, ha, rfl⟩ j _
              refine Fin.cases ha (fun _ => Submodule.zero_mem _) j
            comm_divFrob := fun i a => funext fun j => by
              refine Fin.cases rfl (fun k' => ?_) j
              have h0 : (⟨0, Submodule.zero_mem _⟩ : (FLModule.rankOneUnit R σ p (r k'.succ) (hr k'.succ) (u k'.succ)).fil i) = 0 :=
                Subtype.ext rfl
              exact (map_zero ((FLModule.rankOneUnit R σ p (r k'.succ) (hr k'.succ) (u k'.succ)).divFrob i)).symm }
        π :=
          { toLinearMap :=
              { toFun := fun v j => v j.succ
                map_add' := fun _ _ => rfl
                map_smul' := fun _ _ => rfl }
            map_fil := fun i => by
              rintro _ ⟨v, hv, rfl⟩ j _
              exact hv j.succ trivial
            comm_divFrob := fun _ _ => rfl }
        inj := fun a₁ a₂ h => congrFun h 0
        surj := fun w => ⟨Fin.cases 0 w, funext fun j => rfl⟩
        exact := by
          ext v
          constructor
          · rintro ⟨a, rfl⟩; exact funext fun j => rfl
          · intro hv
            refine ⟨v 0, funext fun j => ?_⟩
            refine Fin.cases rfl (fun k' => (congrFun hv k').symm) j
        strict_ι := fun i => by
          ext v
          constructor
          · rintro ⟨a, ha, rfl⟩
            exact ⟨fun j _ => Fin.cases ha (fun _ => Submodule.zero_mem _) j, ⟨a, rfl⟩⟩
          · rintro ⟨hv_fil, ⟨a, rfl⟩⟩
            exact ⟨a, hv_fil 0 trivial, rfl⟩
        strict_π := fun i => by
          ext w
          constructor
          · rintro ⟨v, hv, rfl⟩ j _; exact hv j.succ trivial
          · intro hw
            refine ⟨Fin.cases 0 w, fun j _ => Fin.cases (Submodule.zero_mem _) (fun k' => hw k' trivial) j,
              funext fun _ => rfl⟩ }
    exact FLModule.HasRankOneUnitDevissageWitt.ext S
      (FLModule.HasRankOneUnitDevissageWitt.rankOneUnit A (r 0) (hr 0) (u 0)
        ⟨FLModule.Hom.id A, FLModule.Hom.id A, FLModule.Hom.ext (fun _ => rfl), FLModule.Hom.ext (fun _ => rfl)⟩)
      (ih (fun j => r j.succ) (fun j => hr j.succ) (fun j => u j.succ))

/-- **`UnramIsFullOn` + `UnramExt1Injective` on `HasRankOneUnitDevissageWitt`
over any Finite Field `k` (`5 ≤ p`, no `hBase_*` hypotheses):** -/
theorem TcrisHom.isFullOn_and_ext1Injective_of_rankOneUnitDevissage_finite.{u, w}
    (hp5 : 5 ≤ p)
    {k : Type u} [Field k] [CharP k p] [Fintype k]
    (hperf : Function.Surjective (frobenius k p))
    (ι : k →+* OFlat (p := p))
    {Γ : Type w} [Group Γ] (ψ : Γ →* Gp p)
    (hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x)
    (hψ_K0 : ∀ g : Gp p, (∀ x : k, g • ι x = ι x) → g ∈ Set.range ψ)
    {M N : FLModule.{u, u} (@WittMod p ⟨hp.out⟩ k _ 1) (@WittMod.frob p ⟨hp.out⟩ k _ _ 1) p}
    (hM : FLModule.HasRankOneUnitDevissageWitt (p := p) hperf M)
    (hN : FLModule.HasRankOneUnitDevissageWitt (p := p) hperf N) :
    let P := AcrisModUnramTarget (p := p) ι 1 ψ hfix
    TcrisHom.UnramIsFullOn P M N ∧ TcrisHom.UnramExt1Injective.{u, u, w, 0} P M N := by
  let P := AcrisModUnramTarget (p := p) ι 1 ψ hfix
  induction hM generalizing N with
  | zero M hsub =>
    exact ⟨TcrisHom.unram_isFullOn_of_subsingleton_left P hsub,
           TcrisHom.unram_ext1Injective_of_subsingleton_left P hsub⟩
  | rankOneUnit M r₁ hr₁ u₁ eM =>
    have hM_dev : FLModule.HasCyclicSimpleDevissage (p := p) hperf M :=
      FLModule.HasCyclicSimpleDevissage.rankOneUnit M r₁ hr₁ u₁ eM
    induction hN with
    | zero N hsub =>
      exact ⟨TcrisHom.unram_isFullOn_of_subsingleton_right P hsub,
             TcrisHom.unram_ext1Injective_of_subsingleton_right P hsub⟩
    | rankOneUnit N r₂ hr₂ u₂ eN =>
      have hB := TcrisHom.unram_base_RR_finite hp5 ι ψ hfix hψ_K0 r₁ r₂ hr₁ hr₂ u₁ u₂
      exact ⟨TcrisHom.unram_isFullOn_of_iso P eM eN hB.1,
             TcrisHom.unram_ext1Injective_of_iso P eM eN hB.2⟩
    | @ext N₁ N N₂ SN hN₁ hN₂ ih₁ ih₂ =>
      obtain ⟨_, hSN_exact, hSN_surj⟩ :=
        TcrisHom.shortExact_unram_of_cyclicSimpleDevissage (p := p) hperf ι ψ hfix SN hN₂.toHasCyclicSimpleDevissage
      refine ⟨TcrisHom.unram_full_of_strictShortExact_right P SN hSN_exact hSN_surj ih₁.1 ih₂.1 ih₁.2,
        TcrisHom.unram_ext1Injective_of_strictShortExact_right P SN hSN_surj
          (fun S => TcrisHom.map_surjective_of_cyclicSimpleDevissage (p := p) hperf ι ψ hfix hM_dev S)
          ih₂.1 ih₁.2 ih₂.2⟩
  | @ext M₁ M M₂ SM hM₁ hM₂ ih₁ ih₂ =>
    have h1 := ih₁ hN
    have h2 := ih₂ hN
    have hM_dev : FLModule.HasCyclicSimpleDevissage (p := p) hperf M :=
      FLModule.HasCyclicSimpleDevissage.ext SM hM₁.toHasCyclicSimpleDevissage hM₂.toHasCyclicSimpleDevissage
    refine ⟨TcrisHom.unram_full_of_strictShortExact_left P SM h1.1 h2.1 h2.2,
      TcrisHom.unram_ext1Injective_of_strictShortExact_left P SM
        (fun S => TcrisHom.map_surjective_of_cyclicSimpleDevissage (p := p) hperf ι ψ hfix hM_dev S)
        h1.1 h1.2 h2.2⟩

/-- **Full Faithfulness & `Ext¹` Injectivity on `HasRankOneUnitDevissageWitt`
over any Finite Field `k` (`5 ≤ p`, no `hBase_*`, no `hFaith_sub`):** -/
theorem TcrisHom.full_faithful_unram_of_rankOneUnitDevissage_unconditional.{u, w}
    (hp5 : 5 ≤ p)
    {k : Type u} [Field k] [CharP k p] [Fintype k]
    (hperf : Function.Surjective (frobenius k p))
    (ι : k →+* OFlat (p := p))
    {Γ : Type w} [Group Γ] (ψ : Γ →* Gp p)
    (hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x)
    (hψ_K0 : ∀ g : Gp p, (∀ x : k, g • ι x = ι x) → g ∈ Set.range ψ)
    {M N : FLModule.{u, u} (@WittMod p ⟨hp.out⟩ k _ 1) (@WittMod.frob p ⟨hp.out⟩ k _ _ 1) p}
    (hM : FLModule.HasRankOneUnitDevissageWitt (p := p) hperf M)
    (hN : FLModule.HasRankOneUnitDevissageWitt (p := p) hperf N)
    (hM_fl : IsFiniteLength (@WittMod p ⟨hp.out⟩ k _ 1) M.Carrier)
    (hN_fl : IsFiniteLength (@WittMod p ⟨hp.out⟩ k _ 1) N.Carrier) :
    let P := AcrisModUnramTarget (p := p) ι 1 ψ hfix
    Function.Injective (TcrisHom.map P (M := M) (N := N)) ∧
    TcrisHom.UnramIsFullOn P M N ∧
    TcrisHom.UnramExt1Injective.{u, u, w, 0} P M N := by
  have hFE := TcrisHom.isFullOn_and_ext1Injective_of_rankOneUnitDevissage_finite hp5 hperf ι ψ hfix hψ_K0 hM hN
  exact ⟨TcrisHom.map_injective_unram_unconditional hperf ι ψ hfix hM_fl hN_fl, hFE.1, hFE.2⟩

/-- **`Ext1AndSubquotientClosure.full_faithful_unram_of_cyclicSimpleDevissage` without the hypotheses
`hFaith_sub` and `hBase_RR` (`5 ≤ p`, any Finite Field `k`):** -/
theorem TcrisHom.full_faithful_unram_of_cyclicSimpleDevissage_noFaithSub_noBaseRR.{u, w}
    (hp5 : 5 ≤ p)
    {k : Type u} [Field k] [CharP k p] [Fintype k]
    (hperf : Function.Surjective (frobenius k p))
    (ι : k →+* OFlat (p := p))
    {Γ : Type w} [Group Γ] (ψ : Γ →* Gp p)
    (hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x)
    (hψ_K0 : ∀ g : Gp p, (∀ x : k, g • ι x = ι x) → g ∈ Set.range ψ)
    (hBase_RC : ∀ (r₁ : ℕ) (hr₁ : r₁ < p - 1) (u₁ : (@WittMod p ⟨hp.out⟩ k _ 1)ˣ)
      (d₂ : ℕ) (hd₂ : 0 < d₂) (r₂ : Fin d₂ → ℕ) (hr₂ : ∀ j, r₂ j < p - 1) (u₂ : kˣ),
      letI : Fact p.Prime := ⟨hp.out⟩
      let P := AcrisModUnramTarget (p := p) ι 1 ψ hfix
      TcrisHom.UnramIsFullOn P
        (FLModule.rankOneUnit (WittMod p k 1) (WittMod.frob p k 1) p r₁ hr₁ u₁)
        (FLModule.cyclicSimpleWittModOne (p := p) k hperf d₂ hd₂ r₂ hr₂ u₂) ∧
      TcrisHom.UnramExt1Injective.{u, u, w, 0} P
        (FLModule.rankOneUnit (WittMod p k 1) (WittMod.frob p k 1) p r₁ hr₁ u₁)
        (FLModule.cyclicSimpleWittModOne (p := p) k hperf d₂ hd₂ r₂ hr₂ u₂))
    (hBase_CR : ∀ (d₁ : ℕ) (hd₁ : 0 < d₁) (r₁ : Fin d₁ → ℕ) (hr₁ : ∀ j, r₁ j < p - 1) (u₁ : kˣ)
      (r₂ : ℕ) (hr₂ : r₂ < p - 1) (u₂ : (@WittMod p ⟨hp.out⟩ k _ 1)ˣ),
      letI : Fact p.Prime := ⟨hp.out⟩
      let P := AcrisModUnramTarget (p := p) ι 1 ψ hfix
      TcrisHom.UnramIsFullOn P
        (FLModule.cyclicSimpleWittModOne (p := p) k hperf d₁ hd₁ r₁ hr₁ u₁)
        (FLModule.rankOneUnit (WittMod p k 1) (WittMod.frob p k 1) p r₂ hr₂ u₂) ∧
      TcrisHom.UnramExt1Injective.{u, u, w, 0} P
        (FLModule.cyclicSimpleWittModOne (p := p) k hperf d₁ hd₁ r₁ hr₁ u₁)
        (FLModule.rankOneUnit (WittMod p k 1) (WittMod.frob p k 1) p r₂ hr₂ u₂))
    (hBase_CC : ∀ (d₁ : ℕ) (hd₁ : 0 < d₁) (r₁ : Fin d₁ → ℕ) (hr₁ : ∀ j, r₁ j < p - 1) (u₁ : kˣ)
      (d₂ : ℕ) (hd₂ : 0 < d₂) (r₂ : Fin d₂ → ℕ) (hr₂ : ∀ j, r₂ j < p - 1) (u₂ : kˣ),
      letI : Fact p.Prime := ⟨hp.out⟩
      let P := AcrisModUnramTarget (p := p) ι 1 ψ hfix
      TcrisHom.UnramIsFullOn P
        (FLModule.cyclicSimpleWittModOne (p := p) k hperf d₁ hd₁ r₁ hr₁ u₁)
        (FLModule.cyclicSimpleWittModOne (p := p) k hperf d₂ hd₂ r₂ hr₂ u₂) ∧
      TcrisHom.UnramExt1Injective.{u, u, w, 0} P
        (FLModule.cyclicSimpleWittModOne (p := p) k hperf d₁ hd₁ r₁ hr₁ u₁)
        (FLModule.cyclicSimpleWittModOne (p := p) k hperf d₂ hd₂ r₂ hr₂ u₂))
    {M N : FLModule.{u, u} (@WittMod p ⟨hp.out⟩ k _ 1) (@WittMod.frob p ⟨hp.out⟩ k _ _ 1) p}
    (hM : FLModule.HasCyclicSimpleDevissage (p := p) hperf M)
    (hN : FLModule.HasCyclicSimpleDevissage (p := p) hperf N)
    (hM_fl : IsFiniteLength (@WittMod p ⟨hp.out⟩ k _ 1) M.Carrier)
    (hN_fl : IsFiniteLength (@WittMod p ⟨hp.out⟩ k _ 1) N.Carrier) :
    let P := AcrisModUnramTarget (p := p) ι 1 ψ hfix
    Function.Injective (TcrisHom.map P (M := M) (N := N)) ∧
    TcrisHom.UnramIsFullOn P M N ∧
    TcrisHom.UnramExt1Injective.{u, u, w, 0} P M N := by
  exact TcrisHom.full_faithful_unram_of_cyclicSimpleDevissage (p := p) hperf ι ψ hfix
    (TcrisHom.unram_base_RR_finite hp5 ι ψ hfix hψ_K0)
    hBase_RC hBase_CR hBase_CC hM hN hM_fl hN_fl (fun u₁ u₂ => by
      have : Fact p.Prime := ⟨hp.out⟩
      let hStrict := FLModule.Hom.isStrict_wittMod (p := p) hperf le_rfl hM_fl hN_fl (FLModule.Hom.sub u₁ u₂)
      let S := FLModule.range_coker_strictShortExactGeneral (σ := WittMod.frobEquiv p hperf 1)
        (FLModule.Hom.sub u₁ u₂) hStrict
      let I := FLModule.rangeOfStrict (σ := WittMod.frobEquiv p hperf 1) (FLModule.Hom.sub u₁ u₂) hStrict
      let C := FLModule.cokerOfStrictGeneral (σ := WittMod.frobEquiv p hperf 1) (FLModule.Hom.sub u₁ u₂) hStrict
      have hlen := S.length_eq
      have hN_top : Module.length (WittMod p k 1) N.Carrier ≠ ⊤ := Module.length_ne_top_iff.mpr hN_fl
      have hI_fl : IsFiniteLength (WittMod p k 1) I.Carrier :=
        Module.length_ne_top_iff.mp fun h => hN_top (by rw [hlen, h, top_add])
      have hC_fl : IsFiniteLength (WittMod p k 1) C.Carrier :=
        Module.length_ne_top_iff.mp fun h => hN_top (by rw [hlen, h, add_top])
      exact ⟨TcrisHom.map_surjective_unram_unconditional hperf ι ψ hfix hC_fl S,
             fun hnt => TcrisHom.nontrivial_unram_unconditional hperf ι ψ hfix hI_fl hnt⟩)

/-! ### Section 3b: Finite Galois Descent over Finite Fields `k ↪ k'` -/

/-- Every ring automorphism of a finite field `k'` of characteristic `p` is a power of Frobenius. -/
private lemma finiteField_ringEquiv_eq_pow_frobenius
    {k' : Type*} [Field k'] [CharP k' p] [Fintype k']
    (h : k' ≃+* k') : ∃ m : ℕ, ∀ x : k', h x = x ^ (p ^ m) := by
  classical
  have : Fact p.Prime := ⟨hp.out⟩
  obtain ⟨fP, _, hcard⟩ := FiniteField.card k' p
  let f' : ℕ := fP.val
  have hf' : 0 < f' := fP.pos
  -- Pick a cyclic generator `α : k'ˣ` of `k'ˣ` (`orderOf α = p ^ f' - 1`).
  obtain ⟨α, hα_gen⟩ := IsCyclic.exists_generator (α := k'ˣ)
  letI : Algebra (ZMod p) k' := ZMod.algebra k' p
  have hfinrank : Module.finrank (ZMod p) k' = f' := by
    have h1 : Nat.card k' = (Nat.card (ZMod p)) ^ Module.finrank (ZMod p) k' :=
      Module.natCard_eq_pow_finrank (K := ZMod p) (V := k')
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ZMod.card p, hcard] at h1
    exact (Nat.pow_right_injective hp.out.two_le h1).symm
  -- Consider the `f'` distinct Frobenius conjugates `α ^ (p ^ m)` for `m : Fin f'`.
  let conj : Fin f' → k' := fun m => α.val ^ (p ^ m.val)
  have hconj_inj : Function.Injective conj := by
    intro m₁ m₂ heq
    by_contra hne
    wlog hlt : m₁.val < m₂.val generalizing m₁ m₂
    · exact this heq.symm (Ne.symm hne) (by omega)
    have hpow_eq : (α ^ (p ^ m₁.val) : k'ˣ) = α ^ (p ^ m₂.val) := Units.ext (by simpa [conj] using heq)
    have hpow_one : α ^ (p ^ m₂.val - p ^ m₁.val) = 1 := by
      have hle : p ^ m₁.val ≤ p ^ m₂.val := Nat.pow_le_pow_right hp.out.pos (Nat.le_of_lt hlt)
      have hmul : α ^ (p ^ m₁.val) * α ^ (p ^ m₂.val - p ^ m₁.val) = α ^ (p ^ m₁.val) * 1 := by
        rw [← pow_add, Nat.add_sub_of_le hle, mul_one, hpow_eq]
      exact mul_left_cancel hmul
    have hord_dvd : orderOf α ∣ (p ^ m₂.val - p ^ m₁.val) := orderOf_dvd_of_pow_eq_one hpow_one
    have hord_eq : orderOf α = p ^ f' - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hα_gen, Nat.card_eq_fintype_card, Fintype.card_units, hcard]
    rw [hord_eq] at hord_dvd
    have hpos : 0 < p ^ m₂.val - p ^ m₁.val :=
      Nat.sub_pos_of_lt (Nat.pow_lt_pow_right hp.out.one_lt hlt)
    have hle_diff : p ^ f' - 1 ≤ p ^ m₂.val - p ^ m₁.val := Nat.le_of_dvd hpos hord_dvd
    have hm₂_le : p ^ m₂.val ≤ p ^ (f' - 1) := Nat.pow_le_pow_right hp.out.pos (by omega)
    have hpm1_ge : 1 ≤ p ^ m₁.val := Nat.one_le_pow _ _ hp.out.pos
    have hlt_pf : p ^ (f' - 1) < p ^ f' := Nat.pow_lt_pow_right hp.out.one_lt (by omega)
    omega
  -- All `f'` conjugates are roots of `minpoly (ZMod p) α.val`, whose degree is `≤ f'`.
  let μ := minpoly (ZMod p) α.val
  have hμ_int : IsIntegral (ZMod p) α.val := Algebra.IsIntegral.isIntegral α.val
  have hμ_ne : μ ≠ 0 := minpoly.ne_zero hμ_int
  have hμ_map_ne : μ.map (algebraMap (ZMod p) k') ≠ 0 :=
    Polynomial.map_ne_zero hμ_ne
  have hμ_deg : (μ.map (algebraMap (ZMod p) k')).natDegree ≤ f' := by
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap (ZMod p) k').injective]
    have h1 : (minpoly (ZMod p) α.val).natDegree ≤ Module.finrank (ZMod p) k' :=
      minpoly.natDegree_le α.val
    exact h1.trans_eq hfinrank
  have hμ_root_pow : ∀ m : ℕ, (μ.map (algebraMap (ZMod p) k')).eval (α.val ^ (p ^ m)) = 0 := by
    intro m
    have h0 : Polynomial.aeval α.val μ = 0 := minpoly.aeval (ZMod p) α.val
    have h1 : (μ.map (algebraMap (ZMod p) k')).eval α.val = 0 := by
      rwa [Polynomial.eval_map, ← Polynomial.aeval_def]
    have h2 := congrArg (iterateFrobenius k' p m) h1
    rw [map_zero, Polynomial.eval_eq_sum_range, map_sum] at h2
    rw [Polynomial.eval_eq_sum_range]
    convert h2 using 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow, iterateFrobenius_def, iterateFrobenius_def, Polynomial.coeff_map]
    congr 1
    rw [← map_pow]
    have hz : (μ.coeff i) ^ (p ^ m) = μ.coeff i := by
      clear h2
      induction m with
      | zero => simp
      | succ n ih => rw [pow_succ, pow_mul, ih, ZMod.pow_card]
    rw [hz]
  have hS_sub : Finset.univ.image conj ⊆ (μ.map (algebraMap (ZMod p) k')).roots.toFinset := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨m, _, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hμ_map_ne, Polynomial.IsRoot.def]
    exact hμ_root_pow m.val
  have hS_eq : Finset.univ.image conj = (μ.map (algebraMap (ZMod p) k')).roots.toFinset := by
    apply Finset.eq_of_subset_of_card_le hS_sub
    rw [Finset.card_image_of_injective _ hconj_inj, Finset.card_univ, Fintype.card_fin]
    exact le_trans (Multiset.toFinset_card_le _) (le_trans (Polynomial.card_roots' _) hμ_deg)
  -- `h α.val` is also a root of `μ.map (algebraMap (ZMod p) k')`.
  have hh_root : h α.val ∈ (μ.map (algebraMap (ZMod p) k')).roots.toFinset := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hμ_map_ne, Polynomial.IsRoot.def]
    have h1 : (μ.map (algebraMap (ZMod p) k')).eval α.val = 0 := by
      have := minpoly.aeval (ZMod p) α.val
      rwa [Polynomial.aeval_def, ← Polynomial.eval_map] at this
    have h2 := congrArg h h1
    rw [map_zero, Polynomial.eval_eq_sum_range, map_sum] at h2
    rw [Polynomial.eval_eq_sum_range]
    convert h2 using 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow, Polynomial.coeff_map]
    congr 1
    have hmap_zmod : ∀ z : ZMod p, h (algebraMap (ZMod p) k' z) = algebraMap (ZMod p) k' z := fun z => by
      have hz : z = (z.val : ZMod p) := (ZMod.natCast_zmod_val z).symm
      rw [hz, map_natCast, map_natCast]
    exact (hmap_zmod (μ.coeff i)).symm
  rw [← hS_eq] at hh_root
  rcases Finset.mem_image.mp hh_root with ⟨m, _, hm⟩
  refine ⟨m.val, fun x => ?_⟩
  by_cases hx0 : x = 0
  · subst hx0; rw [map_zero, zero_pow (pow_ne_zero m.val hp.out.ne_zero)]
  · let ux : k'ˣ := Units.mk0 x hx0
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp (hα_gen ux)
    have hxn : x = (α.val : k') ^ n := by
      have h1 := congrArg (fun u : k'ˣ => (u : k')) hn
      simpa [ux] using h1.symm
    rw [hxn, map_zpow₀, ← hm, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]

/-- Fixed-field characterization for any finite extension of finite fields `k ↪ k'`:
if `x : k'` is fixed by all `h : k' ≃ₐ[k] k'`, then `x ∈ Set.range (algebraMap k k')`. -/
private lemma finiteField_fixed_eq_range_algebraMap
    {k k' : Type*} [Field k] [CharP k p] [Fintype k]
    [Field k'] [CharP k' p] [Fintype k'] [Algebra k k']
    (x : k') (hfix : ∀ h : k' ≃ₐ[k] k', h x = x) :
    ∃ a : k, algebraMap k k' a = x := by
  classical
  have : Fact p.Prime := ⟨hp.out⟩
  obtain ⟨fP, _, hcard⟩ := FiniteField.card k p
  let f : ℕ := fP.val
  have hf : 0 < f := fP.pos
  -- `Frob_k(y) = y ^ (p ^ f)` is a `k`-algebra automorphism of `k'`.
  let frobK_hom : k' →+* k' := iterateFrobenius k' p f
  have hfrobK_bij : Function.Bijective frobK_hom :=
    ⟨frobK_hom.injective, Finite.surjective_of_injective frobK_hom.injective⟩
  let frobK : k' ≃ₐ[k] k' :=
    AlgEquiv.ofBijective
      { toRingHom := frobK_hom
        commutes' := fun a => by
          change (algebraMap k k' a) ^ (p ^ f) = algebraMap k k' a
          rw [← map_pow, ← hcard, FiniteField.pow_card] }
      hfrobK_bij
  have hx_pow : x ^ (p ^ f) = x := hfix frobK
  let Q : Polynomial k' := Polynomial.X ^ (p ^ f) - Polynomial.X
  have hQ_ne : Q ≠ 0 := by
    intro h0
    have hc := congrArg (fun P : Polynomial k' => P.coeff (p ^ f)) h0
    have hgt1 : 1 < p ^ f := one_lt_pow₀ hp.out.one_lt (by omega)
    have hne1 : p ^ f ≠ 1 := Nat.ne_of_gt hgt1
    simp [Q, Polynomial.coeff_X_pow, Polynomial.coeff_X, hne1, hne1.symm] at hc
  have hQ_deg : Q.natDegree ≤ p ^ f :=
    le_trans (Polynomial.natDegree_sub_le _ _)
      (max_le (Polynomial.natDegree_X_pow_le _) (le_trans Polynomial.natDegree_X_le (Nat.one_le_pow _ _ hp.out.pos)))
  let S : Finset k' := Finset.univ.image (algebraMap k k')
  have hS_card : S.card = p ^ f := by
    rw [Finset.card_image_of_injective _ (algebraMap k k').injective, Finset.card_univ, hcard]
  have hS_sub : S ⊆ Q.roots.toFinset := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨a, _, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ_ne, Polynomial.IsRoot.def]
    simp only [Q, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, sub_eq_zero]
    rw [← map_pow, ← hcard, FiniteField.pow_card]
  have hS_eq : S = Q.roots.toFinset :=
    Finset.eq_of_subset_of_card_le hS_sub
      (le_trans (Multiset.toFinset_card_le _) (le_trans (Polynomial.card_roots' Q) (by rw [hS_card]; exact hQ_deg)))
  have hx_mem : x ∈ S := by
    rw [hS_eq, Multiset.mem_toFinset, Polynomial.mem_roots hQ_ne, Polynomial.IsRoot.def]
    simp [Q, hx_pow]
  rcases Finset.mem_image.mp hx_mem with ⟨a, _, ha⟩
  exact ⟨a, ha⟩

/-- Extend any `ι : k →+* OFlat` along a finite field extension `k ↪ k'` to `ι' : k' →+* OFlat`. -/
private lemma exists_ringHom_finiteExt_oflat
    {k k' : Type*} [Field k] [CharP k p] [Fintype k]
    [Field k'] [CharP k' p] [Fintype k'] [Algebra k k']
    (ι : k →+* OFlat (p := p)) :
    ∃ ι' : k' →+* OFlat (p := p), ∀ x : k, ι' (algebraMap k k' x) = ι x := by
  obtain ⟨ιBar, hιBar⟩ := exists_ringHom_algClosure_oflat (p := p) ι
  let j : k' →ₐ[k] AlgebraicClosure k := IsAlgClosed.lift
  refine ⟨ιBar.comp j.toRingHom, fun x => ?_⟩
  change ιBar (j (algebraMap k k' x)) = ι x
  rw [j.commutes]
  exact congrArg (fun f : k →+* OFlat (p := p) => f x) hιBar

/-- Transport `FLPeriodTarget` along a ring equivalence `e : R ≃+* S` compatible with Frobenius. -/
private def flPeriodTarget_equiv
    {R S : Type*} [CommRing R] [CommRing S] {σR : R →+* R} {σS : S →+* S} {q : ℕ}
    {Γ : Type*} [Group Γ]
    (e : R ≃+* S) (hσ : ∀ r : R, e (σR r) = σS (e r))
    (P : FLPeriodTarget R σR q Γ) :
    FLPeriodTarget S σS q Γ :=
  P.restrictScalars e.symm.toRingHom fun s => by
    apply e.injective
    change e (e.symm (σS s)) = e (σR (e.symm s))
    rw [e.apply_symm_apply, hσ, e.apply_symm_apply]

/-- Every finite module over a ring has finite length. -/
private lemma isFiniteLength_of_finite_carrier
    (R : Type*) [Ring R] (M : Type*) [AddCommGroup M] [Module R M] [Finite M] :
    IsFiniteLength R M :=
  isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨isNoetherian_of_finite R M, isArtinian_of_finite⟩

/-- A finite-length vector space over a finite field is finite. -/
private lemma finite_of_isFiniteLength_finiteField
    {k : Type*} [Field k] [Finite k] {V : Type*} [AddCommGroup V] [Module k V]
    (hfl : IsFiniteLength k V) : Finite V := by
  have hnoeth : IsNoetherian k V := (isFiniteLength_iff_isNoetherian_isArtinian.mp hfl).1
  have hfin : Module.Finite k V := Module.finite_def.mpr (IsNoetherian.noetherian ⊤)
  exact Module.finite_of_finite k

/-- Retraction `ρ : k' →ₗ[k] k` with `ρ 1 = 1` for any field extension `k ↪ k'`. -/
private lemma galoisDescent_hret {k k' : Type*} [Field k] [Field k'] [Algebra k k'] :
    ∃ ρ : k' →ₗ[k] k, ρ 1 = 1 := by
  let S1 : Submodule k k' := Submodule.span k {(1 : k')}
  obtain ⟨T1, hST⟩ := Submodule.exists_isCompl S1
  let pS : k' →ₗ[k] S1 := Submodule.linearProjOfIsCompl S1 T1 hST
  have h1_mem : (1 : k') ∈ S1 := Submodule.subset_span (Set.mem_singleton 1)
  let coord : S1 →ₗ[k] k :=
    { toFun := fun v => (Submodule.mem_span_singleton.mp v.2).choose
      map_add' := fun v w => by
        have hv : algebraMap k k' (Submodule.mem_span_singleton.mp v.2).choose = v.1 := by
          simpa [Algebra.smul_def, mul_one] using (Submodule.mem_span_singleton.mp v.2).choose_spec
        have hw : algebraMap k k' (Submodule.mem_span_singleton.mp w.2).choose = w.1 := by
          simpa [Algebra.smul_def, mul_one] using (Submodule.mem_span_singleton.mp w.2).choose_spec
        have hvw : algebraMap k k' (Submodule.mem_span_singleton.mp (v + w).2).choose = v.1 + w.1 := by
          simpa [Algebra.smul_def, mul_one] using (Submodule.mem_span_singleton.mp (v + w).2).choose_spec
        exact (algebraMap k k').injective (by rw [map_add, hvw, hv, hw])
      map_smul' := fun c v => by
        have hv : algebraMap k k' (Submodule.mem_span_singleton.mp v.2).choose = v.1 := by
          simpa [Algebra.smul_def, mul_one] using (Submodule.mem_span_singleton.mp v.2).choose_spec
        have hcv : algebraMap k k' (Submodule.mem_span_singleton.mp (c • v).2).choose = algebraMap k k' c * v.1 := by
          simpa [Algebra.smul_def, mul_one] using (Submodule.mem_span_singleton.mp (c • v).2).choose_spec
        exact (algebraMap k k').injective (by
          change algebraMap k k' (Submodule.mem_span_singleton.mp (c • v).2).choose =
            algebraMap k k' (c * (Submodule.mem_span_singleton.mp v.2).choose)
          rw [map_mul, hcv, hv]) }
  refine ⟨coord.comp pS, ?_⟩
  have hp1 : pS 1 = ⟨1, h1_mem⟩ := Submodule.linearProjOfIsCompl_apply_left hST ⟨1, h1_mem⟩
  change coord (pS 1) = 1
  rw [hp1]
  have hspec : algebraMap k k' (Submodule.mem_span_singleton.mp h1_mem).choose = 1 := by
    simpa [Algebra.smul_def, mul_one] using (Submodule.mem_span_singleton.mp h1_mem).choose_spec
  exact (algebraMap k k').injective (hspec.trans (map_one (algebraMap k k')).symm)

/-- Fixed-vector descent `(k' ⊗[k] X)^Gal(k'/k) = 1 ⊗ X` for any finite extension of finite fields `k ↪ k'`. -/
private lemma galoisDescent_hfixed.{u}
    {k k' : Type u} [Field k] [CharP k p] [Fintype k]
    [Field k'] [CharP k' p] [Fintype k'] [Algebra k k']
    (X : FLModule.{u, u} k (frobenius k p) p) (z : k' ⊗[k] X.Carrier)
    (hz : ∀ h : k' ≃ₐ[k] k', LinearMap.rTensor X.Carrier h.toLinearMap z = z) :
    ∃ y : X.Carrier, (1 : k') ⊗ₜ[k] y = z := by
  classical
  let b := Module.Basis.ofVectorSpace k X.Carrier
  let eT : (k' ⊗[k] X.Carrier) ≃ₗ[k] (Module.Basis.ofVectorSpaceIndex k X.Carrier →₀ k') :=
    (TensorProduct.congr (LinearEquiv.refl k k') b.repr).trans
      ((TensorProduct.finsuppRight k k k' k _).trans
        (Finsupp.mapRange.linearEquiv (TensorProduct.rid k k')))
  have heT_tmul : ∀ (c : k') (x : X.Carrier) (i : Module.Basis.ofVectorSpaceIndex k X.Carrier),
      eT (c ⊗ₜ[k] x) i = algebraMap k k' (b.repr x i) * c := fun c x i => by
    simp only [eT, LinearEquiv.trans_apply, TensorProduct.congr_tmul, LinearEquiv.refl_apply,
      TensorProduct.finsuppRight_apply_tmul, Finsupp.mapRange.linearEquiv_apply,
      Finsupp.mapRange_apply, Finsupp.sum_apply, Finsupp.single_apply]
    rw [Finsupp.sum_ite_eq' (b.repr x) i (fun _ a => c ⊗ₜ[k] a)]
    split_ifs with h0
    · simp [TensorProduct.rid_tmul, Algebra.smul_def]
    · simp [Finsupp.notMem_support_iff.mp h0]
  let fz : Module.Basis.ofVectorSpaceIndex k X.Carrier →₀ k' := eT z
  have hfz_fix : ∀ (i : Module.Basis.ofVectorSpaceIndex k X.Carrier) (h : k' ≃ₐ[k] k'), h (fz i) = fz i := by
    intro i h
    have hcomm : ∀ w : k' ⊗[k] X.Carrier,
        eT (LinearMap.rTensor X.Carrier h.toLinearMap w) i = h (eT w i) := by
      intro w
      induction w using TensorProduct.inductionOn with
      | tmul c x =>
        change eT ((h c) ⊗ₜ[k] x) i = h (eT (c ⊗ₜ[k] x) i)
        rw [heT_tmul, heT_tmul, map_mul, AlgEquiv.commutes]
      | add w₁ w₂ hw₁ hw₂ => rw [map_add, map_add, Finsupp.add_apply, hw₁, hw₂, map_add, Finsupp.add_apply, map_add]
    rw [← hcomm z, hz h]
  have hex_k : ∀ i, ∃ a : k, algebraMap k k' a = fz i := fun i =>
    finiteField_fixed_eq_range_algebraMap (p := p) (fz i) (hfz_fix i)
  let ak : Module.Basis.ofVectorSpaceIndex k X.Carrier →₀ k :=
    Finsupp.onFinset fz.support (fun i => if hi : i ∈ fz.support then (hex_k i).choose else 0) (by
      intro i hi
      by_contra hnot
      exact hi (dif_neg hnot))
  have hak_eq : ∀ i, algebraMap k k' (ak i) = fz i := fun i => by
    dsimp only [ak]
    rw [Finsupp.onFinset_apply]
    by_cases hi : i ∈ fz.support
    · rw [dif_pos hi]; exact (hex_k i).choose_spec
    · rw [dif_neg hi, map_zero]; exact (Finsupp.notMem_support_iff.mp hi).symm
  refine ⟨b.repr.symm ak, eT.injective (Finsupp.ext fun i => ?_)⟩
  rw [heT_tmul, LinearEquiv.apply_symm_apply, mul_one]
  exact hak_eq i

/-- Galois action on base-changed `FLModule` filtration and `divFrob`. -/
private lemma galoisDescent_rTensor_fil.{u}
    {k k' : Type u} [Field k] [CharP k p] [Field k'] [CharP k' p] [Algebra k k']
    (hσ : ∀ c : k, algebraMap k k' (frobenius k p c) = frobenius k' p (algebraMap k k' c))
    (Z : FLModule.{u, u} k (frobenius k p) p) (h' : k' ≃ₐ[k] k') (i : ℕ)
    {z : (Z.baseChange k' (frobenius k' p) hσ).Carrier}
    (hz : z ∈ (Z.baseChange k' (frobenius k' p) hσ).fil i) :
    LinearMap.rTensor Z.Carrier h'.toLinearMap z ∈ (Z.baseChange k' (frobenius k' p) hσ).fil i := by
  rcases hz with ⟨u, hu⟩
  subst hu
  refine ⟨LinearMap.rTensor (Z.fil i) h'.toLinearMap u, ?_⟩
  induction u using TensorProduct.inductionOn with
  | tmul c x => rfl
  | add u₁ u₂ hu₁ hu₂ => rw [map_add, map_add, map_add, map_add, hu₁, hu₂]

private lemma galoisDescent_rTensor_divFrob.{u}
    {k k' : Type u} [Field k] [CharP k p] [Field k'] [CharP k' p] [Algebra k k']
    (hσ : ∀ c : k, algebraMap k k' (frobenius k p c) = frobenius k' p (algebraMap k k' c))
    (Z : FLModule.{u, u} k (frobenius k p) p) (h' : k' ≃ₐ[k] k') (i : ℕ)
    (z : (Z.baseChange k' (frobenius k' p) hσ).fil i) :
    LinearMap.rTensor Z.Carrier h'.toLinearMap ((Z.baseChange k' (frobenius k' p) hσ).divFrob i z) =
      (Z.baseChange k' (frobenius k' p) hσ).divFrob i
        ⟨LinearMap.rTensor Z.Carrier h'.toLinearMap z.1, galoisDescent_rTensor_fil hσ Z h' i z.2⟩ := by
  have htmul : ∀ (c : k') (x : Z.fil i)
      (hm : c ⊗ₜ[k] x.1 ∈ (Z.baseChange k' (frobenius k' p) hσ).fil i),
      (Z.baseChange k' (frobenius k' p) hσ).divFrob i ⟨c ⊗ₜ[k] x.1, hm⟩ =
        (frobenius k' p c) ⊗ₜ[k] (Z.divFrob i x) := fun c x hm => by
    have hinj : Function.Injective (LinearMap.baseChange k' (Z.fil i).subtype) :=
      Module.Flat.lTensor_preserves_injective_linearMap (Z.fil i).subtype Subtype.val_injective
    have hsub : (⟨c ⊗ₜ[k] x.1, hm⟩ : (Z.baseChange k' (frobenius k' p) hσ).fil i) =
        LinearEquiv.ofInjective (LinearMap.baseChange k' (Z.fil i).subtype) hinj (c ⊗ₜ[k] x) :=
      Subtype.ext rfl
    rw [hsub]
    dsimp only [FLModule.baseChange, LinearMap.comp_apply]
    have hsym := LinearEquiv.symm_apply_apply
      (LinearEquiv.ofInjective (LinearMap.baseChange k' (Z.fil i).subtype) hinj) (c ⊗ₜ[k] x)
    exact (congrArg _ hsym).trans rfl
  rcases z with ⟨z, ⟨u, hu⟩⟩
  subst hu
  induction u using TensorProduct.inductionOn with
  | tmul c x =>
    have hm1 : c ⊗ₜ[k] x.1 ∈ (Z.baseChange k' (frobenius k' p) hσ).fil i := ⟨c ⊗ₜ[k] x, rfl⟩
    have hm2 : (h' c) ⊗ₜ[k] x.1 ∈ (Z.baseChange k' (frobenius k' p) hσ).fil i := ⟨(h' c) ⊗ₜ[k] x, rfl⟩
    change LinearMap.rTensor Z.Carrier h'.toLinearMap
        ((Z.baseChange k' (frobenius k' p) hσ).divFrob i ⟨c ⊗ₜ[k] x.1, hm1⟩) =
      (Z.baseChange k' (frobenius k' p) hσ).divFrob i ⟨(h' c) ⊗ₜ[k] x.1, hm2⟩
    rw [htmul c x hm1, htmul (h' c) x hm2]
    change (h' (frobenius k' p c)) ⊗ₜ[k] (Z.divFrob i x) = (frobenius k' p (h' c)) ⊗ₜ[k] (Z.divFrob i x)
    congr 1; simp [frobenius_def, map_pow]
  | add u₁ u₂ hu₁ hu₂ =>
    have hm₁ : LinearMap.baseChange k' (Z.fil i).subtype u₁ ∈ (Z.baseChange k' (frobenius k' p) hσ).fil i := ⟨u₁, rfl⟩
    have hm₂ : LinearMap.baseChange k' (Z.fil i).subtype u₂ ∈ (Z.baseChange k' (frobenius k' p) hσ).fil i := ⟨u₂, rfl⟩
    have hm₁₂ : LinearMap.baseChange k' (Z.fil i).subtype (u₁ + u₂) ∈ (Z.baseChange k' (frobenius k' p) hσ).fil i :=
      ⟨u₁ + u₂, rfl⟩
    have h1 : (⟨LinearMap.baseChange k' (Z.fil i).subtype (u₁ + u₂), hm₁₂⟩ :
          (Z.baseChange k' (frobenius k' p) hσ).fil i) =
        ⟨_, hm₁⟩ + ⟨_, hm₂⟩ := Subtype.ext (map_add _ _ _)
    have h2 : (⟨LinearMap.rTensor Z.Carrier h'.toLinearMap (LinearMap.baseChange k' (Z.fil i).subtype (u₁ + u₂)),
          galoisDescent_rTensor_fil hσ Z h' i hm₁₂⟩ : (Z.baseChange k' (frobenius k' p) hσ).fil i) =
        ⟨_, galoisDescent_rTensor_fil hσ Z h' i hm₁⟩ +
        ⟨_, galoisDescent_rTensor_fil hσ Z h' i hm₂⟩ := by
      apply Subtype.ext
      change LinearMap.rTensor Z.Carrier h'.toLinearMap (LinearMap.baseChange k' (Z.fil i).subtype (u₁ + u₂)) =
        LinearMap.rTensor Z.Carrier h'.toLinearMap (LinearMap.baseChange k' (Z.fil i).subtype u₁) +
        LinearMap.rTensor Z.Carrier h'.toLinearMap (LinearMap.baseChange k' (Z.fil i).subtype u₂)
      rw [map_add, map_add]
    change LinearMap.rTensor Z.Carrier h'.toLinearMap
        ((Z.baseChange k' (frobenius k' p) hσ).divFrob i ⟨LinearMap.baseChange k' (Z.fil i).subtype (u₁ + u₂), hm₁₂⟩) =
      (Z.baseChange k' (frobenius k' p) hσ).divFrob i
        ⟨LinearMap.rTensor Z.Carrier h'.toLinearMap (LinearMap.baseChange k' (Z.fil i).subtype (u₁ + u₂)),
          galoisDescent_rTensor_fil hσ Z h' i hm₁₂⟩
    rw [h1, h2, map_add, map_add, map_add]
    exact congrArg₂ (· + ·) hu₁ hu₂

/-- Transport `TcrisHom` across a ring equivalence `e : R ≃+* k`. -/
private def tcrisEquiv_restrictEquiv.{u, v, w}
    {R k : Type u} [CommRing R] [CommRing k]
    {σR : R →+* R} {σk : k →+* k} (e : R ≃+* k) (hσ : ∀ r, e (σR r) = σk (e r))
    (hsurj : Function.Surjective σk)
    {Γ : Type w} [Group Γ] (P : FLPeriodTarget.{u, w, v} R σR p Γ)
    (X : FLModule.{u, u} k σk p) :
    TcrisHom (X.restrictScalars e.toRingHom hσ hsurj) P ≃+
      TcrisHom X (flPeriodTarget_equiv e hσ P) :=
  let XW := X.restrictScalars e.toRingHom hσ hsurj
  { toFun := fun t =>
      { toLinearMap :=
          { toFun := t.toLinearMap
            map_add' := t.toLinearMap.map_add'
            map_smul' := fun c x => by
              let xW : XW.Carrier := x
              have hsm : t.toLinearMap ((e.symm c : R) • xW) = (e.symm c : R) • t.toLinearMap xW :=
                t.toLinearMap.map_smul (e.symm c) xW
              have hcx : (e.symm c : R) • xW = c • x := by
                change (e (e.symm c)) • x = c • x; rw [e.apply_symm_apply]
              rw [hcx] at hsm
              exact hsm }
        map_fil := fun i hi => t.map_fil i hi
        comm_divFrob := fun i hi x => t.comm_divFrob i hi x }
    invFun := fun t =>
      { toLinearMap :=
          { toFun := t.toLinearMap
            map_add' := t.toLinearMap.map_add'
            map_smul' := fun w (xW : XW.Carrier) => by
              let x : X.Carrier := xW
              let tx : P.Carrier := t.toLinearMap x
              have h1 : t.toLinearMap ((e w) • x) = (e w) • t.toLinearMap x :=
                t.toLinearMap.map_smul (e w) x
              change t.toLinearMap ((e w) • x) = (e.symm (e w) : R) • tx at h1
              rw [e.symm_apply_apply] at h1
              exact h1 }
        map_fil := fun i hi => t.map_fil i hi
        comm_divFrob := fun i hi x => t.comm_divFrob i hi x }
    left_inv := fun _ => by ext _; rfl
    right_inv := fun _ => by ext _; rfl
    map_add' := fun _ _ => by ext _; rfl }

/-- Compatibility of `AcrisMod.ofWittMod` along `k ↪ k'`. -/
private lemma ofWitt_compat_finiteExt.{u}
    {k k' : Type u} [Field k] [CharP k p] [Fintype k]
    [Field k'] [CharP k' p] [Fintype k'] [Algebra k k']
    (ι : k →+* OFlat (p := p)) (ι' : k' →+* OFlat (p := p))
    (hι' : ∀ x : k, ι' (algebraMap k k' x) = ι x)
    (hperf : Function.Surjective (frobenius k p))
    (hperf' : Function.Surjective (frobenius k' p)) (a : k) :
    AcrisMod.ofWittMod (p := p) ι' 1 ((WittMod.equivModOne p hperf').symm (algebraMap k k' a)) =
      AcrisMod.ofWittMod (p := p) ι 1 ((WittMod.equivModOne p hperf).symm a) := by
  let eq1 : WittMod p k 1 ≃+* k := WittMod.equivModOne p hperf
  let eq1' : WittMod p k' 1 ≃+* k' := WittMod.equivModOne p hperf'
  have h1 : eq1'.symm (algebraMap k k' a) = WittMod.mk p k' 1 (WittVector.teichmuller p (algebraMap k k' a)) := by
    apply eq1'.injective; rw [eq1'.apply_symm_apply, WittMod.equivModOne_mk, WittVector.teichmuller_coeff_zero]
  have h2 : eq1.symm a = WittMod.mk p k 1 (WittVector.teichmuller p a) := by
    apply eq1.injective; rw [eq1.apply_symm_apply, WittMod.equivModOne_mk, WittVector.teichmuller_coeff_zero]
  rw [h1, h2, AcrisMod.ofWittMod_mk, AcrisMod.ofWittMod_mk]
  congr 1
  change Acris.ofAinf (WittVector.map ι' (WittVector.teichmuller p (algebraMap k k' a))) =
    Acris.ofAinf (WittVector.map ι (WittVector.teichmuller p a))
  rw [WittVector.map_teichmuller, WittVector.map_teichmuller, hι' a]

/-- Canonical identification `TcrisHom (X.baseChange k' ...) Pk' ≃+ TcrisHom X Pk` for finite extension `k ↪ k'`. -/
private def bcEquiv_finiteExt.{u}
    {k k' : Type u} [Field k] [CharP k p] [Fintype k]
    [Field k'] [CharP k' p] [Fintype k'] [Algebra k k']
    (ι : k →+* OFlat (p := p)) (ι' : k' →+* OFlat (p := p))
    (hι' : ∀ x : k, ι' (algebraMap k k' x) = ι x)
    {Γ Γ' : Type} [Group Γ] [Group Γ']
    (ψ : Γ →* Gp p) (hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x)
    (ψ' : Γ' →* Gp p) (hfix' : ∀ (g : Γ') (x : k'), ψ' g • ι' x = ι' x)
    (hσ : ∀ c : k, algebraMap k k' (frobenius k p c) = frobenius k' p (algebraMap k k' c))
    (X : FLModule.{u, u} k (frobenius k p) p) :
    let hperf : Function.Surjective (frobenius k p) := Finite.surjective_of_injective (frobenius_inj k p)
    let hperf' : Function.Surjective (frobenius k' p) := Finite.surjective_of_injective (frobenius_inj k' p)
    let Pk := flPeriodTarget_equiv (WittMod.equivModOne p hperf) (WittMod.equivModOne_frob p hperf)
      (AcrisModUnramTarget (p := p) ι 1 ψ hfix)
    let Pk' := flPeriodTarget_equiv (WittMod.equivModOne p hperf') (WittMod.equivModOne_frob p hperf')
      (AcrisModUnramTarget (p := p) ι' 1 ψ' hfix')
    TcrisHom (X.baseChange k' (frobenius k' p) hσ) Pk' ≃+ TcrisHom X Pk :=
  let hperf : Function.Surjective (frobenius k p) := Finite.surjective_of_injective (frobenius_inj k p)
  let hperf' : Function.Surjective (frobenius k' p) := Finite.surjective_of_injective (frobenius_inj k' p)
  let eq1 : WittMod p k 1 ≃+* k := WittMod.equivModOne p hperf
  let eq1' : WittMod p k' 1 ≃+* k' := WittMod.equivModOne p hperf'
  let Pk := flPeriodTarget_equiv eq1 (WittMod.equivModOne_frob p hperf) (AcrisModUnramTarget (p := p) ι 1 ψ hfix)
  let Pk' := flPeriodTarget_equiv eq1' (WittMod.equivModOne_frob p hperf') (AcrisModUnramTarget (p := p) ι' 1 ψ' hfix')
  (TcrisHom.baseChangeEquiv hσ X Pk').trans
    { toFun := fun t =>
        { toLinearMap :=
            { toFun := t.toLinearMap
              map_add' := t.toLinearMap.map_add'
              map_smul' := fun a x => by
                have h1 := t.toLinearMap.map_smul a x
                let tx : AcrisMod (p := p) 1 := t.toLinearMap x
                change t.toLinearMap (a • x) = AcrisMod.ofWittMod (p := p) ι' 1 (eq1'.symm (algebraMap k k' a)) * tx at h1
                change t.toLinearMap (a • x) = AcrisMod.ofWittMod (p := p) ι 1 (eq1.symm a) * tx
                rwa [ofWitt_compat_finiteExt ι ι' hι' hperf hperf' a] at h1 }
          map_fil := fun i hi => by
            rintro _ ⟨x, hx, rfl⟩
            have h1 : (t.toLinearMap x : AcrisMod (p := p) 1) ∈ (AcrisMod.fil (p := p) 1 i : Set (AcrisMod (p := p) 1)) :=
              SetLike.mem_coe.mpr (t.map_fil i hi ⟨x, hx, rfl⟩)
            exact SetLike.mem_coe.mp h1
          comm_divFrob := fun i hi x => by
            have hc : (t.toLinearMap (X.divFrob i x) : AcrisMod (p := p) 1) =
                AcrisMod.divFrob (p := p) 1 i hi ⟨t.toLinearMap x.1, SetLike.mem_coe.mpr (t.map_fil i hi ⟨x.1, x.2, rfl⟩)⟩ :=
              t.comm_divFrob i hi x
            exact hc }
      invFun := fun t =>
        { toLinearMap :=
            { toFun := t.toLinearMap
              map_add' := t.toLinearMap.map_add'
              map_smul' := fun a x => by
                have h1 := t.toLinearMap.map_smul a x
                let tx : AcrisMod (p := p) 1 := t.toLinearMap x
                change t.toLinearMap (a • x) = AcrisMod.ofWittMod (p := p) ι 1 (eq1.symm a) * tx at h1
                change t.toLinearMap (a • x) = AcrisMod.ofWittMod (p := p) ι' 1 (eq1'.symm (algebraMap k k' a)) * tx
                rwa [ofWitt_compat_finiteExt ι ι' hι' hperf hperf' a] }
          map_fil := fun i hi => by
            rintro _ ⟨x, hx, rfl⟩
            have h1 : (t.toLinearMap x : AcrisMod (p := p) 1) ∈ (AcrisMod.fil (p := p) 1 i : Set (AcrisMod (p := p) 1)) :=
              SetLike.mem_coe.mpr (t.map_fil i hi ⟨x, hx, rfl⟩)
            exact SetLike.mem_coe.mp h1
          comm_divFrob := fun i hi x => by
            have hc : (t.toLinearMap (X.divFrob i x) : AcrisMod (p := p) 1) =
                AcrisMod.divFrob (p := p) 1 i hi ⟨t.toLinearMap x.1, SetLike.mem_coe.mpr (t.map_fil i hi ⟨x.1, x.2, rfl⟩)⟩ :=
              t.comm_divFrob i hi x
            exact hc }
      left_inv := fun _ => by ext _; rfl
      right_inv := fun _ => by ext _; rfl
      map_add' := fun _ _ => by ext _; rfl }

/-- Conjugation of `u' : FLModule.Hom X' Y'` by `h : k' ≃ₐ[k] k'`. -/
private def galoisDescent_conj_hom_def.{u}
    {k k' : Type u} [Field k] [CharP k p] [Field k'] [CharP k' p] [Algebra k k']
    (hσ : ∀ c : k, algebraMap k k' (frobenius k p c) = frobenius k' p (algebraMap k k' c))
    (X Y : FLModule.{u, u} k (frobenius k p) p)
    (h : k' ≃ₐ[k] k')
    (u' : FLModule.Hom (X.baseChange k' (frobenius k' p) hσ) (Y.baseChange k' (frobenius k' p) hσ)) :
    FLModule.Hom (X.baseChange k' (frobenius k' p) hσ) (Y.baseChange k' (frobenius k' p) hσ) :=
  let X' := X.baseChange k' (frobenius k' p) hσ
  let Y' := Y.baseChange k' (frobenius k' p) hσ
  let rXinv : X'.Carrier →ₗ[k] X'.Carrier := LinearMap.rTensor X.Carrier h⁻¹.toLinearMap
  let rY : Y'.Carrier →ₗ[k] Y'.Carrier := LinearMap.rTensor Y.Carrier h.toLinearMap
  { toLinearMap :=
      { toFun := fun z => rY (u'.toLinearMap (rXinv z))
        map_add' := fun z₁ z₂ => by rw [map_add, map_add, map_add]
        map_smul' := fun c z => by
          have h1 : rXinv (c • z) = (h⁻¹ c) • rXinv z := by
            induction z using TensorProduct.inductionOn with
            | tmul c' x => change (h⁻¹ (c * c')) ⊗ₜ[k] x = (h⁻¹ c * h⁻¹ c') ⊗ₜ[k] x; rw [map_mul]
            | add z₁ z₂ hz₁ hz₂ => rw [smul_add, map_add, hz₁, hz₂, map_add, smul_add]
          have h2 : ∀ w : Y'.Carrier, rY ((h⁻¹ c) • w) = c • rY w := fun w => by
            induction w using TensorProduct.inductionOn with
            | tmul c' y =>
              change (h (h⁻¹ c * c')) ⊗ₜ[k] y = (c * h c') ⊗ₜ[k] y
              have hhinv : h (h⁻¹ c) = c := h.apply_symm_apply c
              rw [map_mul, hhinv]
            | add w₁ w₂ hw₁ hw₂ => rw [smul_add, map_add, hw₁, hw₂, map_add, smul_add]
          rw [h1, map_smul, h2]; rfl }
    map_fil := fun i => by
      rintro _ ⟨z, hz, rfl⟩
      exact galoisDescent_rTensor_fil hσ Y h i (u'.map_fil i ⟨rXinv z, galoisDescent_rTensor_fil hσ X h⁻¹ i hz, rfl⟩)
    comm_divFrob := fun i z => by
      change rY (u'.toLinearMap (rXinv (X'.divFrob i z))) = Y'.divFrob i ⟨rY (u'.toLinearMap (rXinv z.1)), _⟩
      rw [galoisDescent_rTensor_divFrob hσ X h⁻¹ i z, u'.comm_divFrob i ⟨rXinv z.1, galoisDescent_rTensor_fil hσ X h⁻¹ i z.2⟩,
        galoisDescent_rTensor_divFrob hσ Y h i ⟨u'.toLinearMap (rXinv z.1), u'.map_fil i ⟨rXinv z.1, galoisDescent_rTensor_fil hσ X h⁻¹ i z.2, rfl⟩⟩] }

/-- Conjugation of any `u' : FLModule.Hom X' Y'` by `h : k' ≃ₐ[k] k'`, and its effect on `TcrisHom.map`. -/
private lemma galoisDescent_conj_hom.{u}
    {k k' : Type u} [Field k] [CharP k p] [Fintype k]
    [Field k'] [CharP k' p] [Fintype k'] [Algebra k k']
    (ι : k →+* OFlat (p := p)) (ι' : k' →+* OFlat (p := p))
    (hι' : ∀ x : k, ι' (algebraMap k k' x) = ι x)
    {Γ Γ' : Type} [Group Γ] [Group Γ']
    (ψ : Γ →* Gp p) (hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x)
    (ψ' : Γ' →* Gp p) (hfix' : ∀ (g : Γ') (x : k'), ψ' g • ι' x = ι' x)
    (hσ : ∀ c : k, algebraMap k k' (frobenius k p c) = frobenius k' p (algebraMap k k' c))
    (hlift_H : ∀ h : k' ≃ₐ[k] k', ∃ γ : Γ, ∀ x : k', (ψ γ) • ι' x = ι' (h x))
    (X Y : FLModule.{u, u} k (frobenius k p) p)
    (h : k' ≃ₐ[k] k')
    (u' : FLModule.Hom (X.baseChange k' (frobenius k' p) hσ) (Y.baseChange k' (frobenius k' p) hσ)) :
    letI : Fact p.Prime := ⟨hp.out⟩
    let hperf : Function.Surjective (frobenius k p) := Finite.surjective_of_injective (frobenius_inj k p)
    let hperf' : Function.Surjective (frobenius k' p) := Finite.surjective_of_injective (frobenius_inj k' p)
    let Pk := flPeriodTarget_equiv (WittMod.equivModOne p hperf) (WittMod.equivModOne_frob p hperf)
      (AcrisModUnramTarget (p := p) ι 1 ψ hfix)
    let Pk' := flPeriodTarget_equiv (WittMod.equivModOne p hperf') (WittMod.equivModOne_frob p hperf')
      (AcrisModUnramTarget (p := p) ι' 1 ψ' hfix')
    let bcX := bcEquiv_finiteExt (p := p) ι ι' hι' ψ hfix ψ' hfix' hσ X
    let bcY := bcEquiv_finiteExt (p := p) ι ι' hι' ψ hfix ψ' hfix' hσ Y
    ∃ u'h : FLModule.Hom (X.baseChange k' (frobenius k' p) hσ) (Y.baseChange k' (frobenius k' p) hσ),
      (∀ z, u'h.toLinearMap (LinearMap.rTensor X.Carrier h.toLinearMap z) =
        LinearMap.rTensor Y.Carrier h.toLinearMap (u'.toLinearMap z)) ∧
      (∀ (α : TcrisHom Y Pk →+ TcrisHom X Pk),
        TcrisHom.UnramIsGaloisEquiv Pk α →
        TcrisHom.map Pk' u' = bcX.symm.toAddMonoidHom.comp (α.comp bcY.toAddMonoidHom) →
        TcrisHom.map Pk' u'h = bcX.symm.toAddMonoidHom.comp (α.comp bcY.toAddMonoidHom)) := by
  have : Fact p.Prime := ⟨hp.out⟩
  let hperf : Function.Surjective (frobenius k p) := Finite.surjective_of_injective (frobenius_inj k p)
  let hperf' : Function.Surjective (frobenius k' p) := Finite.surjective_of_injective (frobenius_inj k' p)
  let eq1' : WittMod p k' 1 ≃+* k' := WittMod.equivModOne p hperf'
  let Pk := flPeriodTarget_equiv (WittMod.equivModOne p hperf) (WittMod.equivModOne_frob p hperf)
    (AcrisModUnramTarget (p := p) ι 1 ψ hfix)
  let Pk' := flPeriodTarget_equiv eq1' (WittMod.equivModOne_frob p hperf')
    (AcrisModUnramTarget (p := p) ι' 1 ψ' hfix')
  let bcX := bcEquiv_finiteExt (p := p) ι ι' hι' ψ hfix ψ' hfix' hσ X
  let bcY := bcEquiv_finiteExt (p := p) ι ι' hι' ψ hfix ψ' hfix' hσ Y
  let X' := X.baseChange k' (frobenius k' p) hσ
  let Y' := Y.baseChange k' (frobenius k' p) hσ
  let rX : X'.Carrier →ₗ[k] X'.Carrier := LinearMap.rTensor X.Carrier h.toLinearMap
  let rXinv : X'.Carrier →ₗ[k] X'.Carrier := LinearMap.rTensor X.Carrier h⁻¹.toLinearMap
  let rY : Y'.Carrier →ₗ[k] Y'.Carrier := LinearMap.rTensor Y.Carrier h.toLinearMap
  have hbcX_symm_one : ∀ (t : TcrisHom X Pk) (x : X.Carrier),
      (bcX.symm t).toLinearMap ((1 : k') ⊗ₜ[k] x) = t.toLinearMap x := fun t x =>
    congrArg (fun f : TcrisHom X Pk => f.toLinearMap x) (bcX.apply_symm_apply t)
  have hbcY_symm_one : ∀ (t : TcrisHom Y Pk) (y : Y.Carrier),
      (bcY.symm t).toLinearMap ((1 : k') ⊗ₜ[k] y) = t.toLinearMap y := fun t y =>
    congrArg (fun f : TcrisHom Y Pk => f.toLinearMap y) (bcY.apply_symm_apply t)
  have hbcY_symm_tmul : ∀ (t : TcrisHom Y Pk) (c : k') (y : Y.Carrier),
      (id ((bcY.symm t).toLinearMap (c ⊗ₜ[k] y)) : AcrisMod (p := p) 1) =
        AcrisMod.ofWittMod (p := p) ι' 1 (eq1'.symm c) * (id (t.toLinearMap y) : AcrisMod (p := p) 1) := fun t c y => by
    have h1 : c ⊗ₜ[k] y = c • ((1 : k') ⊗ₜ[k] y) := by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    let v : AcrisMod (p := p) 1 := (bcY.symm t).toLinearMap ((1 : k') ⊗ₜ[k] y)
    let w : AcrisMod (p := p) 1 := t.toLinearMap y
    have hv : v = w := hbcY_symm_one t y
    have h2 : (id ((bcY.symm t).toLinearMap (c • ((1 : k') ⊗ₜ[k] y))) : AcrisMod (p := p) 1) =
        AcrisMod.ofWittMod (p := p) ι' 1 (eq1'.symm c) * v :=
      (bcY.symm t).toLinearMap.map_smul c ((1 : k') ⊗ₜ[k] y)
    change (id ((bcY.symm t).toLinearMap (c ⊗ₜ[k] y)) : AcrisMod (p := p) 1) =
      AcrisMod.ofWittMod (p := p) ι' 1 (eq1'.symm c) * w
    rw [h1, h2, hv]
  have hrX_inv : ∀ z, rXinv (rX z) = z := fun z => by
    induction z using TensorProduct.inductionOn with
    | tmul c x =>
      change (h⁻¹ (h c)) ⊗ₜ[k] x = c ⊗ₜ[k] x
      have : h⁻¹ (h c) = c := h.symm_apply_apply c
      rw [this]
    | add z₁ z₂ hz₁ hz₂ => rw [map_add, map_add, hz₁, hz₂]
  let u'h : FLModule.Hom X' Y' := galoisDescent_conj_hom_def hσ X Y h u'
  refine ⟨u'h, fun z => by change rY (u'.toLinearMap (rXinv (rX z))) = rY (u'.toLinearMap z); rw [hrX_inv], ?_⟩
  intro α hα_gal hu'_eq
  obtain ⟨γ_h, hγ_h⟩ := hlift_H h
  have hgal_c : ∀ c : k', AcrisMod.galAct (p := p) 1 (ψ γ_h) (AcrisMod.ofWittMod (p := p) ι' 1 (eq1'.symm c)) =
      AcrisMod.ofWittMod (p := p) ι' 1 (eq1'.symm (h c)) := by
    intro c
    have hc1 : eq1'.symm c = WittMod.mk p k' 1 (WittVector.teichmuller p c) := by
      apply eq1'.injective; rw [eq1'.apply_symm_apply, WittMod.equivModOne_mk, WittVector.teichmuller_coeff_zero]
    have hc2 : eq1'.symm (h c) = WittMod.mk p k' 1 (WittVector.teichmuller p (h c)) := by
      apply eq1'.injective; rw [eq1'.apply_symm_apply, WittMod.equivModOne_mk, WittVector.teichmuller_coeff_zero]
    rw [hc1, hc2, AcrisMod.ofWittMod_mk, AcrisMod.ofWittMod_mk, AcrisMod.galAct_mk]
    congr 1
    change Acris.galAct (ψ γ_h) (Acris.ofAinf (WittVector.map ι' (WittVector.teichmuller p c))) =
      Acris.ofAinf (WittVector.map ι' (WittVector.teichmuller p (h c)))
    rw [WittVector.map_teichmuller, WittVector.map_teichmuller, Acris.galAct, Acris.act_ofAinf]
    congr 1; ext m
    change (ψ γ_h) • (WittVector.teichmuller p (ι' c)).coeff m = (WittVector.teichmuller p (ι' (h c))).coeff m
    rcases m with _ | m
    · rw [WittVector.teichmuller_coeff_zero, WittVector.teichmuller_coeff_zero, hγ_h c]
    · rw [WittVector.teichmuller_coeff_pos p _ (m + 1) (Nat.succ_pos m),
        WittVector.teichmuller_coeff_pos p _ (m + 1) (Nat.succ_pos m), smul_zero]
  have hcancel : ∀ v : AcrisMod (p := p) 1,
      AcrisMod.galAct (p := p) 1 (ψ γ_h) (AcrisMod.galAct (p := p) 1 (ψ γ_h⁻¹) v) = v := by
    intro v
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (I := Ideal.span {(p : Acris (p := p)) ^ 1}) v
    have ha' : AcrisMod.mk (p := p) 1 a = v := ha
    rw [← ha', AcrisMod.galAct_mk, AcrisMod.galAct_mk]
    congr 1
    change Acris.act (1, ψ γ_h) (Acris.act (1, ψ γ_h⁻¹) a) = a
    have hmul : Acris.act ((1, ψ γ_h) * (1, ψ γ_h⁻¹)) a = Acris.act (1, ψ γ_h) (Acris.act (1, ψ γ_h⁻¹) a) := by
      rw [Acris.act_mul]; rfl
    rw [← hmul]
    have h1 : ((1, ψ γ_h) : FrobGal (p := p)) * (1, ψ γ_h⁻¹) = 1 := by
      ext <;> simp [← map_mul]
    rw [h1, Acris.act_one]; rfl
  have hact_bc : ∀ (t' : TcrisHom Y' Pk') (w : Y'.Carrier),
      t'.toLinearMap (rY w) =
        AcrisMod.galAct (p := p) 1 (ψ γ_h)
          ((bcY.symm (TcrisHom.galAction Y Pk γ_h⁻¹ (bcY t'))).toLinearMap w) := by
    intro t' w
    induction w using TensorProduct.inductionOn with
    | tmul c y =>
      let z0 : AcrisMod (p := p) 1 := t'.toLinearMap ((1 : k') ⊗ₜ[k] y)
      have htmul := hbcY_symm_tmul (TcrisHom.galAction Y Pk γ_h⁻¹ (bcY t')) c y
      change ((bcY.symm (TcrisHom.galAction Y Pk γ_h⁻¹ (bcY t'))).toLinearMap (c ⊗ₜ[k] y) : AcrisMod (p := p) 1) =
        AcrisMod.ofWittMod (p := p) ι' 1 (eq1'.symm c) * AcrisMod.galAct (p := p) 1 (ψ γ_h⁻¹) z0 at htmul
      change t'.toLinearMap ((h c) ⊗ₜ[k] y) =
        AcrisMod.galAct (p := p) 1 (ψ γ_h)
          ((bcY.symm (TcrisHom.galAction Y Pk γ_h⁻¹ (bcY t'))).toLinearMap (c ⊗ₜ[k] y))
      rw [htmul, map_mul, hgal_c c, hcancel z0]
      have htm : (h c) ⊗ₜ[k] y = (h c) • ((1 : k') ⊗ₜ[k] y) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [htm, t'.toLinearMap.map_smul]; rfl
    | add w₁ w₂ hw₁ hw₂ =>
      let f : Y'.Carrier →ₗ[k'] Pk'.Carrier := (bcY.symm (TcrisHom.galAction Y Pk γ_h⁻¹ (bcY t'))).toLinearMap
      let v₁ : AcrisMod (p := p) 1 := f w₁
      let v₂ : AcrisMod (p := p) 1 := f w₂
      let v₁₂ : AcrisMod (p := p) 1 := f (w₁ + w₂)
      have hadd : v₁₂ = v₁ + v₂ := f.map_add w₁ w₂
      rw [map_add, map_add, hw₁, hw₂]
      change AcrisMod.galAct (p := p) 1 (ψ γ_h) v₁ + AcrisMod.galAct (p := p) 1 (ψ γ_h) v₂ =
        AcrisMod.galAct (p := p) 1 (ψ γ_h) v₁₂
      rw [hadd, map_add]
  ext t' z
  induction z using TensorProduct.inductionOn with
  | tmul c x =>
    have h1 : c ⊗ₜ[k] x = c • ((1 : k') ⊗ₜ[k] x) := by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [h1, map_smul, map_smul]
    congr 1
    change t'.toLinearMap (rY (u'.toLinearMap (rXinv ((1 : k') ⊗ₜ[k] x)))) =
      (bcX.symm (α (bcY t'))).toLinearMap ((1 : k') ⊗ₜ[k] x)
    rw [hbcX_symm_one]
    have hrX1 : rXinv ((1 : k') ⊗ₜ[k] x) = (1 : k') ⊗ₜ[k] x := by
      change (h⁻¹ 1) ⊗ₜ[k] x = (1 : k') ⊗ₜ[k] x; rw [map_one]
    rw [hrX1, hact_bc t' (u'.toLinearMap ((1 : k') ⊗ₜ[k] x))]
    let t'' : TcrisHom Y' Pk' := bcY.symm (TcrisHom.galAction Y Pk γ_h⁻¹ (bcY t'))
    have hu'_app : (TcrisHom.map Pk' u' t'').toLinearMap ((1 : k') ⊗ₜ[k] x) =
        (α (bcY t'')).toLinearMap x := by
      have h2 := congrArg (fun psi : TcrisHom Y' Pk' →+ TcrisHom X' Pk' => (psi t'').toLinearMap ((1 : k') ⊗ₜ[k] x)) hu'_eq
      exact h2.trans (hbcX_symm_one (α (bcY t'')) x)
    change AcrisMod.galAct (p := p) 1 (ψ γ_h) ((TcrisHom.map Pk' u' t'').toLinearMap ((1 : k') ⊗ₜ[k] x)) = _
    rw [hu'_app]
    have ht''_bc : bcY t'' = TcrisHom.galAction Y Pk γ_h⁻¹ (bcY t') := bcY.apply_symm_apply _
    rw [ht''_bc, hα_gal γ_h⁻¹ (bcY t')]
    exact hcancel _
  | add z₁ z₂ hz₁ hz₂ => rw [map_add, map_add, hz₁, hz₂]

set_option maxHeartbeats 800000 in
/-- **Finite Galois Descent for Full Faithfulness and `Ext¹` Injectivity (`5 ≤ p`):**
Let `k ↪ k'` be any finite extension of finite fields of characteristic `p ≥ 5`, `ι : k →+* OFlat`,
`ψ : Γ →* Gp p` with `hfix` and `hψ_K0`. Let `M, N : FLModule k (frobenius k p) p` be finite-length
Fontaine–Laffaille modules whose base changes to `k'` (transported to `WittMod p k' 1`) both admit
a `HasRankOneUnitDevissageWitt`. Then over `WittMod p k 1`:
1. `TcrisHom.map P` is faithful (`Function.Injective`),
2. `TcrisHom.UnramIsFullOn P` holds, and
3. `TcrisHom.UnramExt1Injective P` holds. -/
theorem TcrisHom.unram_full_faithful_and_ext1Injective_of_finiteGaloisSplit.{u}
    (hp5 : 5 ≤ p)
    {k k' : Type u} [Field k] [CharP k p] [Fintype k]
    [Field k'] [CharP k' p] [Fintype k'] [Algebra k k']
    (ι : k →+* OFlat (p := p))
    {Γ : Type} [Group Γ] (ψ : Γ →* Gp p)
    (hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x)
    (hψ_K0 : ∀ g : Gp p, (∀ x : k, g • ι x = ι x) → g ∈ Set.range ψ)
    (M N : FLModule.{u, u} k (frobenius k p) p)
    (hM_fl : IsFiniteLength k M.Carrier) (hN_fl : IsFiniteLength k N.Carrier)
    (hM'_dev : letI : Fact p.Prime := ⟨hp.out⟩
      let hperf' : Function.Surjective (frobenius k' p) := Finite.surjective_of_injective (frobenius_inj k' p)
      let hσ : ∀ c : k, algebraMap k k' (frobenius k p c) = frobenius k' p (algebraMap k k' c) :=
        fun c => by simp [frobenius_def, map_pow]
      FLModule.HasRankOneUnitDevissageWitt (p := p) hperf'
        ((M.baseChange k' (frobenius k' p) hσ).restrictScalars
          (WittMod.equivModOne p hperf').toRingHom (WittMod.equivModOne_frob p hperf') hperf'))
    (hN'_dev : letI : Fact p.Prime := ⟨hp.out⟩
      let hperf' : Function.Surjective (frobenius k' p) := Finite.surjective_of_injective (frobenius_inj k' p)
      let hσ : ∀ c : k, algebraMap k k' (frobenius k p c) = frobenius k' p (algebraMap k k' c) :=
        fun c => by simp [frobenius_def, map_pow]
      FLModule.HasRankOneUnitDevissageWitt (p := p) hperf'
        ((N.baseChange k' (frobenius k' p) hσ).restrictScalars
          (WittMod.equivModOne p hperf').toRingHom (WittMod.equivModOne_frob p hperf') hperf')) :
    letI : Fact p.Prime := ⟨hp.out⟩
    let hperf : Function.Surjective (frobenius k p) := Finite.surjective_of_injective (frobenius_inj k p)
    let P := AcrisModUnramTarget (p := p) ι 1 ψ hfix
    let MW := M.restrictScalars (WittMod.equivModOne p hperf).toRingHom (WittMod.equivModOne_frob p hperf) hperf
    let NW := N.restrictScalars (WittMod.equivModOne p hperf).toRingHom (WittMod.equivModOne_frob p hperf) hperf
    Function.Injective (TcrisHom.map P (M := MW) (N := NW)) ∧
    TcrisHom.UnramIsFullOn P MW NW ∧
    TcrisHom.UnramExt1Injective.{u, u, 0, 0} P MW NW := by
  classical
  have : Fact p.Prime := ⟨hp.out⟩
  let hperf : Function.Surjective (frobenius k p) := Finite.surjective_of_injective (frobenius_inj k p)
  let hperf' : Function.Surjective (frobenius k' p) := Finite.surjective_of_injective (frobenius_inj k' p)
  let eq1 : WittMod p k 1 ≃+* k := WittMod.equivModOne p hperf
  let eq1' : WittMod p k' 1 ≃+* k' := WittMod.equivModOne p hperf'
  let P := AcrisModUnramTarget (p := p) ι 1 ψ hfix
  let MW := M.restrictScalars eq1.toRingHom (WittMod.equivModOne_frob p hperf) hperf
  let NW := N.restrictScalars eq1.toRingHom (WittMod.equivModOne_frob p hperf) hperf
  -- Extend `ι` to `ι' : k' →+* OFlat`, and define the full stabilizer subgroup `Γ' ≤ Gp p` of `ι'(k')`.
  obtain ⟨ι', hι'⟩ := exists_ringHom_finiteExt_oflat (p := p) (k' := k') ι
  let Γ' : Subgroup (Gp p) :=
    { carrier := { g : Gp p | ∀ x : k', g • ι' x = ι' x }
      mul_mem' := fun ha hb x => by rw [mul_smul, hb, ha]
      one_mem' := fun x => one_smul _ _
      inv_mem' := fun ha x => by rw [inv_smul_eq_iff, ha] }
  let ψ' : Γ' →* Gp p := Γ'.subtype
  have hfix' : ∀ (g : Γ') (x : k'), ψ' g • ι' x = ι' x := fun g x => g.2 x
  have hψ'_K0 : ∀ g : Gp p, (∀ x : k', g • ι' x = ι' x) → g ∈ Set.range ψ' := fun g hg => ⟨⟨g, hg⟩, rfl⟩
  let P' := AcrisModUnramTarget (p := p) ι' 1 ψ' hfix'
  let hσ : ∀ c : k, algebraMap k k' (frobenius k p c) = frobenius k' p (algebraMap k k' c) :=
    fun c => by simp [frobenius_def, map_pow]
  let M' := M.baseChange k' (frobenius k' p) hσ
  let N' := N.baseChange k' (frobenius k' p) hσ
  let M'W := M'.restrictScalars eq1'.toRingHom (WittMod.equivModOne_frob p hperf') hperf'
  let N'W := N'.restrictScalars eq1'.toRingHom (WittMod.equivModOne_frob p hperf') hperf'
  -- Step 1: Faithfulness over `WittMod p k 1`, by `TcrisHom.map_injective_unram_unconditional`.
  haveI : Finite M.Carrier := finite_of_isFiniteLength_finiteField hM_fl
  haveI : Finite N.Carrier := finite_of_isFiniteLength_finiteField hN_fl
  have hMW_fl : IsFiniteLength (WittMod p k 1) MW.Carrier :=
    @isFiniteLength_of_finite_carrier (WittMod p k 1) _ MW.Carrier _ _ (inferInstanceAs (Finite M.Carrier))
  have hNW_fl : IsFiniteLength (WittMod p k 1) NW.Carrier :=
    @isFiniteLength_of_finite_carrier (WittMod p k 1) _ NW.Carrier _ _ (inferInstanceAs (Finite N.Carrier))
  have hFaith : Function.Injective (TcrisHom.map P (M := MW) (N := NW)) :=
    TcrisHom.map_injective_unram_unconditional hperf ι ψ hfix hMW_fl hNW_fl
  -- Step 2: Transport `P` and `P'` to period targets `Pk` (over `k`) and `Pk'` (over `k'`).
  let Pk : FLPeriodTarget.{u, 0, 0} k (frobenius k p) p Γ :=
    flPeriodTarget_equiv eq1 (WittMod.equivModOne_frob p hperf) P
  let Pk' : FLPeriodTarget.{u, 0, 0} k' (frobenius k' p) p Γ' :=
    flPeriodTarget_equiv eq1' (WittMod.equivModOne_frob p hperf') P'
  let tcrisEquivK := fun (X : FLModule.{u, u} k (frobenius k p) p) =>
    tcrisEquiv_restrictEquiv eq1 (WittMod.equivModOne_frob p hperf) hperf P X
  let tcrisEquivK' := fun (X : FLModule.{u, u} k' (frobenius k' p) p) =>
    tcrisEquiv_restrictEquiv eq1' (WittMod.equivModOne_frob p hperf') hperf' P' X
  -- Step 3: Over `k'`, `M'W` and `N'W` have `HasRankOneUnitDevissageWitt`, so `UnramIsFullOn P' M'W N'W`
  -- and `UnramExt1Injective P' M'W N'W` hold.
  have hFE'W := TcrisHom.isFullOn_and_ext1Injective_of_rankOneUnitDevissage_finite hp5 hperf' ι' ψ' hfix' hψ'_K0 hM'_dev hN'_dev
  have hFull_k' : TcrisHom.UnramIsFullOn Pk' M' N' := by
    intro α hα
    let αW : TcrisHom N'W P' →+ TcrisHom M'W P' :=
      (tcrisEquivK' M').symm.toAddMonoidHom.comp (α.comp (tcrisEquivK' N').toAddMonoidHom)
    have hαW : TcrisHom.UnramIsGaloisEquiv P' αW := fun g t => by
      ext x; exact congrArg (fun f : TcrisHom M' Pk' => f.toLinearMap x) (hα g (tcrisEquivK' N' t))
    obtain ⟨uW, huW⟩ := hFE'W.1 αW hαW
    refine ⟨{
      toLinearMap :=
        { toFun := uW.toLinearMap
          map_add' := uW.toLinearMap.map_add'
          map_smul' := fun c (x : M'.Carrier) => by
            let xW : M'W.Carrier := x
            let yW : N'W.Carrier := uW.toLinearMap xW
            let y : N'.Carrier := yW
            have h1 := uW.toLinearMap.map_smul (eq1'.symm c) xW
            have h2 : (eq1'.symm c : WittMod p k' 1) • xW = c • x := by
              change (eq1' (eq1'.symm c)) • x = c • x; rw [eq1'.apply_symm_apply]
            have h3 : (eq1'.symm c : WittMod p k' 1) • yW = c • y := by
              change (eq1' (eq1'.symm c)) • y = c • y; rw [eq1'.apply_symm_apply]
            rwa [h2, h3] at h1 }
      map_fil := uW.map_fil
      comm_divFrob := uW.comm_divFrob }, ?_⟩
    ext t x
    exact congrArg (fun f : TcrisHom M'W P' => f.toLinearMap x) (congrArg (fun psi => psi ((tcrisEquivK' N').symm t)) huW)
  have hExt_k' : TcrisHom.UnramExt1Injective.{u, u, 0, 0} Pk' M' N' := by
    intro E' S' ⟨τ', hτ'_gal, hτ'_sec⟩
    let E'W := E'.restrictScalars eq1'.toRingHom (WittMod.equivModOne_frob p hperf') hperf'
    let S'W : FLModule.StrictShortExact N'W E'W M'W :=
      { ι :=
          { toLinearMap :=
              { toFun := S'.ι.toLinearMap
                map_add' := S'.ι.toLinearMap.map_add'
                map_smul' := fun w (x : N'W.Carrier) => S'.ι.toLinearMap.map_smul (eq1' w) (x : N'.Carrier) }
            map_fil := S'.ι.map_fil
            comm_divFrob := S'.ι.comm_divFrob }
        π :=
          { toLinearMap :=
              { toFun := S'.π.toLinearMap
                map_add' := S'.π.toLinearMap.map_add'
                map_smul' := fun w (x : E'W.Carrier) => S'.π.toLinearMap.map_smul (eq1' w) (x : E'.Carrier) }
            map_fil := S'.π.map_fil
            comm_divFrob := S'.π.comm_divFrob }
        inj := S'.inj
        surj := S'.surj
        exact := by ext x; exact SetLike.ext_iff.mp S'.exact x
        strict_ι := fun i => by ext x; exact SetLike.ext_iff.mp (S'.strict_ι i) x
        strict_π := fun i => by ext x; exact SetLike.ext_iff.mp (S'.strict_π i) x }
    let τ'W : TcrisHom E'W P' →+ TcrisHom M'W P' :=
      (tcrisEquivK' M').symm.toAddMonoidHom.comp (τ'.comp (tcrisEquivK' E').toAddMonoidHom)
    have hτ'W_gal : TcrisHom.UnramIsGaloisEquiv P' τ'W := fun g t => by
      ext x; exact congrArg (fun f : TcrisHom M' Pk' => f.toLinearMap x) (hτ'_gal g (tcrisEquivK' E' t))
    have hτ'W_sec : ∀ f : TcrisHom M'W P', τ'W (TcrisHom.map P' S'W.π f) = f := fun f => by
      ext x; exact congrArg (fun h : TcrisHom M' Pk' => h.toLinearMap x) (hτ'_sec (tcrisEquivK' M' f))
    obtain ⟨sW, hsW⟩ := hFE'W.2 E'W S'W ⟨τ'W, hτ'W_gal, hτ'W_sec⟩
    refine ⟨{
      toLinearMap :=
        { toFun := sW.toLinearMap
          map_add' := sW.toLinearMap.map_add'
          map_smul' := fun c (x : M'.Carrier) => by
            let xW : M'W.Carrier := x
            let yW : E'W.Carrier := sW.toLinearMap xW
            let y : E'.Carrier := yW
            have h1 := sW.toLinearMap.map_smul (eq1'.symm c) xW
            have h2 : (eq1'.symm c : WittMod p k' 1) • xW = c • x := by
              change (eq1' (eq1'.symm c)) • x = c • x; rw [eq1'.apply_symm_apply]
            have h3 : (eq1'.symm c : WittMod p k' 1) • yW = c • y := by
              change (eq1' (eq1'.symm c)) • y = c • y; rw [eq1'.apply_symm_apply]
            rwa [h2, h3] at h1 }
      map_fil := sW.map_fil
      comm_divFrob := sW.comm_divFrob }, FLModule.Hom.ext fun x =>
        congrArg (fun f : FLModule.Hom M'W M'W => f.toLinearMap x) hsW⟩
  -- Step 4: Set up Finite Galois Descent data for `k ↪ k'` with `H = (k' ≃ₐ[k] k')`.
  let H := k' ≃ₐ[k] k'
  let act : H →* (k' ≃ₐ[k] k') := MonoidHom.id H
  have hret : ∃ ρ : k' →ₗ[k] k, ρ 1 = 1 := galoisDescent_hret
  have hfixed : ∀ (X : FLModule.{u, u} k (frobenius k p) p) (z : k' ⊗[k] X.Carrier),
      (∀ h : H, LinearMap.rTensor X.Carrier (act h).toLinearMap z = z) →
        ∃ y : X.Carrier, (1 : k') ⊗ₜ[k] y = z := fun X z hz =>
    galoisDescent_hfixed (p := p) X z hz
  obtain ⟨frobG, hfrobG_frob⟩ := (isLocalGalois_padic (p := p)).frobenius_spec.1
  have hfrobG : IsFrob (intQpBar p) p frobG := by simpa [Selmer.residueCard_padic] using hfrobG_frob
  have hlift_H : ∀ h : H, ∃ γ : Γ, ∀ x : k', (ψ γ) • ι' x = ι' (h x) := by
    intro h
    obtain ⟨m, hm⟩ := finiteField_ringEquiv_eq_pow_frobenius (p := p) h.toRingEquiv
    have hg_act : ∀ x : k', (frobG ^ m) • ι' x = ι' (h x) := fun x => by
      rw [isFrob_pow_smul_oflat_of_finite_field ι' hfrobG m x, ← hm x]; rfl
    have hg_fix : ∀ a : k, (frobG ^ m) • ι a = ι a := fun a => by
      rw [← hι' a, hg_act (algebraMap k k' a), h.commutes, hι' a]
    obtain ⟨γ, hγ⟩ := hψ_K0 (frobG ^ m) hg_fix
    exact ⟨γ, fun x => by rw [hγ]; exact hg_act x⟩
  let bcEquiv := fun (X : FLModule.{u, u} k (frobenius k p) p) =>
    bcEquiv_finiteExt (p := p) ι ι' hι' ψ hfix ψ' hfix' hσ X
  have hbc_symm_one : ∀ (X : FLModule.{u, u} k (frobenius k p) p) (t : TcrisHom X Pk) (x : X.Carrier),
      ((bcEquiv X).symm t).toLinearMap ((1 : k') ⊗ₜ[k] x) = t.toLinearMap x := fun X t x =>
    congrArg (fun f : TcrisHom X Pk => f.toLinearMap x) ((bcEquiv X).apply_symm_apply t)
  have hconj_general := fun (X Y : FLModule.{u, u} k (frobenius k p) p) (h : H)
      (u' : FLModule.Hom (X.baseChange k' (frobenius k' p) hσ) (Y.baseChange k' (frobenius k' p) hσ)) =>
    galoisDescent_conj_hom (p := p) ι ι' hι' ψ hfix ψ' hfix' hσ hlift_H X Y h u'
  -- Step 5: Deduce `UnramIsFullOn Pk M N` via `TcrisHom.full_faithful_of_galoisDescent`.
  have hFaith_k' : Function.Injective (TcrisHom.map Pk' (M := M') (N := N')) := by
    intro u₁ u₂ heq
    haveI : Finite M'.Carrier := Module.finite_of_finite k'
    haveI : Finite N'.Carrier := Module.finite_of_finite k'
    have hM'W_fl : IsFiniteLength (WittMod p k' 1) M'W.Carrier :=
      @isFiniteLength_of_finite_carrier (WittMod p k' 1) _ M'W.Carrier _ _ (inferInstanceAs (Finite M'.Carrier))
    have hN'W_fl : IsFiniteLength (WittMod p k' 1) N'W.Carrier :=
      @isFiniteLength_of_finite_carrier (WittMod p k' 1) _ N'W.Carrier _ _ (inferInstanceAs (Finite N'.Carrier))
    have hinjW := TcrisHom.map_injective_unram_unconditional hperf' ι' ψ' hfix' hM'W_fl hN'W_fl
    let u₁W : FLModule.Hom M'W N'W :=
      { toLinearMap :=
          { toFun := u₁.toLinearMap
            map_add' := u₁.toLinearMap.map_add'
            map_smul' := fun w (x : M'W.Carrier) => u₁.toLinearMap.map_smul (eq1' w) (x : M'.Carrier) }
        map_fil := u₁.map_fil
        comm_divFrob := u₁.comm_divFrob }
    let u₂W : FLModule.Hom M'W N'W :=
      { toLinearMap :=
          { toFun := u₂.toLinearMap
            map_add' := u₂.toLinearMap.map_add'
            map_smul' := fun w (x : M'W.Carrier) => u₂.toLinearMap.map_smul (eq1' w) (x : M'.Carrier) }
        map_fil := u₂.map_fil
        comm_divFrob := u₂.comm_divFrob }
    have huW : u₁W = u₂W := hinjW (by
      ext t x
      exact congrArg (fun f : TcrisHom M' Pk' => f.toLinearMap x)
        (congrArg (fun psi => psi (tcrisEquivK' N' t)) heq))
    exact FLModule.Hom.ext fun x => congrArg (fun f : FLModule.Hom M'W N'W => f.toLinearMap x) huW
  have hFull_k : TcrisHom.UnramIsFullOn Pk M N := by
    let HomGal := { α : TcrisHom N Pk →+ TcrisHom M Pk // TcrisHom.UnramIsGaloisEquiv Pk α }
    let HomGal' := { α' : TcrisHom N' Pk' →+ TcrisHom M' Pk' // TcrisHom.UnramIsGaloisEquiv Pk' α' }
    let mapR : FLModule.Hom M N → HomGal := fun u => ⟨TcrisHom.map Pk u, fun _ _ => by ext _; rfl⟩
    let mapR' : FLModule.Hom M' N' → HomGal' := fun u' => ⟨TcrisHom.map Pk' u', fun _ _ => by ext _; rfl⟩
    let bcHom : HomGal → HomGal' := fun ⟨α, hα⟩ =>
      ⟨(bcEquiv M).symm.toAddMonoidHom.comp (α.comp (bcEquiv N).toAddMonoidHom), fun g' t' => by
        obtain ⟨γ, hγ⟩ := hψ_K0 (ψ' g') (fun a => by rw [← hι' a]; exact g'.2 (algebraMap k k' a))
        ext z
        induction z using TensorProduct.inductionOn with
        | tmul c x =>
          have h1 : c ⊗ₜ[k] x = c • ((1 : k') ⊗ₜ[k] x) := by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
          rw [h1, map_smul, map_smul]
          congr 1
          have hgal_t : bcEquiv N (TcrisHom.galAction N' Pk' g' t') = TcrisHom.galAction N Pk γ (bcEquiv N t') := by
            ext y; change AcrisMod.galAct (p := p) 1 (ψ' g') _ = AcrisMod.galAct (p := p) 1 (ψ γ) _; rw [hγ]; rfl
          change ((bcEquiv M).symm (α (bcEquiv N (TcrisHom.galAction N' Pk' g' t')))).toLinearMap ((1 : k') ⊗ₜ[k] x) =
            AcrisMod.galAct (p := p) 1 (ψ' g') (((bcEquiv M).symm (α (bcEquiv N t'))).toLinearMap ((1 : k') ⊗ₜ[k] x))
          rw [hbc_symm_one, hbc_symm_one, hgal_t, hα γ (bcEquiv N t')]
          change AcrisMod.galAct (p := p) 1 (ψ γ) _ = AcrisMod.galAct (p := p) 1 (ψ' g') _; rw [hγ]
        | add z₁ z₂ hz₁ hz₂ => rw [map_add, map_add, hz₁, hz₂]⟩
    have hbij := TcrisHom.full_faithful_of_galoisDescent k' (frobenius k' p) hσ act hret (hfixed N)
      mapR mapR' bcHom
      (fun u => Subtype.ext (by
        ext t' z
        induction z using TensorProduct.inductionOn with
        | tmul c x =>
          have h1 : c ⊗ₜ[k] x = c • ((1 : k') ⊗ₜ[k] x) := by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
          rw [h1, map_smul, map_smul]
          congr 1
          change t'.toLinearMap ((1 : k') ⊗ₜ[k] u.toLinearMap x) =
            ((bcEquiv M).symm (TcrisHom.map Pk u (bcEquiv N t'))).toLinearMap ((1 : k') ⊗ₜ[k] x)
          rw [hbc_symm_one]; rfl
        | add z₁ z₂ hz₁ hz₂ => rw [map_add, map_add, hz₁, hz₂]))
      (fun ⟨α₁, _⟩ ⟨α₂, _⟩ h => Subtype.ext (by
        ext t x
        let a₁ : AcrisMod (p := p) 1 := (α₁ t).toLinearMap x
        let a₂ : AcrisMod (p := p) 1 := (α₂ t).toLinearMap x
        have h1 : (id (((bcEquiv M).symm (α₁ (bcEquiv N ((bcEquiv N).symm t)))).toLinearMap ((1 : k') ⊗ₜ[k] x)) : AcrisMod (p := p) 1) =
            (id (((bcEquiv M).symm (α₂ (bcEquiv N ((bcEquiv N).symm t)))).toLinearMap ((1 : k') ⊗ₜ[k] x)) : AcrisMod (p := p) 1) :=
          congrArg (fun psi : HomGal' => (id ((psi.1 ((bcEquiv N).symm t)).toLinearMap ((1 : k') ⊗ₜ[k] x)) : AcrisMod (p := p) 1)) h
        have hL : (id (((bcEquiv M).symm (α₁ (bcEquiv N ((bcEquiv N).symm t)))).toLinearMap ((1 : k') ⊗ₜ[k] x)) : AcrisMod (p := p) 1) = a₁ := by
          rw [(bcEquiv N).apply_symm_apply]; exact hbc_symm_one M (α₁ t) x
        have hR : (id (((bcEquiv M).symm (α₂ (bcEquiv N ((bcEquiv N).symm t)))).toLinearMap ((1 : k') ⊗ₜ[k] x)) : AcrisMod (p := p) 1) = a₂ := by
          rw [(bcEquiv N).apply_symm_apply]; exact hbc_symm_one M (α₂ t) x
        exact hL.symm.trans (h1.trans hR)))
      (fun h u' => by
        obtain ⟨u'h, hu'h_act, hu'h_map⟩ := hconj_general M N h u'
        exact ⟨u'h, hu'h_act, fun ⟨α, hα⟩ heq => Subtype.ext (hu'h_map α hα (congrArg Subtype.val heq))⟩)
      ⟨fun u₁ u₂ heq => hFaith_k' (congrArg Subtype.val heq),
       fun ⟨α', hα'⟩ => by obtain ⟨u', hu'⟩ := hFull_k' α' hα'; exact ⟨u', Subtype.ext hu'⟩⟩
    intro α hα
    obtain ⟨u, hu⟩ := hbij.2 ⟨α, hα⟩
    exact ⟨u, congrArg Subtype.val hu⟩
  -- Step 6: Deduce `UnramExt1Injective Pk M N` via `TcrisHom.unram_ext1Injective_of_galoisDescent`.
  have hExt_k : TcrisHom.UnramExt1Injective.{u, u, 0, 0} Pk M N := by
    refine TcrisHom.unram_ext1Injective_of_galoisDescent k' (frobenius k' p) hσ act Pk Pk'
      hret hfixed (fun E S ⟨τ, hτ_gal, hτ_sec⟩ => ?_) hExt_k' hFull_k'
    let S' := S.baseChangeField k' (frobenius k' p) hσ
    let τ' : TcrisHom (E.baseChange k' (frobenius k' p) hσ) Pk' →+ TcrisHom M' Pk' :=
      (bcEquiv M).symm.toAddMonoidHom.comp (τ.comp (bcEquiv E).toAddMonoidHom)
    have hE_fl : IsFiniteLength k E.Carrier := by
      have hlen := S.length_eq
      have hN_top : Module.length k N.Carrier ≠ ⊤ := Module.length_ne_top_iff.mpr hN_fl
      have hM_top : Module.length k M.Carrier ≠ ⊤ := Module.length_ne_top_iff.mpr hM_fl
      exact Module.length_ne_top_iff.mp (by rw [hlen]; exact WithTop.add_ne_top.mpr ⟨hN_top, hM_top⟩)
    haveI : Finite E.Carrier := finite_of_isFiniteLength_finiteField hE_fl
    haveI : Finite (E.baseChange k' (frobenius k' p) hσ).Carrier := Module.finite_of_finite k'
    haveI : Finite M'.Carrier := Module.finite_of_finite k'
    let E'W := (E.baseChange k' (frobenius k' p) hσ).restrictScalars eq1'.toRingHom (WittMod.equivModOne_frob p hperf') hperf'
    have hE'W_fl : IsFiniteLength (WittMod p k' 1) E'W.Carrier :=
      @isFiniteLength_of_finite_carrier (WittMod p k' 1) _ E'W.Carrier _ _
        (inferInstanceAs (Finite (E.baseChange k' (frobenius k' p) hσ).Carrier))
    have hM'W_fl : IsFiniteLength (WittMod p k' 1) M'W.Carrier :=
      @isFiniteLength_of_finite_carrier (WittMod p k' 1) _ M'W.Carrier _ _ (inferInstanceAs (Finite M'.Carrier))
    refine ⟨S', τ', rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
    · intro g' t'
      obtain ⟨γ, hγ⟩ := hψ_K0 (ψ' g') (fun a => by rw [← hι' a]; exact g'.2 (algebraMap k k' a))
      ext z
      induction z using TensorProduct.inductionOn with
      | tmul c x =>
        have h1 : c ⊗ₜ[k] x = c • ((1 : k') ⊗ₜ[k] x) := by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rw [h1, map_smul, map_smul]
        congr 1
        have hgal_t : bcEquiv E (TcrisHom.galAction _ Pk' g' t') = TcrisHom.galAction E Pk γ (bcEquiv E t') := by
          ext y; change AcrisMod.galAct (p := p) 1 (ψ' g') _ = AcrisMod.galAct (p := p) 1 (ψ γ) _; rw [hγ]; rfl
        change ((bcEquiv M).symm (τ (bcEquiv E (TcrisHom.galAction _ Pk' g' t')))).toLinearMap ((1 : k') ⊗ₜ[k] x) =
          AcrisMod.galAct (p := p) 1 (ψ' g') (((bcEquiv M).symm (τ (bcEquiv E t'))).toLinearMap ((1 : k') ⊗ₜ[k] x))
        rw [hbc_symm_one, hbc_symm_one, hgal_t, hτ_gal γ (bcEquiv E t')]
        change AcrisMod.galAct (p := p) 1 (ψ γ) _ = AcrisMod.galAct (p := p) 1 (ψ' g') _; rw [hγ]
      | add z₁ z₂ hz₁ hz₂ => rw [map_add, map_add, hz₁, hz₂]
    · intro f
      ext z
      induction z using TensorProduct.inductionOn with
      | tmul c x =>
        have h1 : c ⊗ₜ[k] x = c • ((1 : k') ⊗ₜ[k] x) := by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rw [h1, map_smul, map_smul]
        congr 1
        change ((bcEquiv M).symm (τ (TcrisHom.map Pk S.π (bcEquiv M f)))).toLinearMap ((1 : k') ⊗ₜ[k] x) =
          (bcEquiv M f).toLinearMap x
        rw [hbc_symm_one, hτ_sec]
      | add z₁ z₂ hz₁ hz₂ => rw [map_add, map_add, hz₁, hz₂]
    · intro f
      let E'W := (E.baseChange k' (frobenius k' p) hσ).restrictScalars eq1'.toRingHom (WittMod.equivModOne_frob p hperf') hperf'
      let S'W : FLModule.StrictShortExact N'W E'W M'W :=
        { ι :=
            { toLinearMap :=
                { toFun := S'.ι.toLinearMap
                  map_add' := S'.ι.toLinearMap.map_add'
                  map_smul' := fun w (x : N'W.Carrier) => S'.ι.toLinearMap.map_smul (eq1' w) (x : N'.Carrier) }
              map_fil := S'.ι.map_fil
              comm_divFrob := S'.ι.comm_divFrob }
          π :=
            { toLinearMap :=
                { toFun := S'.π.toLinearMap
                  map_add' := S'.π.toLinearMap.map_add'
                  map_smul' := fun w (x : E'W.Carrier) => S'.π.toLinearMap.map_smul (eq1' w) (x : (E.baseChange k' (frobenius k' p) hσ).Carrier) }
              map_fil := S'.π.map_fil
              comm_divFrob := S'.π.comm_divFrob }
          inj := S'.inj
          surj := S'.surj
          exact := by ext x; exact SetLike.ext_iff.mp S'.exact x
          strict_ι := fun i => by ext x; exact SetLike.ext_iff.mp (S'.strict_ι i) x
          strict_π := fun i => by ext x; exact SetLike.ext_iff.mp (S'.strict_π i) x }
      have hsurjW := TcrisHom.map_surjective_unram_unconditional hperf' ι' ψ' hfix' hM'W_fl S'W
      obtain ⟨gW, hgW⟩ := hsurjW ((tcrisEquivK' N').symm f)
      refine ⟨tcrisEquivK' _ gW, ?_⟩
      ext x
      exact congrArg (fun h : TcrisHom N'W P' => h.toLinearMap x) hgW
    · intro u₁ u₂ heq
      have hinjW := TcrisHom.map_injective_unram_unconditional hperf' ι' ψ' hfix' hM'W_fl hE'W_fl
      let u₁W : FLModule.Hom M'W E'W :=
        { toLinearMap :=
            { toFun := u₁.toLinearMap
              map_add' := fun (x y : M'W.Carrier) => u₁.toLinearMap.map_add (x : M'.Carrier) (y : M'.Carrier)
              map_smul' := fun w (x : M'W.Carrier) => u₁.toLinearMap.map_smul (eq1' w) (x : M'.Carrier) }
          map_fil := u₁.map_fil
          comm_divFrob := u₁.comm_divFrob }
      let u₂W : FLModule.Hom M'W E'W :=
        { toLinearMap :=
            { toFun := u₂.toLinearMap
              map_add' := fun (x y : M'W.Carrier) => u₂.toLinearMap.map_add (x : M'.Carrier) (y : M'.Carrier)
              map_smul' := fun w (x : M'W.Carrier) => u₂.toLinearMap.map_smul (eq1' w) (x : M'.Carrier) }
          map_fil := u₂.map_fil
          comm_divFrob := u₂.comm_divFrob }
      have huW : u₁W = u₂W := hinjW (by
        ext t x
        exact congrArg (fun f : TcrisHom M' Pk' => f.toLinearMap x)
          (congrArg (fun psi => psi (tcrisEquivK' _ t)) heq))
      exact FLModule.Hom.ext fun x => congrArg (fun f : FLModule.Hom M'W E'W => f.toLinearMap x) huW
    · intro h s'
      obtain ⟨s'h, hs'h_act, hs'h_map⟩ := hconj_general M E h s'
      exact ⟨s'h, hs'h_act, fun heq => hs'h_map τ hτ_gal heq⟩
  -- Step 7: Transport `hFull_k` and `hExt_k` back from `(Pk, M, N)` to `(P, MW, NW)`.
  refine ⟨hFaith, ?_, ?_⟩
  · intro α hα
    let αK : TcrisHom N Pk →+ TcrisHom M Pk :=
      (tcrisEquivK M).toAddMonoidHom.comp (α.comp (tcrisEquivK N).symm.toAddMonoidHom)
    have hαK : TcrisHom.UnramIsGaloisEquiv Pk αK := fun g t => by
      ext x; exact congrArg (fun f : TcrisHom MW P => f.toLinearMap x) (hα g ((tcrisEquivK N).symm t))
    obtain ⟨uK, huK⟩ := hFull_k αK hαK
    refine ⟨{
      toLinearMap :=
        { toFun := uK.toLinearMap
          map_add' := uK.toLinearMap.map_add'
          map_smul' := fun w (x : MW.Carrier) => uK.toLinearMap.map_smul (eq1 w) (x : M.Carrier) }
      map_fil := uK.map_fil
      comm_divFrob := uK.comm_divFrob }, ?_⟩
    ext t x
    exact congrArg (fun f : TcrisHom M Pk => f.toLinearMap x) (congrArg (fun psi => psi (tcrisEquivK N t)) huK)
  · intro EW SW ⟨τW, hτW_gal, hτW_sec⟩
    let EK : FLModule.{u, u} k (frobenius k p) p :=
      EW.restrictScalars eq1.symm.toRingHom (fun c => by
        apply eq1.injective
        change eq1 (eq1.symm (frobenius k p c)) = eq1 (WittMod.frob p k 1 (eq1.symm c))
        rw [eq1.apply_symm_apply, WittMod.equivModOne_frob p hperf, eq1.apply_symm_apply])
        (WittMod.frobEquiv p hperf 1).surjective
    let SK : FLModule.StrictShortExact N EK M :=
      { ι :=
          { toLinearMap :=
              { toFun := SW.ι.toLinearMap
                map_add' := SW.ι.toLinearMap.map_add'
                map_smul' := fun c (x : N.Carrier) => by
                  let xW : NW.Carrier := x
                  have h1 := SW.ι.toLinearMap.map_smul (eq1.symm c) xW
                  have h2 : (eq1.symm c : WittMod p k 1) • xW = c • x := by
                    change (eq1 (eq1.symm c)) • x = c • x; rw [eq1.apply_symm_apply]
                  rwa [h2] at h1 }
            map_fil := SW.ι.map_fil
            comm_divFrob := SW.ι.comm_divFrob }
        π :=
          { toLinearMap :=
              { toFun := SW.π.toLinearMap
                map_add' := SW.π.toLinearMap.map_add'
                map_smul' := fun c (x : EK.Carrier) => by
                  let xW : EW.Carrier := x
                  let yW : MW.Carrier := SW.π.toLinearMap xW
                  let y : M.Carrier := yW
                  have h1 := SW.π.toLinearMap.map_smul (eq1.symm c) xW
                  have h2 : (eq1.symm c : WittMod p k 1) • yW = c • y := by
                    change (eq1 (eq1.symm c)) • y = c • y; rw [eq1.apply_symm_apply]
                  rwa [h2] at h1 }
            map_fil := SW.π.map_fil
            comm_divFrob := SW.π.comm_divFrob }
        inj := SW.inj
        surj := SW.surj
        exact := by ext x; exact SetLike.ext_iff.mp SW.exact x
        strict_ι := fun i => by ext x; exact SetLike.ext_iff.mp (SW.strict_ι i) x
        strict_π := fun i => by ext x; exact SetLike.ext_iff.mp (SW.strict_π i) x }
    let tcrisEW : TcrisHom EW P ≃+ TcrisHom EK Pk :=
      { toFun := fun t =>
          { toLinearMap :=
              { toFun := t.toLinearMap
                map_add' := t.toLinearMap.map_add'
                map_smul' := fun c (x : EK.Carrier) => t.toLinearMap.map_smul (eq1.symm c) (x : EW.Carrier) }
            map_fil := fun i hi => by rintro _ ⟨x, hx, rfl⟩; exact t.map_fil i hi ⟨x, hx, rfl⟩
            comm_divFrob := fun i hi x => t.comm_divFrob i hi x }
        invFun := fun t =>
          { toLinearMap :=
              { toFun := t.toLinearMap
                map_add' := t.toLinearMap.map_add'
                map_smul' := fun w (x : EW.Carrier) => by
                  let xK : EK.Carrier := x
                  let tx : P.Carrier := t.toLinearMap xK
                  have h1 := t.toLinearMap.map_smul (eq1 w) xK
                  change t.toLinearMap ((eq1.symm (eq1 w) : WittMod p k 1) • x) =
                    (eq1.symm (eq1 w) : WittMod p k 1) • tx at h1
                  rwa [eq1.symm_apply_apply] at h1 }
            map_fil := fun i hi => by rintro _ ⟨x, hx, rfl⟩; exact t.map_fil i hi ⟨x, hx, rfl⟩
            comm_divFrob := fun i hi x => t.comm_divFrob i hi x }
        left_inv := fun _ => by ext _; rfl
        right_inv := fun _ => by ext _; rfl
        map_add' := fun _ _ => by ext _; rfl }
    let τK : TcrisHom EK Pk →+ TcrisHom M Pk :=
      (tcrisEquivK M).toAddMonoidHom.comp (τW.comp tcrisEW.symm.toAddMonoidHom)
    have hτK_gal : TcrisHom.UnramIsGaloisEquiv Pk τK := fun g t => by
      ext x; exact congrArg (fun f : TcrisHom MW P => f.toLinearMap x) (hτW_gal g (tcrisEW.symm t))
    have hτK_sec : ∀ f : TcrisHom M Pk, τK (TcrisHom.map Pk SK.π f) = f := fun f => by
      ext x; exact congrArg (fun h : TcrisHom MW P => h.toLinearMap x) (hτW_sec ((tcrisEquivK M).symm f))
    obtain ⟨sK, hsK⟩ := hExt_k EK SK ⟨τK, hτK_gal, hτK_sec⟩
    refine ⟨{
      toLinearMap :=
        { toFun := sK.toLinearMap
          map_add' := sK.toLinearMap.map_add'
          map_smul' := fun w (x : MW.Carrier) => by
            let xK : M.Carrier := x
            let yW : EW.Carrier := sK.toLinearMap xK
            have h1 := sK.toLinearMap.map_smul (eq1 w) xK
            change sK.toLinearMap ((eq1 w) • xK) = (eq1.symm (eq1 w) : WittMod p k 1) • yW at h1
            rwa [eq1.symm_apply_apply] at h1 }
      map_fil := sK.map_fil
      comm_divFrob := sK.comm_divFrob }, FLModule.Hom.ext fun x =>
        congrArg (fun f : FLModule.Hom M M => f.toLinearMap x) hsK⟩

end RankOneUnitDevissageAndGaloisDescent

/-! ============================================================================================
## Section 4: Examples
============================================================================================ -/

section Regressions

variable {p : ℕ} [hp : ThePrime p]

/-- **Example 1:** `r < s` with unequal units `u₁ ≠ u₂` over `ZMod p` (`5 ≤ p`):
`r = 0 < s = 1`, `u₁ = 1`, `u₂ = 2`; `UnramIsFullOn` and `UnramExt1Injective` hold. -/
theorem regression_rankOneUnit_lt_unequalUnits_zmod
    (hp5 : 5 ≤ p)
    (ι : ZMod p →+* OFlat (p := p))
    {Γ : Type*} [Group Γ] (ψ : Γ →* Gp p)
    (hfix : ∀ (g : Γ) (x : ZMod p), ψ g • ι x = ι x)
    (hψ : Function.Surjective ψ) :
    letI : Fact p.Prime := ⟨hp.out⟩
    let hperf : Function.Surjective (frobenius (ZMod p) p) :=
      Finite.surjective_of_injective (frobenius_inj (ZMod p) p)
    let u₂k : (ZMod p)ˣ := Units.mk0 (2 : ZMod p) (by
      intro h0
      have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
      have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
      omega)
    let u₂ : (WittMod p (ZMod p) 1)ˣ := Units.map (WittMod.equivModOne p hperf).symm.toMonoidHom u₂k
    let P := AcrisModUnramTarget (p := p) ι 1 ψ hfix
    u₂ ≠ 1 ∧
    TcrisHom.UnramIsFullOn P
      (FLModule.rankOneUnit (WittMod p (ZMod p) 1) (WittMod.frob p (ZMod p) 1) p 1 (by omega) u₂)
      (FLModule.rankOneUnit (WittMod p (ZMod p) 1) (WittMod.frob p (ZMod p) 1) p 0 (by omega) 1) ∧
    TcrisHom.UnramExt1Injective P
      (FLModule.rankOneUnit (WittMod p (ZMod p) 1) (WittMod.frob p (ZMod p) 1) p 1 (by omega) u₂)
      (FLModule.rankOneUnit (WittMod p (ZMod p) 1) (WittMod.frob p (ZMod p) 1) p 0 (by omega) 1) := by
  have : Fact p.Prime := ⟨hp.out⟩
  let hperf : Function.Surjective (frobenius (ZMod p) p) :=
    Finite.surjective_of_injective (frobenius_inj (ZMod p) p)
  let u₂k : (ZMod p)ˣ := Units.mk0 (2 : ZMod p) (by
    intro h0
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    omega)
  let u₂ : (WittMod p (ZMod p) 1)ˣ := Units.map (WittMod.equivModOne p hperf).symm.toMonoidHom u₂k
  have hu₂_ne : u₂ ≠ 1 := by
    intro h1
    have h2 : (2 : ZMod p) = 1 := by
      have h3 := congrArg (fun v : (WittMod p (ZMod p) 1)ˣ => WittMod.equivModOne p hperf v.val) h1
      simpa [u₂, u₂k] using h3
    have h0 : (1 : ZMod p) = 0 := by linear_combination h2
    exact one_ne_zero h0
  have hB := TcrisHom.unram_base_RR_zmod hp5 ι ψ hfix hψ 1 0 (by omega) (by omega) u₂ 1
  exact ⟨hu₂_ne, hB.1, hB.2⟩

/-- **Example 2:** `r < s` with unequal units and `r = s` over `GaloisField p 2` (`5 ≤ p`):
`UnramIsFullOn` and `UnramExt1Injective`. -/
theorem regression_rankOneUnit_galoisField_two
    (hp5 : 5 ≤ p)
    (ι : GaloisField p 2 →+* OFlat (p := p))
    {Γ : Type*} [Group Γ] (ψ : Γ →* Gp p)
    (hfix : ∀ (g : Γ) (x : GaloisField p 2), ψ g • ι x = ι x)
    (hψ_K0 : ∀ g : Gp p, (∀ x : GaloisField p 2, g • ι x = ι x) → g ∈ Set.range ψ)
    (u₁ u₂ : (@WittMod p ⟨hp.out⟩ (GaloisField p 2) _ 1)ˣ) :
    letI : Fact p.Prime := ⟨hp.out⟩
    let P := AcrisModUnramTarget (p := p) ι 1 ψ hfix
    (TcrisHom.UnramIsFullOn P
      (FLModule.rankOneUnit (WittMod p (GaloisField p 2) 1) (WittMod.frob p (GaloisField p 2) 1) p 1 (by omega) u₂)
      (FLModule.rankOneUnit (WittMod p (GaloisField p 2) 1) (WittMod.frob p (GaloisField p 2) 1) p 0 (by omega) u₁) ∧
    TcrisHom.UnramExt1Injective P
      (FLModule.rankOneUnit (WittMod p (GaloisField p 2) 1) (WittMod.frob p (GaloisField p 2) 1) p 1 (by omega) u₂)
      (FLModule.rankOneUnit (WittMod p (GaloisField p 2) 1) (WittMod.frob p (GaloisField p 2) 1) p 0 (by omega) u₁)) ∧
    (TcrisHom.UnramIsFullOn P
      (FLModule.rankOneUnit (WittMod p (GaloisField p 2) 1) (WittMod.frob p (GaloisField p 2) 1) p 1 (by omega) u₂)
      (FLModule.rankOneUnit (WittMod p (GaloisField p 2) 1) (WittMod.frob p (GaloisField p 2) 1) p 1 (by omega) u₁) ∧
    TcrisHom.UnramExt1Injective P
      (FLModule.rankOneUnit (WittMod p (GaloisField p 2) 1) (WittMod.frob p (GaloisField p 2) 1) p 1 (by omega) u₂)
      (FLModule.rankOneUnit (WittMod p (GaloisField p 2) 1) (WittMod.frob p (GaloisField p 2) 1) p 1 (by omega) u₁)) := by
  have : Fact p.Prime := ⟨hp.out⟩
  letI : Fintype (GaloisField p 2) := Fintype.ofFinite _
  exact ⟨TcrisHom.unram_base_RR_finite hp5 ι ψ hfix hψ_K0 1 0 (by omega) (by omega) u₂ u₁,
         TcrisHom.unram_base_RR_finite hp5 ι ψ hfix hψ_K0 1 1 (by omega) (by omega) u₂ u₁⟩

/-- **Example 3:** A `d = 2` cyclic-simple object `M = cyclicSimpleWittModOne (ZMod p) 2 _ (fun _ => 0) _ u`
over `ZMod p` (`5 ≤ p`), splitting over `GaloisField p 2` via `FLModule.cyclicSimple_baseChange_iso_pi_rankOneUnit`:
faithfulness, fullness (`UnramIsFullOn`), and `UnramExt1Injective` for
`(M, M)` via `TcrisHom.unram_full_faithful_and_ext1Injective_of_finiteGaloisSplit`. -/
theorem regression_cyclicSimple_deg2_unconditional
    (hp5 : 5 ≤ p)
    (ι : ZMod p →+* OFlat (p := p))
    {Γ : Type} [Group Γ] (ψ : Γ →* Gp p)
    (hfix : ∀ (g : Γ) (x : ZMod p), ψ g • ι x = ι x)
    (hψ : Function.Surjective ψ)
    (u : (ZMod p)ˣ) :
    letI : Fact p.Prime := ⟨hp.out⟩
    let hperf : Function.Surjective (frobenius (ZMod p) p) :=
      Finite.surjective_of_injective (frobenius_inj (ZMod p) p)
    let M := FLModule.cyclicSimpleWittModOne (p := p) (ZMod p) hperf 2 (by omega) (fun _ => 0) (fun _ => by omega) u
    let P := AcrisModUnramTarget (p := p) ι 1 ψ hfix
    Function.Injective (TcrisHom.map P (M := M) (N := M)) ∧
    TcrisHom.UnramIsFullOn P M M ∧
    TcrisHom.UnramExt1Injective P M M := by
  classical
  have : Fact p.Prime := ⟨hp.out⟩
  let k' := GaloisField p 2
  letI : Fintype k' := Fintype.ofFinite k'
  let hperf' : Function.Surjective (frobenius k' p) := Finite.surjective_of_injective (frobenius_inj k' p)
  have hr0 : 0 < p - 1 := by omega
  let M0 := FLModule.cyclicSimple (p := p) (ZMod p) 2 (by omega) (fun _ => 0) (fun _ => hr0) u
  have hM0_fl : IsFiniteLength (ZMod p) M0.Carrier :=
    isFiniteLength_of_finite_carrier (ZMod p) (Fin 2 → ZMod p)
  -- Construct the splitting over `k' = GaloisField p 2`.
  obtain ⟨lam, hlam⟩ := exists_norm_eq_galoisField_two (p := p) u
  have hcard : Fintype.card k' = p ^ 2 := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p 2 (by decide)
  have hgt : p < Fintype.card k' := by
    rw [hcard, sq]; exact lt_mul_of_one_lt_right hp.out.pos hp.out.one_lt
  obtain ⟨θ, hθ⟩ := exists_frobenius_ne_self_of_card_gt (p := p) (k := k') hgt
  let α : Fin 2 → k' := ![1, θ]
  have hα_fix : ∀ m : Fin 2, (α m) ^ (p ^ 2) = α m := fun m => by
    have h1 := FiniteField.pow_card (α m)
    rwa [hcard] at h1
  have hMoore : IsUnit (Matrix.of fun (j m : Fin 2) => (α m) ^ (p ^ j.val)).det := by
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, α, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_zero,
      Fin.val_one, pow_zero, pow_one, one_pow, one_mul, mul_one]
    exact isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hθ)
  have hgeom2 : geomPowSum p 2 = p + 1 := by simp [geomPowSum, add_comm]
  have hlam' : lam.val ^ geomPowSum p 2 = algebraMap (ZMod p) k' u.val := by rwa [hgeom2]
  have hσ : ∀ c : ZMod p, algebraMap (ZMod p) k' (frobenius (ZMod p) p c) =
      frobenius k' p (algebraMap (ZMod p) k' c) := fun c => by rw [frobenius_def, frobenius_def, map_pow]
  let M0' := M0.baseChange k' (frobenius k' p) hσ
  let isoSplit : FLModule.Iso M0'
      (FLModule.pi fun _ : Fin 2 => FLModule.rankOneUnit k' (frobenius k' p) p 0 hr0 lam) :=
    FLModule.cyclicSimple_baseChange_iso_pi_rankOneUnit (p := p) 2 (by omega) 0 hr0 u
      lam hlam' α hα_fix hMoore
  let eq1' : WittMod p k' 1 ≃+* k' := WittMod.equivModOne p hperf'
  let lamW : (WittMod p k' 1)ˣ := Units.map eq1'.symm.toMonoidHom lam
  let M0'W := M0'.restrictScalars eq1'.toRingHom (WittMod.equivModOne_frob p hperf') hperf'
  let PiW := FLModule.pi fun _ : Fin 2 =>
    FLModule.rankOneUnit (WittMod p k' 1) (WittMod.frob p k' 1) p 0 hr0 lamW
  let isoW : FLModule.Iso M0'W PiW :=
    { hom :=
        { toLinearMap :=
            { toFun := fun (z : M0'W.Carrier) j => eq1'.symm (isoSplit.hom.toLinearMap (z : M0'.Carrier) j)
              map_add' := fun (z₁ z₂ : M0'W.Carrier) => funext fun j => by
                have hadd : isoSplit.hom.toLinearMap ((z₁ : M0'.Carrier) + (z₂ : M0'.Carrier)) =
                    isoSplit.hom.toLinearMap (z₁ : M0'.Carrier) + isoSplit.hom.toLinearMap (z₂ : M0'.Carrier) :=
                  isoSplit.hom.toLinearMap.map_add z₁ z₂
                change eq1'.symm (isoSplit.hom.toLinearMap ((z₁ : M0'.Carrier) + (z₂ : M0'.Carrier)) j) =
                  eq1'.symm (isoSplit.hom.toLinearMap (z₁ : M0'.Carrier) j) +
                  eq1'.symm (isoSplit.hom.toLinearMap (z₂ : M0'.Carrier) j)
                rw [hadd, Pi.add_apply, map_add]
              map_smul' := fun w (z : M0'W.Carrier) => funext fun j => by
                let z' : M0'.Carrier := z
                have hsm : isoSplit.hom.toLinearMap ((eq1' w) • z') = (eq1' w) • isoSplit.hom.toLinearMap z' :=
                  isoSplit.hom.toLinearMap.map_smul (eq1' w) z'
                change eq1'.symm (isoSplit.hom.toLinearMap ((eq1' w) • z') j) =
                  w * eq1'.symm (isoSplit.hom.toLinearMap z' j)
                rw [hsm, Pi.smul_apply, smul_eq_mul, map_mul, eq1'.symm_apply_apply] }
          map_fil := fun i => by
            rintro _ ⟨z, hz, rfl⟩ j _
            by_cases hi : i ≤ 0
            · simp [PiW, FLModule.rankOneUnit, hi]
            · have h0 : isoSplit.hom.toLinearMap (z : M0'.Carrier) j = 0 := by
                have hm := isoSplit.hom.map_fil i ⟨z, hz, rfl⟩ j trivial
                simpa [FLModule.rankOneUnit, hi] using hm
              simp [PiW, FLModule.rankOneUnit, hi, h0]
          comm_divFrob := fun i z => funext fun j => by
            have hcomm := congrFun (isoSplit.hom.comm_divFrob i z) j
            by_cases hi : i ≤ 0
            · have hi0 : i = 0 := Nat.eq_zero_of_le_zero hi
              subst hi0
              change eq1'.symm (isoSplit.hom.toLinearMap (M0'.divFrob 0 z) j) =
                (PiW.divFrob 0 ⟨fun j => eq1'.symm (isoSplit.hom.toLinearMap (z.1 : M0'.Carrier) j), _⟩) j
              rw [hcomm]
              simp only [PiW, FLModule.pi, FLModule.rankOneUnit, le_refl, ↓reduceDIte, LinearMap.coe_mk, AddHom.coe_mk,
                Nat.sub_self, pow_zero, one_nsmul, map_mul]
              congr 1
              apply eq1'.injective
              rw [eq1'.apply_symm_apply, WittMod.equivModOne_frob p hperf', eq1'.apply_symm_apply]
            · change eq1'.symm (isoSplit.hom.toLinearMap (M0'.divFrob i z) j) =
                (PiW.divFrob i ⟨fun j => eq1'.symm (isoSplit.hom.toLinearMap (z.1 : M0'.Carrier) j), _⟩) j
              rw [hcomm]
              simp only [PiW, FLModule.pi, FLModule.rankOneUnit, hi, ↓reduceDIte, LinearMap.coe_mk, AddHom.coe_mk,
                LinearMap.zero_apply, map_zero] }
      inv :=
        { toLinearMap :=
            { toFun := fun v => isoSplit.inv.toLinearMap (fun j => eq1' (v j))
              map_add' := fun v₁ v₂ => by
                have : (fun j => eq1' ((v₁ + v₂) j)) = (fun j => eq1' (v₁ j)) + (fun j => eq1' (v₂ j)) :=
                  funext fun j => map_add eq1' (v₁ j) (v₂ j)
                change isoSplit.inv.toLinearMap (fun j => eq1' ((v₁ + v₂) j)) =
                  isoSplit.inv.toLinearMap (fun j => eq1' (v₁ j)) + isoSplit.inv.toLinearMap (fun j => eq1' (v₂ j))
                rw [this, map_add]
              map_smul' := fun w v => by
                have : (fun j => eq1' ((w • v) j)) = (eq1' w) • (fun j => eq1' (v j)) :=
                  funext fun j => map_mul eq1' w (v j)
                change isoSplit.inv.toLinearMap (fun j => eq1' ((w • v) j)) =
                  (eq1' w) • isoSplit.inv.toLinearMap (fun j => eq1' (v j))
                rw [this, map_smul] }
          map_fil := fun i => by
            rintro _ ⟨v, hv, rfl⟩
            refine isoSplit.inv.map_fil i ⟨fun j => eq1' (v j), fun j _ => ?_, rfl⟩
            by_cases hi : i ≤ 0
            · simp [FLModule.rankOneUnit, hi]
            · have hv0 : v j = 0 := by simpa [PiW, FLModule.rankOneUnit, hi] using hv j trivial
              simp [FLModule.rankOneUnit, hi, hv0]
          comm_divFrob := fun i v => by
            have hv' : (fun j => eq1' (v.1 j)) ∈ (FLModule.pi fun _ : Fin 2 =>
                FLModule.rankOneUnit k' (frobenius k' p) p 0 hr0 lam).fil i := fun j _ => by
              by_cases hi : i ≤ 0
              · simp [FLModule.rankOneUnit, hi]
              · have hv0 : v.1 j = 0 := by simpa [PiW, FLModule.rankOneUnit, hi] using v.2 j trivial
                simp [FLModule.rankOneUnit, hi, hv0]
            have h1 := isoSplit.inv.comm_divFrob i ⟨fun j => eq1' (v.1 j), hv'⟩
            have h2 : (fun j => eq1' ((PiW.divFrob i v) j)) =
                (FLModule.pi fun _ : Fin 2 => FLModule.rankOneUnit k' (frobenius k' p) p 0 hr0 lam).divFrob i
                  ⟨fun j => eq1' (v.1 j), hv'⟩ := by
              funext j
              by_cases hi : i ≤ 0
              · have hi0 : i = 0 := Nat.eq_zero_of_le_zero hi
                subst hi0
                simp only [PiW, FLModule.pi, FLModule.rankOneUnit, le_refl, ↓reduceDIte, LinearMap.coe_mk, AddHom.coe_mk,
                  Nat.sub_self, pow_zero, one_nsmul, map_mul]
                congr 1
                · exact eq1'.apply_symm_apply lam.val
                · exact WittMod.equivModOne_frob p hperf' (v.1 j)
              · simp only [PiW, FLModule.pi, FLModule.rankOneUnit, hi, ↓reduceDIte, LinearMap.coe_mk, AddHom.coe_mk,
                  LinearMap.zero_apply, map_zero]
            change isoSplit.inv.toLinearMap (fun j => eq1' ((PiW.divFrob i v) j)) = _
            rw [h2]; exact h1 }
      hom_inv := FLModule.Hom.ext fun v => funext fun j => by
        change eq1'.symm ((isoSplit.hom.comp isoSplit.inv).toLinearMap (fun j => eq1' (v j)) j) = v j
        rw [isoSplit.hom_inv]; exact eq1'.symm_apply_apply (v j)
      inv_hom := FLModule.Hom.ext fun z => by
        let z' : M0'.Carrier := z
        have h1 : (fun j => eq1' (eq1'.symm (isoSplit.hom.toLinearMap z' j))) = isoSplit.hom.toLinearMap z' :=
          funext fun j => eq1'.apply_symm_apply _
        change isoSplit.inv.toLinearMap (fun j => eq1' (eq1'.symm (isoSplit.hom.toLinearMap z' j))) = z'
        rw [h1]
        exact congrArg (fun f : FLModule.Hom M0' M0' => f.toLinearMap z') isoSplit.inv_hom }
  have hM0'_dev : FLModule.HasRankOneUnitDevissageWitt (p := p) hperf' M0'W :=
    FLModule.HasRankOneUnitDevissageWitt.of_iso isoW
      (FLModule.pi_rankOneUnit_hasRankOneUnitDevissage hperf' 2 (fun _ => 0) (fun _ => hr0) (fun _ => lamW))
  exact TcrisHom.unram_full_faithful_and_ext1Injective_of_finiteGaloisSplit hp5 (k' := k')
    ι ψ hfix (fun g _ => hψ g) M0 M0 hM0_fl hM0_fl hM0'_dev hM0'_dev

end Regressions

end New.Congruences.FontaineLaffaille
