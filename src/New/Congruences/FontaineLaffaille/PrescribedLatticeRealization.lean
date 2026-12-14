/-
Copyright (c) 2026 Park Junhu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Park Junhu
-/
import New.Congruences.FontaineLaffaille.IntegralFLRealization

/-!
# Prescribed Integral Lattice Realization (Fontaine–Laffaille 1982, Theorem 8.4 & GHLS §2.3)

This module contains the steps of Fontaine–Laffaille Theorem 8.4 and GHLS §2.3 for recovering a
prescribed `Γ`-stable finite free `ℤ_[p]`-lattice `L ⊂ V` in a crystalline representation (the
other parts of Theorem 8.4 are treated in `IntegralFLRealization`):

1. **Injectivity, `Γ`-Equivariance, `ℚ_[p]`-Rationality, and `A_cris`-Integral
   Saturation of `compToBcrisLattice`**:
   - `Bcris.frob : B_cris →ₐ[ℤ_[p]] B_cris` lifting `Acris.frob`, with `Bcris.toBmax_frob`.
   - `IsStronglyDivisible.compToBcrisLattice_injective`: injectivity of
     `compToBcrisLattice : T_cris^*(M, A_cris) → B_cris ⊗ L` for every strongly divisible lattice
     `M` and every `B_cris`-linear isomorphism `eComp : B_cris ⊗ M ≃ B_cris ⊗ L^∨` (proved via
     `Acris.pdFil_eq_fil`, `Acris.p_pow_dvd_frob_of_mem_pdFil`, and `p`-adic separatedness of
     `A_cris`).
   - `IsStronglyDivisible.compToBcrisDual_galAct` and `compToBcrisLattice_galAct`: `Γ`-equivariance
     of `compToBcrisDual` and `compToBcrisLattice`.
   - `IsStronglyDivisible.compToBcrisDual_frob_fixed` & `compToBcrisLattice_mem_Qp`:
     `Bcris.frob`-invariance of every coordinate `compToBcrisDual eComp f φ`, hence
     landing in `ℚ_[p] ⊗ L ⊂ B_max ⊗ L` via `Bmax.exists_padic_eq_of_frobEnd_fixed_chartFree`.
   - `AcrisIntegralLift.compToBcrisLattice_mem_one_tmul_of_acrisEquiv` &
     `AcrisIntegralLift.evalL_bijective_of_acrisEquiv`: when `lift.toAcrisTensor` induces an
     `A_cris`-linear isomorphism `A_cris ⊗ M ≃ A_cris ⊗ L^∨`, every coordinate lies in
     `A_cris^{φ = 1} = ℤ_[p]` (`Acris.exists_algebraMap_eq_of_frob_eq`), so `compToBcrisLattice`
     lands in `1 ⊗ L` and `lift.evalL` is bijective.

2. **Lattice Comparability, Pulled-Back Strongly Divisible Lattices `M(L)`, and Prescribed
   Lattice Recovery**:
   - `exists_pow_p_le_lattice_le`: for any two full `ℤ_[p]`-lattices `L₀, L ⊂ V`, there exist
     `a, b : ℕ` with `p^a • L₀ ≤ L ≤ p^{-b} • L₀` (and hence `p^(a+b) • L₀' ≤ L ≤ L₀'` for
     `L₀' = p^{-b} • L₀`).
   - `Dcris.mapSublattice`: functorial filtered `φ`-module isomorphism
     `D_cris(L₀^∨) ≃ D_cris(L^∨)` for any `Γ`-stable sublattice `p^n L₀ ≤ L ≤ L₀`.
   - `StrictFLSubmodule`: strict FL-submodule `K ⊆ M₀ / p^n M₀` and its preimage `π_n⁻¹(K) ⊆ M₀`.
   - `pulledBackLattice_isStronglyDivisible`: the rescaled preimage
     `M(L) := p^{-n} • D_cris(ι^∨)(π_n⁻¹(K)) ⊂ D_cris(L^∨)` is strongly divisible.
   - `pulledBackAcrisIntegralLift`: constructs an `AcrisIntegralLift` on `M(L)`
     from `lift₀` on `M₀` (without assuming any lift).
   - `pulledBackAcrisIntegralLift_evalL_bijective`, `pulledBackAcrisIntegralLift_evalLMod_bijective`,
     and `pulledBackAcrisIntegralLift_saturated`: `M(L)` realizes the prescribed
     lattice `L` (`L ≃ T_cris^*(M(L), A_cris)` and `L / p^m L ≃ T_cris^*(M(L) / p^m, A_cris / p^m)`
     for all `m`) and satisfies saturation.

3. **Extension Class Recovery**:
   - `pulledBackStrictShortExact`: for a compatible short exact sequence of strict FL-submodules
     `0 → K₂ → K → K₁ → 0`, the pulled-back lattices form a strict short exact sequence
     `0 → M(L₂) → M(L) → M(L₁) → 0`.
   - `AcrisIntegralLift.evalL_recovers_extension_class` &
     `AcrisIntegralLift.evalL_splits_iff_tcris_splits`: `eval_L` induces a strict
     equivalence of Yoneda extensions of `ℤ_[p][Γ]`-modules (both integrally and modulo `p^m`).

4. **Examples**:
   - Weight-0 rank-1 `A_cris`-saturation (`rankZero_evalL_bijective_via_acrisEquiv`).
   - Rank-2 nontrivial prescribed sublattice `p L₀ ⊂neq L = p ℤ_[p](r₁) ⊕ ℤ_[p](r₂) ⊂neq L₀`
     with `M(L) ≠ M(L₀)`, explicit `AcrisIntegralLift`, bijective `eval_L` and `eval_{L, m}`,
     and nonzero mod-`p` evaluation.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 80000

namespace New.Congruences.FontaineLaffaille

open New New.Period New.Lift New.Variety Submodule TensorProduct

/-! ============================================================================================
## Section 1: `Bcris.frob`, Injectivity & `Γ`-Equivariance of `compToBcrisLattice`,
   `ℚ_[p]`-Rationality, and `A_cris`-Integral Saturation
============================================================================================ -/

section BcrisFrobAndSaturation

variable {p : ℕ} [hp : ThePrime p] {Γ : Type*} [Group Γ] [OverGp Γ p]

/-- View an element of `((AcrisPeriodTarget).compGroupHom toGp).Carrier` directly as `Acris`. -/
private abbrev asAcrisP {Γ : Type*} [Group Γ] [OverGp Γ p]
    (x : ((AcrisPeriodTarget (p := p)).compGroupHom (toGp (Γ := Γ))).Carrier) : Acris (p := p) := x

/-- `Acris.frob (Acris.tPeriod)` is a unit in `Bcris` since `φ(t) = p * t`. -/
private lemma Bcris.frob_isUnit :
    IsUnit (((IsScalarTower.toAlgHom ℤ_[p] (Acris (p := p)) (Bcris (p := p))).comp
      (Acris.frob (p := p))).toRingHom (Acris.tPeriod (p := p))) := by
  change IsUnit (algebraMap (Acris (p := p)) (Bcris (p := p))
    (Acris.frob (Acris.tPeriod (p := p))))
  rw [Acris.frob_tPeriod, map_mul, map_natCast]
  exact (Bcris.isUnit_p (p := p)).mul (IsLocalization.Away.algebraMap_isUnit (Acris.tPeriod (p := p)))

/-- Frobenius endomorphism `φ : B_cris →ₐ[ℤ_[p]] B_cris`, uniquely lifting `Acris.frob`. -/
def Bcris.frob : Bcris (p := p) →ₐ[ℤ_[p]] Bcris (p := p) :=
  { IsLocalization.Away.lift (Acris.tPeriod (p := p)) (Bcris.frob_isUnit (p := p)) with
    commutes' := fun c => by
      change IsLocalization.Away.lift (Acris.tPeriod (p := p)) (Bcris.frob_isUnit (p := p))
        (algebraMap ℤ_[p] (Bcris (p := p)) c) = algebraMap ℤ_[p] (Bcris (p := p)) c
      rw [IsScalarTower.algebraMap_apply ℤ_[p] (Acris (p := p)) (Bcris (p := p)),
        IsLocalization.Away.lift_eq]
      exact ((IsScalarTower.toAlgHom ℤ_[p] (Acris (p := p)) (Bcris (p := p))).comp
        (Acris.frob (p := p))).commutes c }

@[simp]
lemma Bcris.frob_algebraMap (x : Acris (p := p)) :
    Bcris.frob (p := p) (algebraMap (Acris (p := p)) (Bcris (p := p)) x) =
      algebraMap (Acris (p := p)) (Bcris (p := p)) (Acris.frob x) :=
  IsLocalization.Away.lift_eq (Acris.tPeriod (p := p)) (Bcris.frob_isUnit (p := p)) x

/-- Compatibility of `Bcris.frob` with `frobEnd` on `Bmax` via `Bcris.toBmax`. -/
lemma Bcris.toBmax_frob (x : Bcris (p := p)) :
    Bcris.toBmax (p := p) (Bcris.frob (p := p) x) =
      frobEnd (Bcris.toBmax (p := p) x) := by
  have hring : ((Bcris.toBmax (p := p)).comp (Bcris.frob (p := p))).toRingHom =
      (frobEnd : Bmax (p := p) →+* Bmax (p := p)).comp (Bcris.toBmax (p := p)).toRingHom := by
    refine IsLocalization.ringHom_ext (Submonoid.powers (Acris.tPeriod (p := p))) (RingHom.ext fun a => ?_)
    change Bcris.toBmax (Bcris.frob (algebraMap (Acris (p := p)) (Bcris (p := p)) a)) =
      frobEnd (Bcris.toBmax (algebraMap (Acris (p := p)) (Bcris (p := p)) a))
    rw [Bcris.frob_algebraMap, Bcris.toBmax_algebraMap, Bcris.toBmax_algebraMap]
    change algebraMap (BPlus (p := p)) (Bmax (p := p))
        (algebraMap (Amax (p := p)) (BPlus (p := p)) (Acris.toAmax (Acris.frob a))) =
      frobEnd (algebraMap (BPlus (p := p)) (Bmax (p := p))
        (algebraMap (Amax (p := p)) (BPlus (p := p)) (Acris.toAmax a)))
    rw [Acris.toAmax_frob, frobEnd_algebraMap, frobEnd_algebraMap]
  exact DFunLike.congr_fun hring x

/-- Helper: `Bcris.toBmax (algebraMap Acris Bcris a) = Acris.toBmax a`. -/
lemma Bcris.toBmax_algebraMap_eq_toBmax (a : Acris (p := p)) :
    Bcris.toBmax (p := p) (algebraMap (Acris (p := p)) (Bcris (p := p)) a) =
      Acris.toBmax (p := p) a :=
  Bcris.toBmax_algebraMap a

/-- Helper: if `algebraMap Acris Bcris a = 0`, then `Acris.toBdRPlus a = 0`. -/
lemma Acris.toBdRPlus_eq_zero_of_algebraMap_Bcris_eq_zero {a : Acris (p := p)}
    (ha : algebraMap (Acris (p := p)) (Bcris (p := p)) a = 0) :
    Acris.toBdRPlus (p := p) a = 0 := by
  have hbmax : Acris.toBmax (p := p) a = 0 := by
    rw [← Bcris.toBmax_algebraMap_eq_toBmax, ha, map_zero]
  apply IsFractionRing.injective (BdRPlus (p := p)) (BdR (p := p))
  rw [map_zero]
  change algebraMap (BdRPlus (p := p)) (BdR (p := p))
      (algebraMap (BPlus (p := p)) (BdRPlus (p := p)) (Acris.toBPlus a)) = 0
  rw [← IsScalarTower.algebraMap_apply (BPlus (p := p)) (BdRPlus (p := p)) (BdR (p := p)),
    IsScalarTower.algebraMap_apply (BPlus (p := p)) (Bmax (p := p)) (BdR (p := p))]
  change algebraMap (Bmax (p := p)) (BdR (p := p)) (Acris.toBmax (p := p) a) = 0
  rw [hbmax, map_zero]

/-- Helper: for any `M : FLModule ℤ_[p] id p` and `f : TcrisHom M Acris`, if `Acris.toBdRPlus (f m) = 0`
for every `m : M`, then `f = 0`.
Proved using `Acris.pdFil_eq_fil`, `Acris.p_pow_dvd_frob_of_mem_pdFil`,
`Acris.p_pow_regular`, `Acris.pdFil_p_saturated`, and `p`-adic separatedness of `A_cris`. -/
theorem TcrisHom.eq_zero_of_toBdRPlus_eq_zero
    {M : FLModule ℤ_[p] (RingHom.id ℤ_[p]) p}
    (f : TcrisHom M ((AcrisPeriodTarget (p := p)).compGroupHom (toGp (Γ := Γ))))
    (hf : ∀ m : M.Carrier, Acris.toBdRPlus (p := p) (asAcrisP (f.toLinearMap m)) = 0) :
    f = 0 := by
  -- Step 1: Any `g : TcrisHom M Acris` vanishing under `toBdRPlus` is divisible by `p` in `TcrisHom`.
  have hdiv_step : ∀ g : TcrisHom M ((AcrisPeriodTarget (p := p)).compGroupHom (toGp (Γ := Γ))),
      (∀ m : M.Carrier, Acris.toBdRPlus (p := p) (asAcrisP (g.toLinearMap m)) = 0) →
      ∃ g' : TcrisHom M ((AcrisPeriodTarget (p := p)).compGroupHom (toGp (Γ := Γ))),
        (p : ℤ_[p]) • g' = g ∧
        (∀ m : M.Carrier, Acris.toBdRPlus (p := p) (asAcrisP (g'.toLinearMap m)) = 0) := by
    intro g hg
    -- First show `p ∣ g m` for every `m : M` by using `M.span_range_divFrob`.
    have hp_dvd : ∀ m : M.Carrier, (p : Acris (p := p)) ∣ asAcrisP (g.toLinearMap m) := by
      let S : Submodule ℤ_[p] M.Carrier :=
        { carrier := { m : M.Carrier | (p : Acris (p := p)) ∣ asAcrisP (g.toLinearMap m) }
          add_mem' := fun {m₁ m₂} h₁ h₂ => by
            change (p : Acris (p := p)) ∣ asAcrisP (g.toLinearMap (m₁ + m₂))
            have hadd : asAcrisP (g.toLinearMap (m₁ + m₂)) =
                asAcrisP (g.toLinearMap m₁) + asAcrisP (g.toLinearMap m₂) :=
              LinearMap.map_add g.toLinearMap m₁ m₂
            rw [hadd]
            exact dvd_add h₁ h₂
          zero_mem' := by
            change (p : Acris (p := p)) ∣ asAcrisP (g.toLinearMap 0)
            have hz : asAcrisP (g.toLinearMap 0) = 0 := LinearMap.map_zero g.toLinearMap
            rw [hz]
            exact dvd_zero _
          smul_mem' := fun c {m} hm => by
            change (p : Acris (p := p)) ∣ asAcrisP (g.toLinearMap (c • m))
            have hsm : asAcrisP (g.toLinearMap (c • m)) = c • asAcrisP (g.toLinearMap m) :=
              LinearMap.map_smul g.toLinearMap c m
            rw [hsm, Algebra.smul_def]
            exact dvd_mul_of_dvd_right hm _ }
      have htop : (⊤ : Submodule ℤ_[p] M.Carrier) ≤ S := by
        rw [← M.span_range_divFrob, Submodule.span_le]
        rintro _ ⟨_, ⟨i, rfl⟩, ⟨x, rfl⟩⟩
        have hx_pd : asAcrisP (g.toLinearMap x.1) ∈ Acris.pdFil (p := p) (p - 1) := by
          rw [Acris.pdFil_eq_fil (by omega : p - 1 ≤ p)]
          simp only [Acris.fil, Ideal.mem_comap, hg x.1, Ideal.zero_mem]
        have hfrob_dvd : (p : Acris (p := p)) ^ (p - 1) ∣
            Acris.frob (asAcrisP (g.toLinearMap x.1)) :=
          Acris.p_pow_dvd_frob_of_mem_pdFil (r := p - 1) (le_refl _) hx_pd
        have hi_le : i.1 ≤ p - 1 := by omega
        have hcomm : (p : Acris (p := p)) ^ i.1 * asAcrisP (g.toLinearMap (M.divFrob i.1 x)) =
            Acris.frob (asAcrisP (g.toLinearMap x.1)) := by
          have hc := g.comm_divFrob i.1 hi_le x
          change (p : Acris (p := p)) ^ i.1 * asAcrisP (g.toLinearMap (M.divFrob i.1 x)) = _
          rw [hc]
          exact Acris.p_pow_mul_divFrob i.1 hi_le ⟨asAcrisP (g.toLinearMap x.1), g.map_fil i.1 hi_le ⟨x.1, x.2, rfl⟩⟩
        rcases hfrob_dvd with ⟨w, hw⟩
        have hexp : p - 1 = i.1 + (p - 1 - i.1) := by omega
        have hpow_split : (p : Acris (p := p)) ^ (p - 1) =
            (p : Acris (p := p)) ^ i.1 * (p : Acris (p := p)) ^ (p - 1 - i.1) := by
          rw [← pow_add, ← hexp]
        have hmul_eq : (p : Acris (p := p)) ^ i.1 * asAcrisP (g.toLinearMap (M.divFrob i.1 x)) =
            (p : Acris (p := p)) ^ i.1 * ((p : Acris (p := p)) ^ (p - 1 - i.1) * w) := by
          rw [hcomm, hw, hpow_split, mul_assoc]
        have hcancel : asAcrisP (g.toLinearMap (M.divFrob i.1 x)) =
            (p : Acris (p := p)) ^ (p - 1 - i.1) * w :=
          Acris.p_pow_regular (p := p) i.1 hmul_eq
        have hpos : 1 ≤ p - 1 - i.1 := by have := i.2; omega
        show (p : Acris (p := p)) ∣ asAcrisP (g.toLinearMap (M.divFrob i.1 x))
        rw [hcancel]
        exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) w
      intro m
      exact htop trivial
    -- Define `g' m` as the unique quotient of `g m` by `p`.
    choose q hq using hp_dvd
    let qLin : M.Carrier →ₗ[ℤ_[p]] Acris (p := p) :=
      { toFun := q
        map_add' := fun m₁ m₂ => Acris.p_regular (p := p) (by
          change (p : Acris (p := p)) * q (m₁ + m₂) = (p : Acris (p := p)) * (q m₁ + q m₂)
          have hadd : asAcrisP (g.toLinearMap (m₁ + m₂)) =
              asAcrisP (g.toLinearMap m₁) + asAcrisP (g.toLinearMap m₂) :=
            LinearMap.map_add g.toLinearMap m₁ m₂
          rw [mul_add, ← hq m₁, ← hq m₂, ← hq (m₁ + m₂), hadd])
        map_smul' := fun c m => Acris.p_regular (p := p) (by
          change (p : Acris (p := p)) * q (c • m) = (p : Acris (p := p)) * (c • q m)
          have hsm : asAcrisP (g.toLinearMap (c • m)) = c • asAcrisP (g.toLinearMap m) :=
            LinearMap.map_smul g.toLinearMap c m
          rw [← hq (c • m), hsm, Algebra.smul_def, Algebra.smul_def, hq m]
          ring) }
    have hq_fil : ∀ (i : ℕ) (hi : i ≤ p - 1),
        Submodule.map qLin (M.fil i) ≤ (Acris.pdFil (p := p) i).restrictScalars ℤ_[p] := by
      intro i hi
      rintro _ ⟨m, hm, rfl⟩
      apply Acris.pdFil_p_saturated (by omega : i ≤ p)
      change (p : Acris (p := p)) * q m ∈ Acris.pdFil (p := p) i
      rw [← hq m]
      exact g.map_fil i hi ⟨m, hm, rfl⟩
    let g' : TcrisHom M ((AcrisPeriodTarget (p := p)).compGroupHom (toGp (Γ := Γ))) :=
      { toLinearMap := qLin
        map_fil := hq_fil
        comm_divFrob := fun i hi m => by
          apply Acris.p_pow_regular (p := p) (i + 1)
          change (p : Acris (p := p)) ^ (i + 1) * q (M.divFrob i m) =
            (p : Acris (p := p)) ^ (i + 1) *
              Acris.divFrob i hi ⟨q m.1, hq_fil i hi ⟨m.1, m.2, rfl⟩⟩
          rw [pow_succ, mul_assoc, ← hq (M.divFrob i m)]
          have h1 : (p : Acris (p := p)) ^ i * asAcrisP (g.toLinearMap (M.divFrob i m)) =
              Acris.frob (asAcrisP (g.toLinearMap m.1)) := by
            have hc := g.comm_divFrob i hi m
            change (p : Acris (p := p)) ^ i * asAcrisP (g.toLinearMap (M.divFrob i m)) = _
            rw [hc]
            exact Acris.p_pow_mul_divFrob i hi ⟨asAcrisP (g.toLinearMap m.1), g.map_fil i hi ⟨m.1, m.2, rfl⟩⟩
          rw [h1, hq m.1, map_mul, map_natCast, mul_assoc,
            mul_comm (p : Acris (p := p)) (Acris.divFrob i hi _), ← mul_assoc,
            Acris.p_pow_mul_divFrob]
          ring }
    refine ⟨g', TcrisHom.ext fun m => ?_, fun m => ?_⟩
    · change (p : ℤ_[p]) • q m = asAcrisP (g.toLinearMap m)
      rw [Algebra.smul_def, map_natCast, ← hq m]
    · have hpm : (p : BdRPlus (p := p)) * Acris.toBdRPlus (p := p) (q m) = 0 := by
        rw [← map_natCast (Acris.toBdRPlus (p := p)), ← map_mul, ← hq m]
        exact hg m
      have hp0 : (p : BdRPlus (p := p)) ≠ 0 := by
        intro h0
        have h1 : (p : BdR (p := p)) = 0 := by
          rw [← map_natCast (algebraMap (BdRPlus (p := p)) (BdR (p := p))), h0, map_zero]
        have hpq : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
        have h2 : algebraMap ℚ_[p] (BdR (p := p)) (p : ℚ_[p]) = 0 := by
          simpa [map_natCast] using h1
        exact hpq ((algebraMap ℚ_[p] (BdR (p := p))).injective (h2.trans (map_zero _).symm))
      exact (mul_eq_zero.mp hpm).resolve_left hp0
  -- Step 2: By induction on `k`, `p^k ∣ f m` for every `k : ℕ` and `m : M`.
  have hpow_dvd : ∀ k : ℕ, ∃ g : TcrisHom M ((AcrisPeriodTarget (p := p)).compGroupHom (toGp (Γ := Γ))),
      ((p : ℤ_[p]) ^ k) • g = f ∧
      (∀ m : M.Carrier, Acris.toBdRPlus (p := p) (asAcrisP (g.toLinearMap m)) = 0) := by
    intro k
    induction k with
    | zero => exact ⟨f, by simp, hf⟩
    | succ k ih =>
      rcases ih with ⟨g, hg_eq, hg_bdr⟩
      rcases hdiv_step g hg_bdr with ⟨g', hg'_eq, hg'_bdr⟩
      refine ⟨g', ?_, hg'_bdr⟩
      rw [pow_succ, mul_smul, hg'_eq, hg_eq]
  -- Step 3: Use `p`-adic Hausdorffness of `A_cris` to conclude `f m = 0`.
  have hcomp : IsAdicComplete (Ideal.span {(p : Acris (p := p))}) (Acris (p := p)) :=
    (AcrisObj (p := p)).property.complete
  ext m
  change asAcrisP (f.toLinearMap m) = 0
  apply hcomp.toIsHausdorff.haus'
  intro k
  rcases hpow_dvd k with ⟨g, hg_eq, _⟩
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  refine ⟨asAcrisP (g.toLinearMap m), ?_⟩
  have hm := congrArg (fun h => asAcrisP (h.toLinearMap m)) hg_eq
  rw [← hm]
  change ((p : ℤ_[p]) ^ k) • asAcrisP (g.toLinearMap m) =
    (p : Acris (p := p)) ^ k * asAcrisP (g.toLinearMap m)
  rw [Algebra.smul_def, map_pow, map_natCast]

/-- **Injectivity of `IsStronglyDivisible.compToBcrisLattice`**:
for any strongly divisible lattice `M ⊂ D_cris(L^∨)` and any `B_cris`-linear isomorphism
`eComp : B_cris ⊗ M ≃ B_cris ⊗ L^∨`, the comparison map
`compToBcrisLattice b eComp : T_cris^*(M, A_cris) → B_cris ⊗ L` is injective. -/
theorem IsStronglyDivisible.compToBcrisLattice_injective
    {L : Type*} [AddCommGroup L] [Module ℤ_[p] L]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℤ_[p] L)
    {ρDual : Representation ℤ_[p] Γ (Module.Dual ℤ_[p] L)}
    {M : @Submodule ℤ_[p] (Dcris (p := p) ρDual) _ _ (Dcris.moduleCoeff (p := p) ρDual)}
    (hM : IsStronglyDivisible (p := p) ρDual M)
    (eComp : (Bcris (p := p) ⊗[ℤ_[p]] (hM.toFLModule).Carrier) ≃ₗ[Bcris (p := p)]
      (Bcris (p := p) ⊗[ℤ_[p]] Module.Dual ℤ_[p] L)) :
    Function.Injective (hM.compToBcrisLattice b eComp) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  -- Extract that every coordinate `compToBcrisDual eComp f (b.dualBasis i) = 0`.
  let bB := b.baseChange (Bcris (p := p))
  have hcoord0 : ∀ i : ι, hM.compToBcrisDual eComp f (b.dualBasis i) = 0 := by
    intro i
    have hrepr := congrArg (fun x => bB.repr x i) hf
    rw [map_zero, Finsupp.zero_apply] at hrepr
    change bB.repr (∑ j : ι, (hM.compToBcrisDual eComp f (b.dualBasis j)) ⊗ₜ[ℤ_[p]] b j) i = 0 at hrepr
    rw [map_sum, Finsupp.finsetSum_apply] at hrepr
    have hterm : ∀ j : ι,
        bB.repr ((hM.compToBcrisDual eComp f (b.dualBasis j)) ⊗ₜ[ℤ_[p]] b j) i =
        if j = i then hM.compToBcrisDual eComp f (b.dualBasis j) else 0 := by
      intro j
      have h1 : (hM.compToBcrisDual eComp f (b.dualBasis j)) ⊗ₜ[ℤ_[p]] b j =
          (hM.compToBcrisDual eComp f (b.dualBasis j)) • bB j := by
        rw [Module.Basis.baseChange_apply, smul_tmul', smul_eq_mul, mul_one]
      rw [h1, map_smul, Finsupp.smul_apply, smul_eq_mul, bB.repr_self, Finsupp.single_apply]
      split_ifs <;> simp
    simp_rw [hterm] at hrepr
    simpa using hrepr
  -- Deduce `compToBcrisDual eComp f φ = 0` for all `φ : L^∨`.
  have hdual0 : ∀ φ : Module.Dual ℤ_[p] L, hM.compToBcrisDual eComp f φ = 0 := by
    intro φ
    rw [← b.dualBasis.sum_repr φ, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_smul, hcoord0 i, smul_zero]
  -- Deduce `liftToBcris f (eComp.symm z) = 0` for all `z : B_cris ⊗ L^∨`, hence for `z = eComp (1 ⊗ m)`.
  let liftB : (Bcris (p := p) ⊗[ℤ_[p]] (hM.toFLModule).Carrier) →ₗ[Bcris (p := p)] Bcris (p := p) :=
    AlgebraTensorModule.lift
      { toFun := fun c =>
          { toFun := fun m => c * algebraMap (Acris (p := p)) (Bcris (p := p)) (asAcrisP (f.toLinearMap m))
            map_add' := fun m₁ m₂ => by
              have hadd : asAcrisP (f.toLinearMap (m₁ + m₂)) =
                  asAcrisP (f.toLinearMap m₁) + asAcrisP (f.toLinearMap m₂) :=
                LinearMap.map_add f.toLinearMap m₁ m₂
              rw [hadd, map_add, mul_add]
            map_smul' := fun r m => by
              have hsm : asAcrisP (f.toLinearMap (r • m)) = r • asAcrisP (f.toLinearMap m) :=
                LinearMap.map_smul f.toLinearMap r m
              rw [hsm]
              change c * algebraMap (Acris (p := p)) (Bcris (p := p)) (r • asAcrisP (f.toLinearMap m)) =
                r • (c * algebraMap (Acris (p := p)) (Bcris (p := p)) (asAcrisP (f.toLinearMap m)))
              rw [Algebra.smul_def, map_mul,
                ← IsScalarTower.algebraMap_apply ℤ_[p] (Acris (p := p)) (Bcris (p := p)),
                Algebra.smul_def]
              ring }
        map_add' := fun c₁ c₂ => LinearMap.ext fun m => add_mul c₁ c₂ _
        map_smul' := fun r c => LinearMap.ext fun m => by
          change (r * c) * _ = r * (c * _)
          ring }
  have hlift_symm : ∀ z : Bcris (p := p) ⊗[ℤ_[p]] Module.Dual ℤ_[p] L,
      liftB (eComp.symm z) = 0 := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul c φ =>
      have h1 : c ⊗ₜ[ℤ_[p]] φ = c • ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] φ) := by
        rw [smul_tmul', smul_eq_mul, mul_one]
      rw [h1, map_smul, map_smul]
      have h2 : liftB (eComp.symm ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] φ)) =
          hM.compToBcrisDual eComp f φ := rfl
      rw [h2, hdual0 φ, smul_zero]
    | add z₁ z₂ hz₁ hz₂ =>
      rw [map_add, map_add, hz₁, hz₂, add_zero]
  -- Evaluate at `z = eComp (1 ⊗ m)` to get `algebraMap Acris Bcris (f m) = 0`.
  apply TcrisHom.eq_zero_of_toBdRPlus_eq_zero f
  intro m
  apply Acris.toBdRPlus_eq_zero_of_algebraMap_Bcris_eq_zero
  have hm := hlift_symm (eComp ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] m))
  rw [LinearEquiv.symm_apply_apply] at hm
  simpa [liftB] using hm

/-- **`Γ`-Equivariance of `compToBcrisDual`**:
if `eComp : B_cris ⊗ M ≃ B_cris ⊗ T` is `Γ`-equivariant, then
`compToBcrisDual eComp (g • f) (ρ g t) = toGp g • compToBcrisDual eComp f t`. -/
theorem IsStronglyDivisible.compToBcrisDual_galAct
    {T : Type*} [AddCommGroup T] [Module ℤ_[p] T]
    {ρ : Representation ℤ_[p] Γ T}
    {M : @Submodule ℤ_[p] (Dcris (p := p) ρ) _ _ (Dcris.moduleCoeff (p := p) ρ)}
    (hM : IsStronglyDivisible (p := p) ρ M)
    (eComp : (Bcris (p := p) ⊗[ℤ_[p]] (hM.toFLModule).Carrier) ≃ₗ[Bcris (p := p)]
      (Bcris (p := p) ⊗[ℤ_[p]] T))
    (heComp_gal : ∀ (g : Γ) (m : M),
      TensorProduct.map (Bcris.galActHom (p := p) (toGp g)).toLinearMap (ρ g)
          (eComp ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] m)) =
        eComp ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] m))
    (g : Γ)
    (f : TcrisHom hM.toFLModule ((AcrisPeriodTarget (p := p)).compGroupHom (toGp (Γ := Γ))))
    (t : T) :
    hM.compToBcrisDual eComp
        (TcrisHom.galAction hM.toFLModule
          ((AcrisPeriodTarget (p := p)).compGroupHom (toGp (Γ := Γ))) g f) (ρ g t) =
      Bcris.galActHom (p := p) (toGp g) (hM.compToBcrisDual eComp f t) := by
  let gActM : (Bcris (p := p) ⊗[ℤ_[p]] (hM.toFLModule).Carrier) →ₗ[ℤ_[p]]
      (Bcris (p := p) ⊗[ℤ_[p]] (hM.toFLModule).Carrier) :=
    TensorProduct.map (Bcris.galActHom (p := p) (toGp g)).toLinearMap LinearMap.id
  let gActT : (Bcris (p := p) ⊗[ℤ_[p]] T) →ₗ[ℤ_[p]] (Bcris (p := p) ⊗[ℤ_[p]] T) :=
    TensorProduct.map (Bcris.galActHom (p := p) (toGp g)).toLinearMap (ρ g)
  have heComp_eq : ∀ z : Bcris (p := p) ⊗[ℤ_[p]] (hM.toFLModule).Carrier,
      eComp (gActM z) = gActT (eComp z) := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul c m =>
      have hcm : c ⊗ₜ[ℤ_[p]] m = c • ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] m) := by
        rw [smul_tmul', smul_eq_mul, mul_one]
      have hgm : gActM (c ⊗ₜ[ℤ_[p]] m) =
          (Bcris.galActHom (p := p) (toGp g) c) • ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] m) := by
        simp [gActM, smul_tmul']
      rw [hgm, map_smul, hcm, map_smul]
      have hg_smul : ∀ (a : Bcris (p := p)) (w : Bcris (p := p) ⊗[ℤ_[p]] T),
          gActT (a • w) = (Bcris.galActHom (p := p) (toGp g) a) • gActT w := by
        intro a w
        induction w using TensorProduct.inductionOn with
        | tmul b s =>
          simp only [gActT, smul_tmul', TensorProduct.map_tmul, AlgHom.toLinearMap_apply,
            smul_eq_mul, map_mul]
        | add w₁ w₂ hw₁ hw₂ => simp only [smul_add, map_add, hw₁, hw₂]
      rw [hg_smul, heComp_gal g m]
    | add z₁ z₂ hz₁ hz₂ => simp only [map_add, hz₁, hz₂]
  have hsymm : eComp.symm ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] ρ g t) =
      gActM (eComp.symm ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] t)) := by
    apply eComp.injective
    rw [LinearEquiv.apply_symm_apply, heComp_eq, LinearEquiv.apply_symm_apply]
    simp [gActT]
  dsimp only [IsStronglyDivisible.compToBcrisDual, LinearMap.coe_mk, AddHom.coe_mk]
  rw [hsymm]
  generalize eComp.symm ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] t) = z
  induction z using TensorProduct.inductionOn with
  | tmul c m =>
    simp only [gActM, TensorProduct.map_tmul, AlgHom.toLinearMap_apply, LinearMap.id_coe, id_eq]
    change Bcris.galActHom (p := p) (toGp g) c *
        algebraMap (Acris (p := p)) (Bcris (p := p)) (Acris.galAct (toGp g) (asAcrisP (f.toLinearMap m))) =
      Bcris.galActHom (p := p) (toGp g)
        (c * algebraMap (Acris (p := p)) (Bcris (p := p)) (asAcrisP (f.toLinearMap m)))
    rw [map_mul, Bcris.galActHom_algebraMap]
  | add z₁ z₂ hz₁ hz₂ => simp only [map_add, hz₁, hz₂]

/-- **`Γ`-Equivariance of `compToBcrisLattice`**:
`compToBcrisLattice b eComp (g • f) = (Bcris.galActHom (toGp g) ⊗ ρ g) (compToBcrisLattice b eComp f)`. -/
theorem IsStronglyDivisible.compToBcrisLattice_galAct
    {L : Type*} [AddCommGroup L] [Module ℤ_[p] L]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℤ_[p] L)
    {ρ : Representation ℤ_[p] Γ L}
    {M : @Submodule ℤ_[p] (Dcris (p := p) (dualRep ρ)) _ _ (Dcris.moduleCoeff (p := p) (dualRep ρ))}
    (hM : IsStronglyDivisible (p := p) (dualRep ρ) M)
    (eComp : (Bcris (p := p) ⊗[ℤ_[p]] (hM.toFLModule).Carrier) ≃ₗ[Bcris (p := p)]
      (Bcris (p := p) ⊗[ℤ_[p]] Module.Dual ℤ_[p] L))
    (heComp_gal : ∀ (g : Γ) (m : M),
      TensorProduct.map (Bcris.galActHom (p := p) (toGp g)).toLinearMap (dualRep ρ g)
          (eComp ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] m)) =
        eComp ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] m))
    (g : Γ)
    (f : TcrisHom hM.toFLModule ((AcrisPeriodTarget (p := p)).compGroupHom (toGp (Γ := Γ)))) :
    hM.compToBcrisLattice b eComp
        (TcrisHom.galAction hM.toFLModule
          ((AcrisPeriodTarget (p := p)).compGroupHom (toGp (Γ := Γ))) g f) =
      TensorProduct.map (Bcris.galActHom (p := p) (toGp g)).toLinearMap (ρ g)
        (hM.compToBcrisLattice b eComp f) := by
  change ∑ j : ι, (hM.compToBcrisDual eComp (TcrisHom.galAction _ _ g f) (b.dualBasis j)) ⊗ₜ[ℤ_[p]] b j =
    TensorProduct.map (Bcris.galActHom (p := p) (toGp g)).toLinearMap (ρ g)
      (∑ i : ι, (hM.compToBcrisDual eComp f (b.dualBasis i)) ⊗ₜ[ℤ_[p]] b i)
  rw [map_sum]
  have hrhs : ∀ i : ι,
      TensorProduct.map (Bcris.galActHom (p := p) (toGp g)).toLinearMap (ρ g)
        ((hM.compToBcrisDual eComp f (b.dualBasis i)) ⊗ₜ[ℤ_[p]] b i) =
      ∑ j : ι,
        ((b.dualBasis j (ρ g (b i))) •
          Bcris.galActHom (p := p) (toGp g) (hM.compToBcrisDual eComp f (b.dualBasis i))) ⊗ₜ[ℤ_[p]] b j := by
    intro i
    simp only [TensorProduct.map_tmul, AlgHom.toLinearMap_apply]
    conv_lhs => rw [← b.sum_repr (ρ g (b i))]
    rw [tmul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    congr 1
    have hrepr : b.repr (ρ g (b i)) j = b.dualBasis j (ρ g (b i)) := by
      conv_rhs => rw [← b.sum_repr (ρ g (b i)), map_sum]
      have hterm : ∀ k : ι, b.dualBasis j (b.repr (ρ g (b i)) k • b k) =
          if k = j then b.repr (ρ g (b i)) k else 0 := by
        intro k
        rw [map_smul, b.dualBasis_apply_self, smul_eq_mul]
        split_ifs with hkj
        · rw [hkj, mul_one]
        · rw [mul_zero]
      simp_rw [hterm]
      simp
    rw [hrepr]
  simp_rw [hrhs]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← sum_tmul]
  congr 1
  have hdual_sum : ∑ i : ι, (b.dualBasis j (ρ g (b i))) • b.dualBasis i =
      dualRep ρ g⁻¹ (b.dualBasis j) := by
    apply b.ext
    intro k
    simp [Finsupp.single_apply, dualRep_apply]
  have hinv : dualRep ρ g (dualRep ρ g⁻¹ (b.dualBasis j)) = b.dualBasis j := by
    change (dualRep ρ g * dualRep ρ g⁻¹) (b.dualBasis j) = b.dualBasis j
    rw [← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
  calc hM.compToBcrisDual eComp (TcrisHom.galAction _ _ g f) (b.dualBasis j)
      = hM.compToBcrisDual eComp (TcrisHom.galAction _ _ g f)
          (dualRep ρ g (dualRep ρ g⁻¹ (b.dualBasis j))) := by rw [hinv]
    _ = Bcris.galActHom (p := p) (toGp g)
          (hM.compToBcrisDual eComp f (dualRep ρ g⁻¹ (b.dualBasis j))) :=
        hM.compToBcrisDual_galAct eComp heComp_gal g f _
    _ = Bcris.galActHom (p := p) (toGp g)
          (hM.compToBcrisDual eComp f (∑ i : ι, (b.dualBasis j (ρ g (b i))) • b.dualBasis i)) := by
        rw [hdual_sum]
    _ = ∑ i : ι, (b.dualBasis j (ρ g (b i))) •
          Bcris.galActHom (p := p) (toGp g) (hM.compToBcrisDual eComp f (b.dualBasis i)) := by
        rw [map_sum, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, map_smul]

/-- Helper: `f (Φ^0 m) = Acris.frob (f m)` for every `f : TcrisHom hM.toFLModule Acris` and `m : M`. -/
lemma TcrisHom.apply_divFrob_zero
    {T : Type*} [AddCommGroup T] [Module ℤ_[p] T]
    {ρ : Representation ℤ_[p] Γ T}
    {M : @Submodule ℤ_[p] (Dcris (p := p) ρ) _ _ (Dcris.moduleCoeff (p := p) ρ)}
    (hM : IsStronglyDivisible (p := p) ρ M)
    (f : TcrisHom hM.toFLModule ((AcrisPeriodTarget (p := p)).compGroupHom (toGp (Γ := Γ))))
    (m : M) :
    asAcrisP (f.toLinearMap ((hM.toFLModule).divFrob 0 ⟨m, hM.fil_zero m.1 m.2⟩)) =
      Acris.frob (asAcrisP (f.toLinearMap m)) := by
  have h1 := f.comm_divFrob 0 (Nat.zero_le _) ⟨m, hM.fil_zero m.1 m.2⟩
  have h2 := Acris.p_pow_mul_divFrob (p := p) 0 (Nat.zero_le _)
    ⟨asAcrisP (f.toLinearMap m), f.map_fil 0 (Nat.zero_le _) ⟨m, hM.fil_zero m.1 m.2, rfl⟩⟩
  simp only [pow_zero, one_mul] at h2
  exact h1.trans h2

/-- **`Bcris.frob`-Invariance of `compToBcrisDual`**:
whenever `eComp : B_cris ⊗ M ≃ B_cris ⊗ L^∨` extends `lift.toAcrisTensor`, every coordinate
`c = compToBcrisDual eComp f φ ∈ B_cris` satisfies `Bcris.frob c = c`. -/
theorem IsStronglyDivisible.compToBcrisDual_frob_fixed
    {L : Type*} [AddCommGroup L] [Module ℤ_[p] L]
    {ρ : Representation ℤ_[p] Γ L}
    {M : @Submodule ℤ_[p] (Dcris (p := p) (dualRep ρ)) _ _ (Dcris.moduleCoeff (p := p) (dualRep ρ))}
    {hM : IsStronglyDivisible (p := p) (dualRep ρ) M}
    (lift : AcrisIntegralLift (p := p) ρ hM)
    (eComp : (Bcris (p := p) ⊗[ℤ_[p]] (hM.toFLModule).Carrier) ≃ₗ[Bcris (p := p)]
      (Bcris (p := p) ⊗[ℤ_[p]] Module.Dual ℤ_[p] L))
    (heComp : ∀ m : M,
      eComp ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] m) =
        TensorProduct.map
          (IsScalarTower.toAlgHom ℤ_[p] (Acris (p := p)) (Bcris (p := p))).toLinearMap
          LinearMap.id (lift.toAcrisTensor m))
    (f : TcrisHom hM.toFLModule ((AcrisPeriodTarget (p := p)).compGroupHom (toGp (Γ := Γ))))
    (φ : Module.Dual ℤ_[p] L) :
    Bcris.frob (p := p) (hM.compToBcrisDual eComp f φ) = hM.compToBcrisDual eComp f φ := by
  let phiM : (hM.toFLModule).Carrier →ₗ[ℤ_[p]] (hM.toFLModule).Carrier :=
    { toFun := fun m => (hM.toFLModule).divFrob 0 ⟨m, hM.fil_zero m.1 m.2⟩
      map_add' := fun m₁ m₂ => (hM.toFLModule).divFrob 0 |>.map_add ⟨m₁, hM.fil_zero m₁.1 m₁.2⟩
        ⟨m₂, hM.fil_zero m₂.1 m₂.2⟩
      map_smul' := fun c m => (hM.toFLModule).divFrob 0 |>.map_smul c ⟨m, hM.fil_zero m.1 m.2⟩ }
  let frobBM : (Bcris (p := p) ⊗[ℤ_[p]] (hM.toFLModule).Carrier) →ₗ[ℤ_[p]]
      (Bcris (p := p) ⊗[ℤ_[p]] (hM.toFLModule).Carrier) :=
    TensorProduct.map (Bcris.frob (p := p)).toLinearMap phiM
  let frobBL : (Bcris (p := p) ⊗[ℤ_[p]] Module.Dual ℤ_[p] L) →ₗ[ℤ_[p]]
      (Bcris (p := p) ⊗[ℤ_[p]] Module.Dual ℤ_[p] L) :=
    TensorProduct.map (Bcris.frob (p := p)).toLinearMap LinearMap.id
  have heComp_frob : ∀ z : Bcris (p := p) ⊗[ℤ_[p]] (hM.toFLModule).Carrier,
      eComp (frobBM z) = frobBL (eComp z) := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul c m =>
      have hcm : c ⊗ₜ[ℤ_[p]] m = c • ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] m) := by
        rw [smul_tmul', smul_eq_mul, mul_one]
      have hfm : frobBM (c ⊗ₜ[ℤ_[p]] m) =
          (Bcris.frob (p := p) c) • ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] phiM m) := by
        simp [frobBM, smul_tmul']
      rw [hfm, map_smul, hcm, map_smul]
      have hf_smul : ∀ (a : Bcris (p := p)) (w : Bcris (p := p) ⊗[ℤ_[p]] Module.Dual ℤ_[p] L),
          frobBL (a • w) = (Bcris.frob (p := p) a) • frobBL w := by
        intro a w
        induction w using TensorProduct.inductionOn with
        | tmul b s =>
          simp only [frobBL, smul_tmul', TensorProduct.map_tmul, AlgHom.toLinearMap_apply,
            LinearMap.id_coe, id_eq, smul_eq_mul, map_mul]
        | add w₁ w₂ hw₁ hw₂ => simp only [smul_add, map_add, hw₁, hw₂]
      rw [hf_smul, heComp (phiM m), heComp m]
      congr 1
      have hfc : frobTensorAcris (p := p) (lift.toAcrisTensor m) =
          lift.toAcrisTensor (phiM m) := by
        have h1 := lift.frob_compat 0 ⟨m, hM.fil_zero m.1 m.2⟩
        simp only [pow_zero, one_smul] at h1
        exact h1
      change TensorProduct.map
          (IsScalarTower.toAlgHom ℤ_[p] (Acris (p := p)) (Bcris (p := p))).toLinearMap LinearMap.id
          (lift.toAcrisTensor (phiM m)) = _
      rw [← hfc]
      generalize lift.toAcrisTensor m = u
      induction u using TensorProduct.inductionOn with
      | tmul a ψ =>
        simp only [frobTensorAcris, frobBL, TensorProduct.map_tmul, AlgHom.toLinearMap_apply,
          LinearMap.id_coe, id_eq]
        change (algebraMap (Acris (p := p)) (Bcris (p := p)) (Acris.frob a)) ⊗ₜ[ℤ_[p]] ψ =
          (Bcris.frob (algebraMap (Acris (p := p)) (Bcris (p := p)) a)) ⊗ₜ[ℤ_[p]] ψ
        rw [Bcris.frob_algebraMap]
      | add u₁ u₂ hu₁ hu₂ => simp only [map_add, hu₁, hu₂]
    | add z₁ z₂ hz₁ hz₂ => simp only [map_add, hz₁, hz₂]
  have hfixed : frobBM (eComp.symm ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] φ)) =
      eComp.symm ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] φ) := by
    apply eComp.injective
    rw [heComp_frob, LinearEquiv.apply_symm_apply]
    simp [frobBL]
  dsimp only [IsStronglyDivisible.compToBcrisDual, LinearMap.coe_mk, AddHom.coe_mk]
  conv_rhs => rw [← hfixed]
  generalize eComp.symm ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] φ) = z
  induction z using TensorProduct.inductionOn with
  | tmul c m =>
    simp only [frobBM, TensorProduct.map_tmul, AlgHom.toLinearMap_apply]
    change Bcris.frob (c * algebraMap (Acris (p := p)) (Bcris (p := p)) (asAcrisP (f.toLinearMap m))) =
      Bcris.frob c * algebraMap (Acris (p := p)) (Bcris (p := p)) (asAcrisP (f.toLinearMap (phiM m)))
    have hphi : asAcrisP (f.toLinearMap (phiM m)) = Acris.frob (asAcrisP (f.toLinearMap m)) :=
      TcrisHom.apply_divFrob_zero hM f m
    rw [map_mul, Bcris.frob_algebraMap, hphi]
  | add z₁ z₂ hz₁ hz₂ => simp only [map_add, hz₁, hz₂]

/-- **`ℚ_[p]`-Rationality of `compToBcrisLattice`** (via `B_max^{φ = 1} ∩ B_dR^+ = ℚ_[p]`):
for any `f ∈ T_cris^*(M, A_cris)` whose coordinates `Bcris.toBmax (compToBcrisDual eComp f (b.dualBasis i))`
lie in `Fil^0 = B_dR^+`, the image of `compToBcrisLattice b eComp f` in `B_max ⊗ L` lands in
`ℚ_[p] ⊗_{ℤ_[p]} L` (i.e. `∑ i, (algebraMap ℚ_[p] B_max a_i) ⊗ₜ b i`). -/
theorem IsStronglyDivisible.compToBcrisLattice_mem_Qp
    {L : Type*} [AddCommGroup L] [Module ℤ_[p] L]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℤ_[p] L)
    {ρ : Representation ℤ_[p] Γ L}
    {M : @Submodule ℤ_[p] (Dcris (p := p) (dualRep ρ)) _ _ (Dcris.moduleCoeff (p := p) (dualRep ρ))}
    {hM : IsStronglyDivisible (p := p) (dualRep ρ) M}
    (lift : AcrisIntegralLift (p := p) ρ hM)
    (eComp : (Bcris (p := p) ⊗[ℤ_[p]] (hM.toFLModule).Carrier) ≃ₗ[Bcris (p := p)]
      (Bcris (p := p) ⊗[ℤ_[p]] Module.Dual ℤ_[p] L))
    (heComp : ∀ m : M,
      eComp ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] m) =
        TensorProduct.map
          (IsScalarTower.toAlgHom ℤ_[p] (Acris (p := p)) (Bcris (p := p))).toLinearMap
          LinearMap.id (lift.toAcrisTensor m))
    (f : TcrisHom hM.toFLModule ((AcrisPeriodTarget (p := p)).compGroupHom (toGp (Γ := Γ))))
    (hfil0 : ∀ i : ι, ∃ x : BdRPlus (p := p),
      algebraMap (BdRPlus (p := p)) (BdR (p := p)) x =
        algebraMap (Bmax (p := p)) (BdR (p := p))
          (Bcris.toBmax (p := p) (hM.compToBcrisDual eComp f (b.dualBasis i)))) :
    ∃ a : ι → ℚ_[p],
      TensorProduct.map (Bcris.toBmax (p := p)).toLinearMap LinearMap.id
          (hM.compToBcrisLattice b eComp f) =
        ∑ i : ι, (algebraMap ℚ_[p] (Bmax (p := p)) (a i)) ⊗ₜ[ℤ_[p]] b i := by
  have hex : ∀ i : ι, ∃ a : ℚ_[p],
      algebraMap ℚ_[p] (Bmax (p := p)) a =
        Bcris.toBmax (p := p) (hM.compToBcrisDual eComp f (b.dualBasis i)) := by
    intro i
    rcases hfil0 i with ⟨x, hx⟩
    have hfrob : frobEnd (Bcris.toBmax (p := p) (hM.compToBcrisDual eComp f (b.dualBasis i))) =
        Bcris.toBmax (p := p) (hM.compToBcrisDual eComp f (b.dualBasis i)) := by
      rw [← Bcris.toBmax_frob, IsStronglyDivisible.compToBcrisDual_frob_fixed lift eComp heComp f]
    exact Bmax.exists_padic_eq_of_frobEnd_fixed_chartFree hfrob hx.symm
  choose a ha using hex
  refine ⟨a, ?_⟩
  change TensorProduct.map (Bcris.toBmax (p := p)).toLinearMap LinearMap.id
      (∑ i : ι, (hM.compToBcrisDual eComp f (b.dualBasis i)) ⊗ₜ[ℤ_[p]] b i) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [TensorProduct.map_tmul, AlgHom.toLinearMap_apply, LinearMap.id_coe, id_eq, ha i]

/-- Helper: base-change of `A_cris`-scalar multiplication along `A_cris → B_cris`. -/
private lemma toBcrisTensor_smul {T : Type*} [AddCommGroup T] [Module ℤ_[p] T]
    (a : Acris (p := p)) (w : Acris (p := p) ⊗[ℤ_[p]] T) :
    TensorProduct.map
        (IsScalarTower.toAlgHom ℤ_[p] (Acris (p := p)) (Bcris (p := p))).toLinearMap
        (LinearMap.id : T →ₗ[ℤ_[p]] T) (a • w) =
      (algebraMap (Acris (p := p)) (Bcris (p := p)) a) •
        TensorProduct.map
          (IsScalarTower.toAlgHom ℤ_[p] (Acris (p := p)) (Bcris (p := p))).toLinearMap
          (LinearMap.id : T →ₗ[ℤ_[p]] T) w := by
  induction w using TensorProduct.inductionOn with
  | tmul d ψ =>
    change (algebraMap (Acris (p := p)) (Bcris (p := p)) (a * d)) ⊗ₜ[ℤ_[p]] ψ =
      (algebraMap (Acris (p := p)) (Bcris (p := p)) a) •
        ((algebraMap (Acris (p := p)) (Bcris (p := p)) d) ⊗ₜ[ℤ_[p]] ψ)
    rw [TensorProduct.smul_tmul', smul_eq_mul, map_mul]
  | add w₁ w₂ hw₁ hw₂ => rw [smul_add, map_add, map_add, smul_add, hw₁, hw₂]

/-- `A_cris`-linear extension `A_cris ⊗ M →ₗ[A_cris] A_cris` of `f : TcrisHom M Acris`. -/
private def liftToAcris {M : FLModule ℤ_[p] (RingHom.id ℤ_[p]) p}
    (f : TcrisHom M ((AcrisPeriodTarget (p := p)).compGroupHom (toGp (Γ := Γ)))) :
    (Acris (p := p) ⊗[ℤ_[p]] M.Carrier) →ₗ[Acris (p := p)] Acris (p := p) :=
  AlgebraTensorModule.lift
    { toFun := fun a =>
        { toFun := fun m => a * asAcrisP (f.toLinearMap m)
          map_add' := fun m₁ m₂ => by
            have hadd : asAcrisP (f.toLinearMap (m₁ + m₂)) =
                asAcrisP (f.toLinearMap m₁) + asAcrisP (f.toLinearMap m₂) :=
              LinearMap.map_add f.toLinearMap m₁ m₂
            rw [hadd, mul_add]
          map_smul' := fun r m => by
            have hsm : asAcrisP (f.toLinearMap (r • m)) = r • asAcrisP (f.toLinearMap m) :=
              LinearMap.map_smul f.toLinearMap r m
            rw [hsm]
            change a * (r • asAcrisP (f.toLinearMap m)) = r • (a * asAcrisP (f.toLinearMap m))
            rw [Algebra.smul_def, Algebra.smul_def]; ring }
      map_add' := fun a₁ a₂ => LinearMap.ext fun m => add_mul a₁ a₂ _
      map_smul' := fun r a => LinearMap.ext fun m => by change (r * a) * _ = r * (a * _); ring }

/-- Helper: `compToBcrisDual eComp f φ = algebraMap Acris Bcris (liftToAcris f zA)`
whenever `eComp.symm (1 ⊗ₜ φ) = (algebraMap Acris Bcris ⊗ id) zA`. -/
private lemma compToBcrisDual_eq_algebraMap_liftToAcris
    {T : Type*} [AddCommGroup T] [Module ℤ_[p] T]
    {ρ : Representation ℤ_[p] Γ T}
    {M : @Submodule ℤ_[p] (Dcris (p := p) ρ) _ _ (Dcris.moduleCoeff (p := p) ρ)}
    (hM : IsStronglyDivisible (p := p) ρ M)
    (eComp : (Bcris (p := p) ⊗[ℤ_[p]] (hM.toFLModule).Carrier) ≃ₗ[Bcris (p := p)]
      (Bcris (p := p) ⊗[ℤ_[p]] T))
    (f : TcrisHom hM.toFLModule ((AcrisPeriodTarget (p := p)).compGroupHom (toGp (Γ := Γ))))
    (φ : T) (zA : Acris (p := p) ⊗[ℤ_[p]] (hM.toFLModule).Carrier)
    (h : eComp.symm ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] φ) =
      TensorProduct.map
        (IsScalarTower.toAlgHom ℤ_[p] (Acris (p := p)) (Bcris (p := p))).toLinearMap
        LinearMap.id zA) :
    hM.compToBcrisDual eComp f φ =
      algebraMap (Acris (p := p)) (Bcris (p := p)) (liftToAcris (p := p) f zA) := by
  dsimp only [IsStronglyDivisible.compToBcrisDual, LinearMap.coe_mk, AddHom.coe_mk]
  rw [h]
  clear h
  induction zA using TensorProduct.inductionOn with
  | tmul a m =>
    change algebraMap (Acris (p := p)) (Bcris (p := p)) a *
        algebraMap (Acris (p := p)) (Bcris (p := p)) (asAcrisP (f.toLinearMap m)) =
      algebraMap (Acris (p := p)) (Bcris (p := p)) (a * asAcrisP (f.toLinearMap m))
    rw [map_mul]
  | add z₁ z₂ hz₁ hz₂ =>
    rw [LinearMap.map_add, LinearMap.map_add, LinearMap.map_add, map_add, hz₁, hz₂]

/-- Helper: `Acris.frob (liftToAcris f w) = liftToAcris f ((Acris.frob ⊗ Φ^0) w)`. -/
private lemma acris_frob_liftToAcris
    {T : Type*} [AddCommGroup T] [Module ℤ_[p] T]
    {ρ : Representation ℤ_[p] Γ T}
    {M : @Submodule ℤ_[p] (Dcris (p := p) ρ) _ _ (Dcris.moduleCoeff (p := p) ρ)}
    (hM : IsStronglyDivisible (p := p) ρ M)
    (f : TcrisHom hM.toFLModule ((AcrisPeriodTarget (p := p)).compGroupHom (toGp (Γ := Γ))))
    (phiM : (hM.toFLModule).Carrier →ₗ[ℤ_[p]] (hM.toFLModule).Carrier)
    (hphiM : ∀ m : M, phiM m = (hM.toFLModule).divFrob 0 ⟨m, hM.fil_zero m.1 m.2⟩)
    (w : Acris (p := p) ⊗[ℤ_[p]] (hM.toFLModule).Carrier) :
    Acris.frob (p := p) (liftToAcris (p := p) f w) =
      liftToAcris (p := p) f (TensorProduct.map (Acris.frob (p := p)).toLinearMap phiM w) := by
  induction w using TensorProduct.inductionOn with
  | tmul a m =>
    change Acris.frob (a * asAcrisP (f.toLinearMap m)) =
      Acris.frob a * asAcrisP (f.toLinearMap (phiM m))
    rw [hphiM m, TcrisHom.apply_divFrob_zero hM f m, map_mul]
  | add w₁ w₂ hw₁ hw₂ =>
    exact (congrArg (Acris.frob (p := p)) ((liftToAcris (p := p) f).map_add w₁ w₂)).trans
      (((Acris.frob (p := p)).map_add _ _).trans
        ((congrArg₂ (· + ·) hw₁ hw₂).trans
          (((liftToAcris (p := p) f).map_add _ _).symm.trans
            (congrArg (liftToAcris (p := p) f)
              ((TensorProduct.map (Acris.frob (p := p)).toLinearMap phiM).map_add w₁ w₂).symm))))

set_option maxHeartbeats 400000 in
/-- **Integral Saturation from an `A_cris`-Linear Comparison Isomorphism**:
if `lift.toAcrisTensor` extends to an `A_cris`-linear isomorphism
`eA : A_cris ⊗ M ≃ₗ[A_cris] A_cris ⊗ L^∨` (inducing `eComp : B_cris ⊗ M ≃ₗ[B_cris] B_cris ⊗ L^∨`),
then for every `f ∈ T_cris^*(M, A_cris)`, every coordinate lies in `A_cris^{φ = 1} = ℤ_[p]`
(by `Acris.exists_algebraMap_eq_of_frob_eq`), so `compToBcrisLattice b eComp f ∈ 1 ⊗ L`. -/
theorem AcrisIntegralLift.compToBcrisLattice_mem_one_tmul_of_acrisEquiv
    {L : Type*} [AddCommGroup L] [Module ℤ_[p] L]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℤ_[p] L)
    {ρ : Representation ℤ_[p] Γ L}
    {M : @Submodule ℤ_[p] (Dcris (p := p) (dualRep ρ)) _ _ (Dcris.moduleCoeff (p := p) (dualRep ρ))}
    {hM : IsStronglyDivisible (p := p) (dualRep ρ) M}
    (lift : AcrisIntegralLift (p := p) ρ hM)
    (eA : (Acris (p := p) ⊗[ℤ_[p]] (hM.toFLModule).Carrier) ≃ₗ[Acris (p := p)]
      (Acris (p := p) ⊗[ℤ_[p]] Module.Dual ℤ_[p] L))
    (heA : ∀ m : M, eA ((1 : Acris (p := p)) ⊗ₜ[ℤ_[p]] m) = lift.toAcrisTensor m)
    (eComp : (Bcris (p := p) ⊗[ℤ_[p]] (hM.toFLModule).Carrier) ≃ₗ[Bcris (p := p)]
      (Bcris (p := p) ⊗[ℤ_[p]] Module.Dual ℤ_[p] L))
    (heComp : ∀ m : M,
      eComp ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] m) =
        TensorProduct.map
          (IsScalarTower.toAlgHom ℤ_[p] (Acris (p := p)) (Bcris (p := p))).toLinearMap
          LinearMap.id (lift.toAcrisTensor m))
    (f : TcrisHom hM.toFLModule ((AcrisPeriodTarget (p := p)).compGroupHom (toGp (Γ := Γ)))) :
    ∃ ℓ : L, hM.compToBcrisLattice b eComp f = (1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] ℓ := by
  let phiM : (hM.toFLModule).Carrier →ₗ[ℤ_[p]] (hM.toFLModule).Carrier :=
    { toFun := fun m => (hM.toFLModule).divFrob 0 ⟨m, hM.fil_zero m.1 m.2⟩
      map_add' := fun m₁ m₂ => (hM.toFLModule).divFrob 0 |>.map_add ⟨m₁, hM.fil_zero m₁.1 m₁.2⟩
        ⟨m₂, hM.fil_zero m₂.1 m₂.2⟩
      map_smul' := fun c m => (hM.toFLModule).divFrob 0 |>.map_smul c ⟨m, hM.fil_zero m.1 m.2⟩ }
  let frobAM : (Acris (p := p) ⊗[ℤ_[p]] (hM.toFLModule).Carrier) →ₗ[ℤ_[p]]
      (Acris (p := p) ⊗[ℤ_[p]] (hM.toFLModule).Carrier) :=
    TensorProduct.map (Acris.frob (p := p)).toLinearMap phiM
  have heA_frob : ∀ z : Acris (p := p) ⊗[ℤ_[p]] (hM.toFLModule).Carrier,
      eA (frobAM z) = frobTensorAcris (p := p) (eA z) := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul a m =>
      have ham : a ⊗ₜ[ℤ_[p]] m = a • ((1 : Acris (p := p)) ⊗ₜ[ℤ_[p]] m) := by
        rw [smul_tmul', smul_eq_mul, mul_one]
      have hfm : frobAM (a ⊗ₜ[ℤ_[p]] m) =
          (Acris.frob (p := p) a) • ((1 : Acris (p := p)) ⊗ₜ[ℤ_[p]] phiM m) := by
        simp [frobAM, smul_tmul']
      rw [hfm, map_smul, ham, map_smul]
      have hf_smul : ∀ (c : Acris (p := p)) (w : Acris (p := p) ⊗[ℤ_[p]] Module.Dual ℤ_[p] L),
          frobTensorAcris (p := p) (c • w) = (Acris.frob (p := p) c) • frobTensorAcris (p := p) w := by
        intro c w
        induction w using TensorProduct.inductionOn with
        | tmul d ψ =>
          simp only [frobTensorAcris, smul_tmul', TensorProduct.map_tmul, AlgHom.toLinearMap_apply,
            LinearMap.id_coe, id_eq, smul_eq_mul, map_mul]
        | add w₁ w₂ hw₁ hw₂ => simp only [smul_add, map_add, hw₁, hw₂]
      rw [hf_smul, heA (phiM m), heA m]
      congr 1
      have hfc : frobTensorAcris (p := p) (lift.toAcrisTensor m) =
          lift.toAcrisTensor (phiM m) := by
        have h1 := lift.frob_compat 0 ⟨m, hM.fil_zero m.1 m.2⟩
        simp only [pow_zero, one_smul] at h1
        exact h1
      exact hfc.symm
    | add z₁ z₂ hz₁ hz₂ => simp only [map_add, hz₁, hz₂]
  -- `liftToAcris f : Acris ⊗ M →ₗ[Acris] Acris`.
  let liftA := liftToAcris (p := p) f
  -- Base-change map `A_cris ⊗ M → B_cris ⊗ M` agrees with `eA` and `eComp`.
  let toBM : (Acris (p := p) ⊗[ℤ_[p]] (hM.toFLModule).Carrier) →ₗ[ℤ_[p]]
      (Bcris (p := p) ⊗[ℤ_[p]] (hM.toFLModule).Carrier) :=
    TensorProduct.map (IsScalarTower.toAlgHom ℤ_[p] (Acris (p := p)) (Bcris (p := p))).toLinearMap LinearMap.id
  let toBL : (Acris (p := p) ⊗[ℤ_[p]] Module.Dual ℤ_[p] L) →ₗ[ℤ_[p]]
      (Bcris (p := p) ⊗[ℤ_[p]] Module.Dual ℤ_[p] L) :=
    TensorProduct.map (IsScalarTower.toAlgHom ℤ_[p] (Acris (p := p)) (Bcris (p := p))).toLinearMap LinearMap.id
  have hcomm_e : ∀ z : Acris (p := p) ⊗[ℤ_[p]] (hM.toFLModule).Carrier,
      eComp (toBM z) = toBL (eA z) := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul a m =>
      have ham : a ⊗ₜ[ℤ_[p]] m = a • ((1 : Acris (p := p)) ⊗ₜ[ℤ_[p]] m) := by
        rw [smul_tmul', smul_eq_mul, mul_one]
      have hbm : toBM (a ⊗ₜ[ℤ_[p]] m) =
          (algebraMap (Acris (p := p)) (Bcris (p := p)) a) • ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] m) := by
        change (algebraMap (Acris (p := p)) (Bcris (p := p)) a) ⊗ₜ[ℤ_[p]] m =
          (algebraMap (Acris (p := p)) (Bcris (p := p)) a) • ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] m)
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hbm, map_smul, ham, map_smul, heComp m, heA m]
      exact (toBcrisTensor_smul (p := p) a (lift.toAcrisTensor m)).symm
    | add z₁ z₂ hz₁ hz₂ =>
      exact (congrArg eComp (toBM.map_add z₁ z₂)).trans
        ((eComp.map_add _ _).trans
          ((congrArg₂ (· + ·) hz₁ hz₂).trans
            ((toBL.map_add _ _).symm.trans (congrArg toBL (eA.map_add z₁ z₂).symm))))
  have hcoord : ∀ φ : Module.Dual ℤ_[p] L,
      ∃ c : ℤ_[p], hM.compToBcrisDual eComp f φ = algebraMap ℤ_[p] (Bcris (p := p)) c := by
    intro φ
    let zA := eA.symm ((1 : Acris (p := p)) ⊗ₜ[ℤ_[p]] φ)
    have hzA_fixed : frobAM zA = zA := by
      apply eA.injective
      rw [heA_frob, LinearEquiv.apply_symm_apply]
      simp [frobTensorAcris]
    have ha_fixed : Acris.frob (liftA zA) = liftA zA :=
      (acris_frob_liftToAcris hM f phiM (fun _ => rfl) zA).trans (congrArg liftA hzA_fixed)
    obtain ⟨c, hc⟩ := Acris.exists_algebraMap_eq_of_frob_eq (liftA zA) ha_fixed
    refine ⟨c, ?_⟩
    have hsymm_eq : eComp.symm ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] φ) = toBM zA := by
      apply eComp.injective
      rw [LinearEquiv.apply_symm_apply, hcomm_e, LinearEquiv.apply_symm_apply]
      simp [toBL]
    rw [IsScalarTower.algebraMap_apply ℤ_[p] (Acris (p := p)) (Bcris (p := p)), hc]
    exact compToBcrisDual_eq_algebraMap_liftToAcris hM eComp f φ zA hsymm_eq
  choose c hc using fun i : ι => hcoord (b.dualBasis i)
  refine ⟨∑ i : ι, c i • b i, ?_⟩
  change ∑ i : ι, (hM.compToBcrisDual eComp f (b.dualBasis i)) ⊗ₜ[ℤ_[p]] b i =
    (1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] (∑ i : ι, c i • b i)
  rw [tmul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hc i, TensorProduct.tmul_smul, ← algebraMap_smul (Bcris (p := p)), smul_tmul', smul_eq_mul,
    mul_one]

/-- **Integral Bijectivity from an `A_cris`-Linear Comparison Isomorphism**:
combining injectivity (`compToBcrisLattice_injective`) and integral
saturation (`compToBcrisLattice_mem_one_tmul_of_acrisEquiv`), `lift.evalL` is
bijective; neither saturation nor injectivity is assumed. -/
theorem AcrisIntegralLift.evalL_bijective_of_acrisEquiv
    {L : Type*} [AddCommGroup L] [Module ℤ_[p] L]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℤ_[p] L)
    {ρ : Representation ℤ_[p] Γ L}
    {M : @Submodule ℤ_[p] (Dcris (p := p) (dualRep ρ)) _ _ (Dcris.moduleCoeff (p := p) (dualRep ρ))}
    {hM : IsStronglyDivisible (p := p) (dualRep ρ) M}
    (lift : AcrisIntegralLift (p := p) ρ hM)
    (eA : (Acris (p := p) ⊗[ℤ_[p]] (hM.toFLModule).Carrier) ≃ₗ[Acris (p := p)]
      (Acris (p := p) ⊗[ℤ_[p]] Module.Dual ℤ_[p] L))
    (heA : ∀ m : M, eA ((1 : Acris (p := p)) ⊗ₜ[ℤ_[p]] m) = lift.toAcrisTensor m)
    (eComp : (Bcris (p := p) ⊗[ℤ_[p]] (hM.toFLModule).Carrier) ≃ₗ[Bcris (p := p)]
      (Bcris (p := p) ⊗[ℤ_[p]] Module.Dual ℤ_[p] L))
    (heComp : ∀ m : M,
      eComp ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] m) =
        TensorProduct.map
          (IsScalarTower.toAlgHom ℤ_[p] (Acris (p := p)) (Bcris (p := p))).toLinearMap
          LinearMap.id (lift.toAcrisTensor m)) :
    Function.Bijective lift.evalL :=
  (lift.evalL_bijective_iff_range_compToBcrisLattice b eComp heComp
    (hM.compToBcrisLattice_injective b eComp)).mpr
    (lift.compToBcrisLattice_mem_one_tmul_of_acrisEquiv b eA heA eComp heComp)

end BcrisFrobAndSaturation

/-! ============================================================================================
## Section 2: Lattice Comparability in `V`, `D_cris` Functoriality for Full Sublattices,
   and Strong Divisibility of Pulled-Back Lattices `M(L)`
============================================================================================ -/

section LatticeComparability

variable {p : ℕ} [hp : ThePrime p]

/-- **Lattice Comparability Lemma**:
given two full `ℤ_[p]`-lattices `L₀, L ⊂ V` in a `ℚ_[p]`-vector space `V` (each finitely generated
over `ℤ_[p]` and spanning `V` over `ℚ_[p]`, i.e., every `v : V` is sent into the lattice by some
power of `p`), there exist `a, b : ℕ` such that
`p^a • L₀ ≤ L ≤ p^{-b} • L₀`. -/
theorem exists_pow_p_le_lattice_le
    {V : Type*} [AddCommGroup V] [Module ℚ_[p] V] [Module ℤ_[p] V] [IsScalarTower ℤ_[p] ℚ_[p] V]
    (L₀ L : Submodule ℤ_[p] V)
    (hfg₀ : L₀.FG) (hfg : L.FG)
    (hspan₀ : ∀ v : V, ∃ k : ℕ, ((p : ℚ_[p]) ^ k) • v ∈ L₀)
    (hspan : ∀ v : V, ∃ k : ℕ, ((p : ℚ_[p]) ^ k) • v ∈ L) :
    ∃ a b : ℕ,
      (∀ x ∈ L₀, ((p : ℚ_[p]) ^ a) • x ∈ L) ∧
      (∀ x ∈ L, ((p : ℚ_[p]) ^ b) • x ∈ L₀) := by
  have hone : ∀ (A B : Submodule ℤ_[p] V), A.FG → (∀ v : V, ∃ k : ℕ, ((p : ℚ_[p]) ^ k) • v ∈ B) →
      ∃ k : ℕ, ∀ x ∈ A, ((p : ℚ_[p]) ^ k) • x ∈ B := by
    intro A B hfgA hspanB
    rcases hfgA with ⟨S, hS⟩
    choose f hf using fun s : S => hspanB s.1
    let k : ℕ := Finset.univ.sup f
    refine ⟨k, fun x hx => ?_⟩
    rw [← hS] at hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · intro s hs
      have hle : f ⟨s, hs⟩ ≤ k := Finset.le_sup (f := f) (Finset.mem_univ (⟨s, hs⟩ : S))
      have hsplit : ((p : ℚ_[p]) ^ k) • s =
          ((p : ℤ_[p]) ^ (k - f ⟨s, hs⟩)) • (((p : ℚ_[p]) ^ f ⟨s, hs⟩) • s) := by
        rw [← algebraMap_smul ℚ_[p] ((p : ℤ_[p]) ^ (k - f ⟨s, hs⟩)), smul_smul, map_pow,
          map_natCast, ← pow_add, Nat.sub_add_cancel hle]
      rw [hsplit]
      exact Submodule.smul_mem B _ (hf ⟨s, hs⟩)
    · rw [smul_zero]; exact Submodule.zero_mem B
    · intro x y _ _ ihx ihy
      rw [smul_add]; exact Submodule.add_mem B ihx ihy
    · intro c x _ ihx
      rw [smul_comm]; exact Submodule.smul_mem B c ihx
  obtain ⟨a, ha⟩ := hone L₀ L hfg₀ hspan
  obtain ⟨b, hb⟩ := hone L L₀ hfg hspan₀
  exact ⟨a, b, ha, hb⟩

/-- **Rescaled Lattice Inclusion `p^n • L₀' ≤ L ≤ L₀'`**:
setting `L₀' = p^{-b} • L₀` and `n = a + b`, any two full lattices `L₀, L ⊂ V` satisfy
`p^n • L₀' ≤ L ≤ L₀'`. -/
theorem exists_rescaled_lattice_sandwich
    {V : Type*} [AddCommGroup V] [Module ℚ_[p] V] [Module ℤ_[p] V] [IsScalarTower ℤ_[p] ℚ_[p] V]
    (L₀ L : Submodule ℤ_[p] V)
    (hfg₀ : L₀.FG) (hfg : L.FG)
    (hspan₀ : ∀ v : V, ∃ k : ℕ, ((p : ℚ_[p]) ^ k) • v ∈ L₀)
    (hspan : ∀ v : V, ∃ k : ℕ, ((p : ℚ_[p]) ^ k) • v ∈ L) :
    ∃ (b n : ℕ),
      let L₀' : Submodule ℤ_[p] V :=
        L₀.map (LinearMap.lsmul ℚ_[p] V (((p : ℚ_[p]) ^ b)⁻¹) |>.restrictScalars ℤ_[p])
      Ideal.span {(p : ℤ_[p]) ^ n} • L₀' ≤ L ∧ L ≤ L₀' := by
  obtain ⟨a, b, ha, hb⟩ := exists_pow_p_le_lattice_le (p := p) L₀ L hfg₀ hfg hspan₀ hspan
  refine ⟨b, a + b, ?_, ?_⟩
  · rw [Submodule.smul_le]
    intro r hr y hy
    rcases Ideal.mem_span_singleton.mp hr with ⟨c, rfl⟩
    rcases hy with ⟨x, hx, rfl⟩
    change ((p : ℤ_[p]) ^ (a + b) * c) • ((((p : ℚ_[p]) ^ b)⁻¹) • x) ∈ L
    have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
    have hrewrite : ((p : ℤ_[p]) ^ (a + b) * c) • ((((p : ℚ_[p]) ^ b)⁻¹) • x) =
        c • (((p : ℚ_[p]) ^ a) • x) := by
      rw [mul_comm, mul_smul, ← algebraMap_smul ℚ_[p] ((p : ℤ_[p]) ^ (a + b)), smul_smul,
        map_pow, map_natCast, pow_add, mul_assoc, mul_inv_cancel₀ (pow_ne_zero b hp0), mul_one]
    rw [hrewrite]
    exact Submodule.smul_mem L c (ha x hx)
  · intro x hx
    refine ⟨((p : ℚ_[p]) ^ b) • x, hb x hx, ?_⟩
    have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
    change (((p : ℚ_[p]) ^ b)⁻¹) • (((p : ℚ_[p]) ^ b) • x) = x
    rw [smul_smul, inv_mul_cancel₀ (pow_ne_zero b hp0), one_smul]

end LatticeComparability

section PulledBackStronglyDivisible

variable {p : ℕ} [hp : ThePrime p] {Γ : Type*} [Group Γ] [OverGp Γ p]

/-- Functorial map on `D_cris` induced by a `Γ`-equivariant `ℤ_[p]`-linear map `f : T₁ →ₗ[ℤ_[p]] T₂`. -/
def Dcris.map {T₁ T₂ : Type*} [AddCommGroup T₁] [Module ℤ_[p] T₁]
    [AddCommGroup T₂] [Module ℤ_[p] T₂]
    {ρ₁ : Representation ℤ_[p] Γ T₁} {ρ₂ : Representation ℤ_[p] Γ T₂}
    (f : T₁ →ₗ[ℤ_[p]] T₂)
    (hf : ∀ (g : Γ) (t : T₁), f (ρ₁ g t) = ρ₂ g (f t)) :
    Dcris (p := p) ρ₁ →ₗ[ℚ_[p]] Dcris (p := p) ρ₂ where
  toFun d :=
    ⟨TensorProduct.map (LinearMap.id : Bmax (p := p) →ₗ[ℤ_[p]] Bmax (p := p)) f d.1, by
      rw [Dcris.mem_iff]
      intro g
      have hcomm : ∀ z : Bmax (p := p) ⊗[ℤ_[p]] T₁,
          TensorProduct.map (LinearMap.id : Bmax (p := p) →ₗ[ℤ_[p]] Bmax (p := p)) f
              (tensorAction (Bmax (p := p)) (toGp g) (ρ₁ g) z) =
            tensorAction (Bmax (p := p)) (toGp g) (ρ₂ g)
              (TensorProduct.map (LinearMap.id : Bmax (p := p) →ₗ[ℤ_[p]] Bmax (p := p)) f z) := by
        intro z
        induction z using TensorProduct.inductionOn with
        | tmul b t =>
          simp only [tensorAction, TensorProduct.map_tmul, LinearMap.id_coe, id_eq,
            DistribSMul.toLinearMap_apply, LinearMap.restrictScalars_apply, hf g t]
        | add x y hx hy => simp only [map_add, hx, hy]
      rw [← hcomm d.1, (Dcris.mem_iff ρ₁).mp d.2 g]⟩
  map_add' d₁ d₂ := Subtype.ext (map_add _ d₁.1 d₂.1)
  map_smul' q d := Subtype.ext (by
    change TensorProduct.map (LinearMap.id : Bmax (p := p) →ₗ[ℤ_[p]] Bmax (p := p)) f (q • d.1) =
      q • TensorProduct.map (LinearMap.id : Bmax (p := p) →ₗ[ℤ_[p]] Bmax (p := p)) f d.1
    induction d.1 using TensorProduct.inductionOn with
    | tmul b t => simp [smul_tmul']
    | add x y hx hy => simp only [smul_add, map_add, hx, hy])

lemma Dcris.map_comm_frobQp {T₁ T₂ : Type*} [AddCommGroup T₁] [Module ℤ_[p] T₁]
    [AddCommGroup T₂] [Module ℤ_[p] T₂]
    {ρ₁ : Representation ℤ_[p] Γ T₁} {ρ₂ : Representation ℤ_[p] Γ T₂}
    (f : T₁ →ₗ[ℤ_[p]] T₂)
    (hf : ∀ (g : Γ) (t : T₁), f (ρ₁ g t) = ρ₂ g (f t))
    (d : Dcris (p := p) ρ₁) :
    Dcris.map (p := p) f hf (Dcris.frobQp (p := p) ρ₁ d) =
      Dcris.frobQp (p := p) ρ₂ (Dcris.map (p := p) f hf d) := by
  apply Subtype.ext
  change TensorProduct.map (LinearMap.id : Bmax (p := p) →ₗ[ℤ_[p]] Bmax (p := p)) f
      (tensorAction (Bmax (p := p)) ((Multiplicative.ofAdd 1, 1) : FrobGal (p := p)) 1 d.1) =
    tensorAction (Bmax (p := p)) ((Multiplicative.ofAdd 1, 1) : FrobGal (p := p)) 1
      (TensorProduct.map (LinearMap.id : Bmax (p := p) →ₗ[ℤ_[p]] Bmax (p := p)) f d.1)
  induction d.1 using TensorProduct.inductionOn with
  | tmul b t => simp [tensorAction]
  | add x y hx hy => simp only [map_add, hx, hy]

lemma Dcris.map_mem_hodgeFil {T₁ T₂ : Type*} [AddCommGroup T₁] [Module ℤ_[p] T₁]
    [AddCommGroup T₂] [Module ℤ_[p] T₂]
    {ρ₁ : Representation ℤ_[p] Γ T₁} {ρ₂ : Representation ℤ_[p] Γ T₂}
    (f : T₁ →ₗ[ℤ_[p]] T₂)
    (hf : ∀ (g : Γ) (t : T₁), f (ρ₁ g t) = ρ₂ g (f t))
    (r : ℤ) {d : Dcris (p := p) ρ₁} (hd : d ∈ Dcris.hodgeFil (p := p) ρ₁ r) :
    Dcris.map (p := p) f hf d ∈ Dcris.hodgeFil (p := p) ρ₂ r := by
  rcases hd with ⟨y, -, hy⟩
  refine ⟨TensorProduct.map (LinearMap.id : BdRPlus (p := p) →ₗ[ℤ_[p]] BdRPlus (p := p)) f y, trivial, ?_⟩
  change (((tUnit (p := p) ^ r : (BdR (p := p))ˣ) : BdR (p := p)) •
      periodTensorMap (BdRPlus (p := p)) (BdR (p := p)) LinearMap.id)
      (TensorProduct.map LinearMap.id f y) =
    periodTensorMap (Bmax (p := p)) (BdR (p := p)) LinearMap.id
      (TensorProduct.map LinearMap.id f d.1)
  have h1 : ∀ y' : BdRPlus (p := p) ⊗[ℤ_[p]] T₁,
      periodTensorMap (BdRPlus (p := p)) (BdR (p := p)) LinearMap.id
        (TensorProduct.map (LinearMap.id : BdRPlus (p := p) →ₗ[ℤ_[p]] BdRPlus (p := p)) f y') =
      TensorProduct.map (LinearMap.id : BdR (p := p) →ₗ[ℤ_[p]] BdR (p := p)) f
        (periodTensorMap (BdRPlus (p := p)) (BdR (p := p)) LinearMap.id y') := by
    intro y'
    induction y' using TensorProduct.inductionOn with
    | tmul b t => simp [periodTensorMap]
    | add y₁ y₂ hy₁ hy₂ => simp only [map_add, hy₁, hy₂]
  have h2 : ∀ z' : Bmax (p := p) ⊗[ℤ_[p]] T₁,
      periodTensorMap (Bmax (p := p)) (BdR (p := p)) LinearMap.id
        (TensorProduct.map (LinearMap.id : Bmax (p := p) →ₗ[ℤ_[p]] Bmax (p := p)) f z') =
      TensorProduct.map (LinearMap.id : BdR (p := p) →ₗ[ℤ_[p]] BdR (p := p)) f
        (periodTensorMap (Bmax (p := p)) (BdR (p := p)) LinearMap.id z') := by
    intro z'
    induction z' using TensorProduct.inductionOn with
    | tmul b t => simp [periodTensorMap]
    | add z₁ z₂ hz₁ hz₂ => simp only [map_add, hz₁, hz₂]
  have hsm : ∀ (c : BdR (p := p)) (w : BdR (p := p) ⊗[ℤ_[p]] T₁),
      c • TensorProduct.map (LinearMap.id : BdR (p := p) →ₗ[ℤ_[p]] BdR (p := p)) f w =
        TensorProduct.map (LinearMap.id : BdR (p := p) →ₗ[ℤ_[p]] BdR (p := p)) f (c • w) := by
    intro c w
    induction w using TensorProduct.inductionOn with
    | tmul b t => simp [smul_tmul']
    | add w₁ w₂ hw₁ hw₂ => simp only [smul_add, map_add, hw₁, hw₂]
  rw [LinearMap.smul_apply, h1 y, h2 d.1, hsm]
  exact congrArg (TensorProduct.map (LinearMap.id : BdR (p := p) →ₗ[ℤ_[p]] BdR (p := p)) f) hy

/-- Functoriality of `Dcris.map` on composition. -/
lemma Dcris.map_comp {T₁ T₂ T₃ : Type*} [AddCommGroup T₁] [Module ℤ_[p] T₁]
    [AddCommGroup T₂] [Module ℤ_[p] T₂] [AddCommGroup T₃] [Module ℤ_[p] T₃]
    {ρ₁ : Representation ℤ_[p] Γ T₁} {ρ₂ : Representation ℤ_[p] Γ T₂}
    {ρ₃ : Representation ℤ_[p] Γ T₃}
    (f : T₁ →ₗ[ℤ_[p]] T₂) (hf : ∀ g t, f (ρ₁ g t) = ρ₂ g (f t))
    (h : T₂ →ₗ[ℤ_[p]] T₃) (hh : ∀ g t, h (ρ₂ g t) = ρ₃ g (h t))
    (d : Dcris (p := p) ρ₁) :
    Dcris.map (p := p) h hh (Dcris.map (p := p) f hf d) =
      Dcris.map (p := p) (h.comp f) (fun g t => by rw [LinearMap.comp_apply, hf, hh]; rfl) d := by
  apply Subtype.ext
  change TensorProduct.map LinearMap.id h (TensorProduct.map LinearMap.id f d.1) =
    TensorProduct.map LinearMap.id (h.comp f) d.1
  induction d.1 using TensorProduct.inductionOn with
  | tmul b t => simp
  | add x y hx hy => simp only [map_add, hx, hy]

/-- `Dcris.map` of scalar multiplication by `c : ℤ_[p]` is `(algebraMap ℤ_[p] ℚ_[p] c) • id`. -/
lemma Dcris.map_smul_id {T : Type*} [AddCommGroup T] [Module ℤ_[p] T]
    {ρ : Representation ℤ_[p] Γ T} (c : ℤ_[p])
    (hsm : ∀ (g : Γ) (t : T), (c • LinearMap.id) (ρ g t) = ρ g ((c • LinearMap.id) t))
    (d : Dcris (p := p) ρ) :
    Dcris.map (p := p) (c • LinearMap.id) hsm d = (algebraMap ℤ_[p] ℚ_[p] c) • d := by
  rw [← Dcris.coeffAction_algebraMap_zp (R := ℤ_[p])]
  apply Subtype.ext
  change TensorProduct.map LinearMap.id (c • LinearMap.id) d.1 =
    TensorProduct.map LinearMap.id (Algebra.lsmul ℤ_[p] ℤ_[p] T c) d.1
  rfl

/-- Restricted `Γ`-representation on a `Γ`-stable submodule `L ≤ L₀`. -/
def sublatticeRep {L₀ : Type*} [AddCommGroup L₀] [Module ℤ_[p] L₀]
    (ρ₀ : Representation ℤ_[p] Γ L₀) (L : Submodule ℤ_[p] L₀)
    (hL_gal : ∀ (g : Γ) (x : L₀), x ∈ L → ρ₀ g x ∈ L) :
    Representation ℤ_[p] Γ L where
  toFun g :=
    { toFun := fun x => ⟨ρ₀ g x.1, hL_gal g x.1 x.2⟩
      map_add' := fun x y => Subtype.ext (map_add (ρ₀ g) x.1 y.1)
      map_smul' := fun c x => Subtype.ext (map_smul (ρ₀ g) c x.1) }
  map_one' := LinearMap.ext fun x => Subtype.ext (by
    change ρ₀ 1 x.1 = x.1; simp)
  map_mul' g₁ g₂ := LinearMap.ext fun x => Subtype.ext (by
    change ρ₀ (g₁ * g₂) x.1 = ρ₀ g₁ (ρ₀ g₂ x.1); rw [map_mul]; rfl)

/-- Helper map `ψ : L^∨ →ₗ[ℤ_[p]] L₀^∨` sending `η ↦ (x ↦ η ⟨p^n • x, hpn x⟩)`. -/
private def sublatticeDualInvMap {L₀ : Type*} [AddCommGroup L₀] [Module ℤ_[p] L₀]
    (L : Submodule ℤ_[p] L₀) (n : ℕ) (hpn : ∀ x : L₀, ((p : ℤ_[p]) ^ n) • x ∈ L) :
    Module.Dual ℤ_[p] L →ₗ[ℤ_[p]] Module.Dual ℤ_[p] L₀ where
  toFun η :=
    { toFun := fun x => η ⟨((p : ℤ_[p]) ^ n) • x, hpn x⟩
      map_add' := fun x y => by
        have h : (⟨((p : ℤ_[p]) ^ n) • (x + y), hpn (x + y)⟩ : L) =
            ⟨((p : ℤ_[p]) ^ n) • x, hpn x⟩ + ⟨((p : ℤ_[p]) ^ n) • y, hpn y⟩ :=
          Subtype.ext (smul_add _ x y)
        rw [h, map_add]
      map_smul' := fun c x => by
        have h : (⟨((p : ℤ_[p]) ^ n) • (c • x), hpn (c • x)⟩ : L) =
            c • ⟨((p : ℤ_[p]) ^ n) • x, hpn x⟩ :=
          Subtype.ext (smul_comm _ c x)
        rw [h, map_smul]; rfl }
  map_add' _ _ := LinearMap.ext fun _ => rfl
  map_smul' _ _ := LinearMap.ext fun _ => rfl

omit [OverGp Γ p] in
private lemma sublatticeDualInvMap_gal {L₀ : Type*} [AddCommGroup L₀] [Module ℤ_[p] L₀]
    (ρ₀ : Representation ℤ_[p] Γ L₀) (L : Submodule ℤ_[p] L₀)
    (hL_gal : ∀ (g : Γ) (x : L₀), x ∈ L → ρ₀ g x ∈ L)
    (n : ℕ) (hpn : ∀ x : L₀, ((p : ℤ_[p]) ^ n) • x ∈ L)
    (g : Γ) (η : Module.Dual ℤ_[p] L) :
    sublatticeDualInvMap (p := p) L n hpn (dualRep (sublatticeRep ρ₀ L hL_gal) g η) =
      dualRep ρ₀ g (sublatticeDualInvMap (p := p) L n hpn η) := by
  apply LinearMap.ext; intro x
  change η ⟨ρ₀ g⁻¹ (((p : ℤ_[p]) ^ n) • x), _⟩ = η ⟨((p : ℤ_[p]) ^ n) • (ρ₀ g⁻¹ x), _⟩
  congr 1; exact Subtype.ext (map_smul (ρ₀ g⁻¹) ((p : ℤ_[p]) ^ n) x)

private lemma sublatticeDualEquiv_left_inv {L₀ : Type*} [AddCommGroup L₀] [Module ℤ_[p] L₀]
    (ρ₀ : Representation ℤ_[p] Γ L₀) (L : Submodule ℤ_[p] L₀)
    (hL_gal : ∀ (g : Γ) (x : L₀), x ∈ L → ρ₀ g x ∈ L)
    (n : ℕ) (hpn : ∀ x : L₀, ((p : ℤ_[p]) ^ n) • x ∈ L)
    (d : Dcris (p := p) (dualRep ρ₀)) :
    (((p : ℚ_[p]) ^ n)⁻¹) •
        Dcris.map (p := p) (sublatticeDualInvMap (p := p) L n hpn)
          (sublatticeDualInvMap_gal (p := p) ρ₀ L hL_gal n hpn)
          (Dcris.map (p := p) L.subtype.dualMap
            (dualRep_dualMap_equivariant (ρ₁ := sublatticeRep ρ₀ L hL_gal) (ρ₂ := ρ₀)
              L.subtype (fun _ _ => rfl)) d) = d := by
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hι_dual_gal :=
    dualRep_dualMap_equivariant (ρ₁ := sublatticeRep ρ₀ L hL_gal) (ρ₂ := ρ₀) L.subtype (fun _ _ => rfl)
  have hψ_gal := sublatticeDualInvMap_gal (p := p) ρ₀ L hL_gal n hpn
  have hcomp₁ : (sublatticeDualInvMap (p := p) L n hpn).comp L.subtype.dualMap =
      ((p : ℤ_[p]) ^ n) • LinearMap.id := by
    apply LinearMap.ext; intro φ; apply LinearMap.ext; intro x
    change φ (((p : ℤ_[p]) ^ n) • x) = ((p : ℤ_[p]) ^ n) • φ x
    exact map_smul φ ((p : ℤ_[p]) ^ n) x
  rw [Dcris.map_comp]
  have heq : Dcris.map (p := p) ((sublatticeDualInvMap (p := p) L n hpn).comp L.subtype.dualMap)
      (fun g t => by rw [LinearMap.comp_apply, hι_dual_gal, hψ_gal]; rfl) d =
      (algebraMap ℤ_[p] ℚ_[p] ((p : ℤ_[p]) ^ n)) • d := by
    have h1 : Dcris.map (p := p) ((sublatticeDualInvMap (p := p) L n hpn).comp L.subtype.dualMap)
        (fun g t => by rw [LinearMap.comp_apply, hι_dual_gal, hψ_gal]; rfl) d =
      Dcris.map (p := p) (ρ₁ := dualRep ρ₀) (ρ₂ := dualRep ρ₀) (((p : ℤ_[p]) ^ n) • LinearMap.id)
        (fun g t => by simp [map_smul]) d := by
      apply Subtype.ext
      change TensorProduct.map LinearMap.id ((sublatticeDualInvMap (p := p) L n hpn).comp L.subtype.dualMap) d.1 =
        TensorProduct.map LinearMap.id (((p : ℤ_[p]) ^ n) • LinearMap.id) d.1
      rw [hcomp₁]
    rw [h1, Dcris.map_smul_id]
  have hstep := congrArg ((((p : ℚ_[p]) ^ n)⁻¹) • ·) heq
  rw [hstep, smul_smul, map_pow, map_natCast, inv_mul_cancel₀ (pow_ne_zero n hp0), one_smul]

private lemma sublatticeDualEquiv_right_inv {L₀ : Type*} [AddCommGroup L₀] [Module ℤ_[p] L₀]
    (ρ₀ : Representation ℤ_[p] Γ L₀) (L : Submodule ℤ_[p] L₀)
    (hL_gal : ∀ (g : Γ) (x : L₀), x ∈ L → ρ₀ g x ∈ L)
    (n : ℕ) (hpn : ∀ x : L₀, ((p : ℤ_[p]) ^ n) • x ∈ L)
    (d : Dcris (p := p) (dualRep (sublatticeRep ρ₀ L hL_gal))) :
    Dcris.map (p := p) L.subtype.dualMap
        (dualRep_dualMap_equivariant (ρ₁ := sublatticeRep ρ₀ L hL_gal) (ρ₂ := ρ₀)
          L.subtype (fun _ _ => rfl))
        ((((p : ℚ_[p]) ^ n)⁻¹) •
          Dcris.map (p := p) (sublatticeDualInvMap (p := p) L n hpn)
            (sublatticeDualInvMap_gal (p := p) ρ₀ L hL_gal n hpn) d) = d := by
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hι_dual_gal :=
    dualRep_dualMap_equivariant (ρ₁ := sublatticeRep ρ₀ L hL_gal) (ρ₂ := ρ₀) L.subtype (fun _ _ => rfl)
  have hψ_gal := sublatticeDualInvMap_gal (p := p) ρ₀ L hL_gal n hpn
  have hcomp₂ : L.subtype.dualMap.comp (sublatticeDualInvMap (p := p) L n hpn) =
      ((p : ℤ_[p]) ^ n) • LinearMap.id := by
    apply LinearMap.ext; intro η; apply LinearMap.ext; intro x
    change η ⟨((p : ℤ_[p]) ^ n) • x.1, hpn x.1⟩ = ((p : ℤ_[p]) ^ n) • η x
    have h : (⟨((p : ℤ_[p]) ^ n) • x.1, hpn x.1⟩ : L) = ((p : ℤ_[p]) ^ n) • x := rfl
    rw [h, map_smul]
  rw [map_smul, Dcris.map_comp]
  have heq : Dcris.map (p := p) (L.subtype.dualMap.comp (sublatticeDualInvMap (p := p) L n hpn))
      (fun g t => by rw [LinearMap.comp_apply, hψ_gal, hι_dual_gal]; rfl) d =
      (algebraMap ℤ_[p] ℚ_[p] ((p : ℤ_[p]) ^ n)) • d := by
    have h1 : Dcris.map (p := p) (L.subtype.dualMap.comp (sublatticeDualInvMap (p := p) L n hpn))
        (fun g t => by rw [LinearMap.comp_apply, hψ_gal, hι_dual_gal]; rfl) d =
      Dcris.map (p := p) (ρ₁ := dualRep (sublatticeRep ρ₀ L hL_gal))
        (ρ₂ := dualRep (sublatticeRep ρ₀ L hL_gal)) (((p : ℤ_[p]) ^ n) • LinearMap.id)
        (fun g t => by simp [map_smul]) d := by
      apply Subtype.ext
      change TensorProduct.map LinearMap.id (L.subtype.dualMap.comp (sublatticeDualInvMap (p := p) L n hpn)) d.1 =
        TensorProduct.map LinearMap.id (((p : ℤ_[p]) ^ n) • LinearMap.id) d.1
      rw [hcomp₂]
    rw [h1, Dcris.map_smul_id]
  have hstep := congrArg ((((p : ℚ_[p]) ^ n)⁻¹) • ·) heq
  rw [hstep, smul_smul, map_pow, map_natCast, inv_mul_cancel₀ (pow_ne_zero n hp0), one_smul]

/-- **Canonical `D_cris` Isomorphism for a Full Sublattice `p^n • L₀ ≤ L ≤ L₀`**:
given a `Γ`-stable sublattice `L ≤ L₀` with `p^n • L₀ ≤ L`, the dual of the inclusion `ι : L ↪ L₀`
induces a filtered `φ`-module isomorphism `D_cris(L₀^∨) ≃ₗ[ℚ_[p]] D_cris(L^∨)`. -/
def Dcris.sublatticeDualEquiv {L₀ : Type*} [AddCommGroup L₀] [Module ℤ_[p] L₀]
    (ρ₀ : Representation ℤ_[p] Γ L₀) (L : Submodule ℤ_[p] L₀)
    (hL_gal : ∀ (g : Γ) (x : L₀), x ∈ L → ρ₀ g x ∈ L)
    (n : ℕ) (hpn : ∀ x : L₀, ((p : ℤ_[p]) ^ n) • x ∈ L) :
    Dcris (p := p) (dualRep ρ₀) ≃ₗ[ℚ_[p]]
      Dcris (p := p) (dualRep (sublatticeRep ρ₀ L hL_gal)) where
  toLinearMap := Dcris.map (p := p) L.subtype.dualMap
    (dualRep_dualMap_equivariant (ρ₁ := sublatticeRep ρ₀ L hL_gal) (ρ₂ := ρ₀)
      L.subtype (fun _ _ => rfl))
  invFun := (((p : ℚ_[p]) ^ n)⁻¹) • Dcris.map (p := p) (sublatticeDualInvMap (p := p) L n hpn)
    (sublatticeDualInvMap_gal (p := p) ρ₀ L hL_gal n hpn)
  left_inv := sublatticeDualEquiv_left_inv (p := p) ρ₀ L hL_gal n hpn
  right_inv := sublatticeDualEquiv_right_inv (p := p) ρ₀ L hL_gal n hpn

/-- `Dcris.hodgeFil` is closed under `ℚ_[p]`-scalar multiplication. -/
lemma Dcris.smul_Qp_mem_hodgeFil {T : Type*} [AddCommGroup T] [Module ℤ_[p] T]
    (ρ : Representation ℤ_[p] Γ T) (r : ℤ) (q : ℚ_[p]) {d : Dcris (p := p) ρ}
    (hd : d ∈ Dcris.hodgeFil (p := p) ρ r) :
    q • d ∈ Dcris.hodgeFil (p := p) ρ r := by
  rw [← algebraMap_smul (BmaxFixed (p := p) Γ) q]
  exact Submodule.smul_mem (Dcris.hodgeFil (p := p) ρ r) (algebraMap ℚ_[p] (BmaxFixed (p := p) Γ) q) hd

/-- `Dcris.sublatticeDualEquiv` preserves `Dcris.hodgeFil` in both directions. -/
lemma Dcris.sublatticeDualEquiv_mem_hodgeFil_iff
    {L₀ : Type*} [AddCommGroup L₀] [Module ℤ_[p] L₀]
    (ρ₀ : Representation ℤ_[p] Γ L₀) (L : Submodule ℤ_[p] L₀)
    (hL_gal : ∀ (g : Γ) (x : L₀), x ∈ L → ρ₀ g x ∈ L)
    (n : ℕ) (hpn : ∀ x : L₀, ((p : ℤ_[p]) ^ n) • x ∈ L)
    (r : ℤ) (d : Dcris (p := p) (dualRep ρ₀)) :
    Dcris.sublatticeDualEquiv (p := p) ρ₀ L hL_gal n hpn d ∈
        Dcris.hodgeFil (p := p) (dualRep (sublatticeRep ρ₀ L hL_gal)) r ↔
      d ∈ Dcris.hodgeFil (p := p) (dualRep ρ₀) r := by
  constructor
  · intro hd
    have hinv := sublatticeDualEquiv_left_inv (p := p) ρ₀ L hL_gal n hpn d
    rw [← hinv]
    exact Dcris.smul_Qp_mem_hodgeFil (dualRep ρ₀) r _ (Dcris.map_mem_hodgeFil _ _ r hd)
  · intro hd
    exact Dcris.map_mem_hodgeFil L.subtype.dualMap
      (dualRep_dualMap_equivariant (ρ₁ := sublatticeRep ρ₀ L hL_gal) (ρ₂ := ρ₀)
        L.subtype (fun _ _ => rfl)) r hd

/-- `Dcris.sublatticeDualEquiv` commutes with `Dcris.frobQp`. -/
lemma Dcris.sublatticeDualEquiv_comm_frobQp
    {L₀ : Type*} [AddCommGroup L₀] [Module ℤ_[p] L₀]
    (ρ₀ : Representation ℤ_[p] Γ L₀) (L : Submodule ℤ_[p] L₀)
    (hL_gal : ∀ (g : Γ) (x : L₀), x ∈ L → ρ₀ g x ∈ L)
    (n : ℕ) (hpn : ∀ x : L₀, ((p : ℤ_[p]) ^ n) • x ∈ L)
    (d : Dcris (p := p) (dualRep ρ₀)) :
    Dcris.sublatticeDualEquiv (p := p) ρ₀ L hL_gal n hpn (Dcris.frobQp (p := p) (dualRep ρ₀) d) =
      Dcris.frobQp (p := p) (dualRep (sublatticeRep ρ₀ L hL_gal))
        (Dcris.sublatticeDualEquiv (p := p) ρ₀ L hL_gal n hpn d) :=
  Dcris.map_comm_frobQp L.subtype.dualMap (dualRep_dualMap_equivariant L.subtype (fun _ _ => rfl)) d

/-- **Strict FL-Submodule of `M₀ / p^n M₀`**:
a submodule `K` of `(M₀ / p^n M₀).Carrier` closed under `Φ^i` on `K ∩ Fil^i(M₀ / p^n M₀)` and
generated by `⋃_{i < p - 1} Φ^i(K ∩ Fil^i(M₀ / p^n M₀))`. -/
structure StrictFLSubmodule (M : FLModule ℤ_[p] (RingHom.id ℤ_[p]) p)
    (hsat_p : ∀ (i : ℕ) (x : M.Carrier), (p : ℤ_[p]) • x ∈ M.fil i → x ∈ M.fil i)
    (n : ℕ) where
  carrier : Submodule (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ n}) (M.modPow hsat_p n).Carrier
  divFrob_mem : ∀ (i : ℕ) (x : (M.modPow hsat_p n).fil i),
    x.1 ∈ carrier → (M.modPow hsat_p n).divFrob i x ∈ carrier
  span_divFrob :
    Submodule.span (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ n})
      (⋃ i : Fin (p - 1),
        { y : (M.modPow hsat_p n).Carrier |
          ∃ x : (M.modPow hsat_p n).fil i.1, x.1 ∈ carrier ∧
            y = (M.modPow hsat_p n).divFrob i.1 x }) = carrier

/-- Canonical quotient map `M.Carrier →ₗ[ℤ_[p]] M.Carrier ⧸ (p^n)`. -/
def FLModule.modPowMkQ (M : FLModule ℤ_[p] (RingHom.id ℤ_[p]) p) (n : ℕ) :
    M.Carrier →ₗ[ℤ_[p]]
      (M.Carrier ⧸ (Ideal.span {(p : ℤ_[p]) ^ n} • (⊤ : Submodule ℤ_[p] M.Carrier))) :=
  Submodule.mkQ (Ideal.span {(p : ℤ_[p]) ^ n} • (⊤ : Submodule ℤ_[p] M.Carrier))

private lemma FLModule.modPowMkQ_eq_iff (M : FLModule ℤ_[p] (RingHom.id ℤ_[p]) p) (n : ℕ)
    (x y : M.Carrier) :
    M.modPowMkQ n x = M.modPowMkQ n y ↔ ∃ m : M.Carrier, ((p : ℤ_[p]) ^ n) • m = x - y := by
  change Submodule.Quotient.mk x = Submodule.Quotient.mk y ↔ _
  rw [Submodule.Quotient.eq]
  constructor
  · intro h
    refine Submodule.smul_induction_on h ?_ ?_
    · intro a ha m _
      rcases Ideal.mem_span_singleton.mp ha with ⟨c, rfl⟩
      exact ⟨c • m, by rw [mul_comm, mul_smul, smul_comm]⟩
    · rintro _ _ ⟨m₁, rfl⟩ ⟨m₂, rfl⟩
      exact ⟨m₁ + m₂, smul_add _ m₁ m₂⟩
  · rintro ⟨m, hm⟩
    rw [← hm]
    exact Submodule.smul_mem_smul (Ideal.subset_span rfl) trivial

/-- Surjectivity of `FLModule.modPowMkQ` into `(M.modPow hsat_p n).Carrier`. -/
private lemma FLModule.modPowMkQ_surjective (M : FLModule ℤ_[p] (RingHom.id ℤ_[p]) p)
    (hsat_p : ∀ (i : ℕ) (x : M.Carrier), (p : ℤ_[p]) • x ∈ M.fil i → x ∈ M.fil i)
    (n : ℕ) :
    Function.Surjective (fun m : M.Carrier => (M.modPowMkQ n m : (M.modPow hsat_p n).Carrier)) :=
  Submodule.Quotient.mk_surjective _

/-- Preimage `π_n⁻¹(K) ⊂ M₀ ⊂ D_cris(L₀^∨)` of a strict FL-submodule `K ⊆ M₀ / p^n M₀`. -/
def StrictFLSubmodule.preimage {L₀ : Type*} [AddCommGroup L₀] [Module ℤ_[p] L₀]
    {ρ₀ : Representation ℤ_[p] Γ L₀}
    {M₀ : @Submodule ℤ_[p] (Dcris (p := p) (dualRep ρ₀)) _ _ (Dcris.moduleCoeff (p := p) (dualRep ρ₀))}
    {hM₀ : IsStronglyDivisible (p := p) (dualRep ρ₀) M₀}
    {n : ℕ} (K : StrictFLSubmodule hM₀.toFLModule hM₀.sat_p_zp n) :
    @Submodule ℤ_[p] (Dcris (p := p) (dualRep ρ₀)) _ _ (Dcris.moduleCoeff (p := p) (dualRep ρ₀)) :=
  @Submodule.mk ℤ_[p] (Dcris (p := p) (dualRep ρ₀)) _ _ (Dcris.moduleCoeff (p := p) (dualRep ρ₀))
    (toAddSubmonoid :=
      { carrier := { d : Dcris (p := p) (dualRep ρ₀) |
          ∃ hd : d ∈ M₀,
            (hM₀.toFLModule.modPowMkQ n ⟨d, hd⟩ : (hM₀.toFLModule.modPow hM₀.sat_p_zp n).Carrier) ∈
              K.carrier }
        add_mem' := by
          rintro d₁ d₂ ⟨h₁, hk₁⟩ ⟨h₂, hk₂⟩
          refine ⟨Submodule.add_mem M₀ h₁ h₂, ?_⟩
          have hadd : (hM₀.toFLModule.modPowMkQ n ⟨d₁ + d₂, Submodule.add_mem M₀ h₁ h₂⟩ :
                (hM₀.toFLModule.modPow hM₀.sat_p_zp n).Carrier) =
              (hM₀.toFLModule.modPowMkQ n ⟨d₁, h₁⟩ : (hM₀.toFLModule.modPow hM₀.sat_p_zp n).Carrier) +
                (hM₀.toFLModule.modPowMkQ n ⟨d₂, h₂⟩ : (hM₀.toFLModule.modPow hM₀.sat_p_zp n).Carrier) :=
            (hM₀.toFLModule.modPowMkQ n).map_add ⟨d₁, h₁⟩ ⟨d₂, h₂⟩
          change (hM₀.toFLModule.modPowMkQ n ⟨d₁ + d₂, Submodule.add_mem M₀ h₁ h₂⟩ :
              (hM₀.toFLModule.modPow hM₀.sat_p_zp n).Carrier) ∈ K.carrier
          rw [hadd]
          exact Submodule.add_mem K.carrier hk₁ hk₂
        zero_mem' := ⟨Submodule.zero_mem M₀, by
          change (hM₀.toFLModule.modPowMkQ n (0 : (hM₀.toFLModule).Carrier) :
              (hM₀.toFLModule.modPow hM₀.sat_p_zp n).Carrier) ∈ K.carrier
          rw [(hM₀.toFLModule.modPowMkQ n).map_zero]
          exact Submodule.zero_mem K.carrier⟩ })
    (smul_mem' := by
      rintro c d ⟨hd, hk⟩
      refine ⟨Submodule.smul_mem M₀ c hd, ?_⟩
      change (hM₀.toFLModule.modPowMkQ n
          (⟨Dcris.coeffAction (p := p) (dualRep ρ₀) c d, Submodule.smul_mem M₀ c hd⟩ : (hM₀.toFLModule).Carrier) :
          (hM₀.toFLModule.modPow hM₀.sat_p_zp n).Carrier) ∈ K.carrier
      have hsm : (hM₀.toFLModule.modPowMkQ n
          (⟨Dcris.coeffAction (p := p) (dualRep ρ₀) c d, Submodule.smul_mem M₀ c hd⟩ : (hM₀.toFLModule).Carrier) :
          (hM₀.toFLModule.modPow hM₀.sat_p_zp n).Carrier) =
          (Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ n}) c) •
            (hM₀.toFLModule.modPowMkQ n ⟨d, hd⟩ : (hM₀.toFLModule.modPow hM₀.sat_p_zp n).Carrier) := rfl
      rw [hsm]
      exact Submodule.smul_mem K.carrier _ hk)

lemma StrictFLSubmodule.mem_preimage_iff {L₀ : Type*} [AddCommGroup L₀] [Module ℤ_[p] L₀]
    {ρ₀ : Representation ℤ_[p] Γ L₀}
    {M₀ : @Submodule ℤ_[p] (Dcris (p := p) (dualRep ρ₀)) _ _ (Dcris.moduleCoeff (p := p) (dualRep ρ₀))}
    {hM₀ : IsStronglyDivisible (p := p) (dualRep ρ₀) M₀}
    {n : ℕ} (K : StrictFLSubmodule hM₀.toFLModule hM₀.sat_p_zp n)
    (d : Dcris (p := p) (dualRep ρ₀)) :
    d ∈ K.preimage ↔
      ∃ hd : d ∈ M₀,
        (hM₀.toFLModule.modPowMkQ n ⟨d, hd⟩ : (hM₀.toFLModule.modPow hM₀.sat_p_zp n).Carrier) ∈
          K.carrier := Iff.rfl

lemma StrictFLSubmodule.preimage_le {L₀ : Type*} [AddCommGroup L₀] [Module ℤ_[p] L₀]
    {ρ₀ : Representation ℤ_[p] Γ L₀}
    {M₀ : @Submodule ℤ_[p] (Dcris (p := p) (dualRep ρ₀)) _ _ (Dcris.moduleCoeff (p := p) (dualRep ρ₀))}
    {hM₀ : IsStronglyDivisible (p := p) (dualRep ρ₀) M₀}
    {n : ℕ} (K : StrictFLSubmodule hM₀.toFLModule hM₀.sat_p_zp n) :
    K.preimage ≤ M₀ := fun _ hd => hd.1

lemma StrictFLSubmodule.p_pow_smul_mem_preimage {L₀ : Type*} [AddCommGroup L₀] [Module ℤ_[p] L₀]
    {ρ₀ : Representation ℤ_[p] Γ L₀}
    {M₀ : @Submodule ℤ_[p] (Dcris (p := p) (dualRep ρ₀)) _ _ (Dcris.moduleCoeff (p := p) (dualRep ρ₀))}
    {hM₀ : IsStronglyDivisible (p := p) (dualRep ρ₀) M₀}
    {n : ℕ} (K : StrictFLSubmodule hM₀.toFLModule hM₀.sat_p_zp n)
    {d : Dcris (p := p) (dualRep ρ₀)} (hd : d ∈ M₀) :
    ((p : ℤ_[p]) ^ n) • d ∈ K.preimage := by
  have hmem : ((p : ℤ_[p]) ^ n) • d ∈ M₀ := by
    rw [← Dcris.coeffAction_zp_eq_smul]
    exact Submodule.smul_mem M₀ ((p : ℤ_[p]) ^ n) hd
  refine ⟨hmem, ?_⟩
  have h0 : hM₀.toFLModule.modPowMkQ n ⟨((p : ℤ_[p]) ^ n) • d, hmem⟩ =
      hM₀.toFLModule.modPowMkQ n (0 : (hM₀.toFLModule).Carrier) := by
    rw [FLModule.modPowMkQ_eq_iff]
    refine ⟨⟨d, hd⟩, Subtype.ext ?_⟩
    change Dcris.coeffAction (p := p) (dualRep ρ₀) ((p : ℤ_[p]) ^ n) d = ((p : ℤ_[p]) ^ n) • d - 0
    rw [Dcris.coeffAction_zp_eq_smul]
    exact (sub_zero (((p : ℤ_[p]) ^ n) • d)).symm
  rw [map_zero] at h0
  change (hM₀.toFLModule.modPowMkQ n ⟨((p : ℤ_[p]) ^ n) • d, hmem⟩ :
      (hM₀.toFLModule.modPow hM₀.sat_p_zp n).Carrier) ∈ K.carrier
  rw [h0]
  exact Submodule.zero_mem K.carrier

/-- Helper: `(M.modPow hsat_p n).divFrob r` applied to a quotient element lifted from `m ∈ M.fil r`
equals `mkQ (M.divFrob r ⟨m, hm⟩)`. -/
private lemma modPow_divFrob_mk_aux (M : FLModule ℤ_[p] (RingHom.id ℤ_[p]) p)
    (hsat_p : ∀ (i : ℕ) (x : M.Carrier), (p : ℤ_[p]) • x ∈ M.fil i → x ∈ M.fil i)
    (n r : ℕ) (m : M.Carrier) (hm : m ∈ M.fil r)
    (q : (M.modPow hsat_p n).fil r)
    (hq : Submodule.mkQ (Ideal.span {(p : ℤ_[p]) ^ n} • (⊤ : Submodule ℤ_[p] M.Carrier)) m = q.1) :
    (M.modPow hsat_p n).divFrob r q =
      Submodule.mkQ (Ideal.span {(p : ℤ_[p]) ^ n} • (⊤ : Submodule ℤ_[p] M.Carrier))
        (M.divFrob r ⟨m, hm⟩) := by
  let I : Ideal ℤ_[p] := Ideal.span {(p : ℤ_[p]) ^ n}
  have hchoose : ∃ x : M.Carrier, x ∈ M.fil r ∧
      Submodule.mkQ (I • (⊤ : Submodule ℤ_[p] M.Carrier)) x = q.1 := q.2
  have hdiff : hchoose.choose - m ∈ I • (⊤ : Submodule ℤ_[p] M.Carrier) :=
    (Submodule.Quotient.eq _).mp (hchoose.choose_spec.2.trans hq.symm)
  have hinf : hchoose.choose - m ∈ I • M.fil r := by
    rw [← M.fil_inf_p_pow_eq hsat_p r n]
    exact ⟨Submodule.sub_mem _ hchoose.choose_spec.1 hm, hdiff⟩
  have hex : ∃ y ∈ M.fil r, ((p : ℤ_[p]) ^ n) • y = hchoose.choose - m := by
    refine Submodule.smul_induction_on hinf ?_ ?_
    · intro a ha y hy
      rcases Ideal.mem_span_singleton.mp ha with ⟨c, rfl⟩
      exact ⟨c • y, Submodule.smul_mem _ c hy, by rw [mul_comm, mul_smul, smul_comm]⟩
    · rintro _ _ ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, rfl⟩
      exact ⟨y₁ + y₂, Submodule.add_mem _ hy₁ hy₂, smul_add _ y₁ y₂⟩
  rcases hex with ⟨y, hy, hy_eq⟩
  have hsub : (⟨hchoose.choose, hchoose.choose_spec.1⟩ : M.fil r) - ⟨m, hm⟩ =
      ((p : ℤ_[p]) ^ n) • (⟨y, hy⟩ : M.fil r) := Subtype.ext hy_eq.symm
  have hfd : M.divFrob r ⟨hchoose.choose, hchoose.choose_spec.1⟩ - M.divFrob r ⟨m, hm⟩ =
      ((p : ℤ_[p]) ^ n) • M.divFrob r ⟨y, hy⟩ := by
    rw [← map_sub, hsub, map_smul]
  change Submodule.Quotient.mk (M.divFrob r ⟨hchoose.choose, hchoose.choose_spec.1⟩) =
    Submodule.Quotient.mk (M.divFrob r ⟨m, hm⟩)
  rw [Submodule.Quotient.eq, hfd]
  exact Submodule.smul_mem_smul (Ideal.subset_span rfl) trivial

/-- **Strong Divisibility of the Preimage Lattice `π_n⁻¹(K) ⊂ M₀`**:
for any strongly divisible lattice `M₀ ⊂ D_cris(L₀^∨)` and any strict FL-submodule
`K ⊆ M₀ / p^n M₀`, the preimage `π_n⁻¹(K) ⊂ M₀` is strongly divisible. -/
theorem StrictFLSubmodule.preimage_isStronglyDivisible
    {L₀ : Type*} [AddCommGroup L₀] [Module ℤ_[p] L₀]
    {ρ₀ : Representation ℤ_[p] Γ L₀}
    {M₀ : @Submodule ℤ_[p] (Dcris (p := p) (dualRep ρ₀)) _ _ (Dcris.moduleCoeff (p := p) (dualRep ρ₀))}
    {hM₀ : IsStronglyDivisible (p := p) (dualRep ρ₀) M₀}
    {n : ℕ} (K : StrictFLSubmodule hM₀.toFLModule hM₀.sat_p_zp n) :
    IsStronglyDivisible (p := p) (dualRep ρ₀) K.preimage := by
  let mkQ := hM₀.toFLModule.modPowMkQ n
  have hdiv : ∀ (i : ℕ) (d : Dcris (p := p) (dualRep ρ₀)),
      d ∈ K.preimage → d ∈ Dcris.hodgeFil (p := p) (dualRep ρ₀) (i : ℤ) →
        ((p : ℚ_[p]) ^ i)⁻¹ • Dcris.frobQp (p := p) (dualRep ρ₀) d ∈ K.preimage := by
    intro i d ⟨hdM, hdK⟩ hdFil
    have hyM : ((p : ℚ_[p]) ^ i)⁻¹ • Dcris.frobQp (p := p) (dualRep ρ₀) d ∈ M₀ :=
      hM₀.divFrob_mem i d hdM hdFil
    refine ⟨hyM, ?_⟩
    have hq_fil : mkQ ⟨d, hdM⟩ ∈ (hM₀.toFLModule.modPow hM₀.sat_p_zp n).fil i :=
      ⟨⟨d, hdM⟩, hdFil, rfl⟩
    have hmod := modPow_divFrob_mk_aux hM₀.toFLModule hM₀.sat_p_zp n i ⟨d, hdM⟩ hdFil
      ⟨mkQ ⟨d, hdM⟩, hq_fil⟩ rfl
    have hmemK := K.divFrob_mem i ⟨mkQ ⟨d, hdM⟩, hq_fil⟩ hdK
    rw [hmod] at hmemK
    exact hmemK
  refine
    { fil_zero := fun d hd => hM₀.fil_zero d hd.1
      fil_top := fun d hd hfil => hM₀.fil_top d hd.1 hfil
      divFrob_mem := hdiv
      span_divFrob := ?_ }
  let _ : Module ℤ_[p] (Dcris (p := p) (dualRep ρ₀)) := Dcris.moduleCoeff (p := p) (dualRep ρ₀)
  let S : Submodule ℤ_[p] (Dcris (p := p) (dualRep ρ₀)) :=
    Submodule.span ℤ_[p]
      (⋃ i : Fin (p - 1),
        { y : Dcris (p := p) (dualRep ρ₀) |
          ∃ d ∈ K.preimage, d ∈ Dcris.hodgeFil (p := p) (dualRep ρ₀) (i.1 : ℤ) ∧
            y = ((p : ℚ_[p]) ^ i.1)⁻¹ • Dcris.frobQp (p := p) (dualRep ρ₀) d })
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, ⟨d, hdK, hdFil, rfl⟩⟩
    exact hdiv i.1 d hdK hdFil
  · -- Step 1: `p^n • M₀ ≤ S`.
    have hpn_le_S : ∀ d ∈ M₀, Dcris.coeffAction (p := p) (dualRep ρ₀) ((p : ℤ_[p]) ^ n) d ∈ S := by
      intro d hd
      have hd_span : d ∈ Submodule.span ℤ_[p]
          (⋃ i : Fin (p - 1),
            { y : Dcris (p := p) (dualRep ρ₀) |
              ∃ x ∈ M₀, x ∈ Dcris.hodgeFil (p := p) (dualRep ρ₀) (i.1 : ℤ) ∧
                y = ((p : ℚ_[p]) ^ i.1)⁻¹ • Dcris.frobQp (p := p) (dualRep ρ₀) x }) := by
        rw [hM₀.span_divFrob]; exact hd
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hd_span
      · rintro _ ⟨_, ⟨i, rfl⟩, ⟨x, hxM, hxFil, rfl⟩⟩
        refine Submodule.subset_span (Set.mem_iUnion.mpr ⟨i, ?_⟩)
        refine ⟨Dcris.coeffAction (p := p) (dualRep ρ₀) ((p : ℤ_[p]) ^ n) x,
          (Dcris.coeffAction_zp_eq_smul (dualRep ρ₀) _ x).symm ▸ K.p_pow_smul_mem_preimage hxM,
          Dcris.coeffAction_mem_hodgeFil _ _ _ hxFil, ?_⟩
        rw [Dcris.coeffAction_comm_smul_Qp]
        congr 1
        exact Dcris.coeffAction_comm_frob (p := p) (dualRep ρ₀) ((p : ℤ_[p]) ^ n) x
      · rw [map_zero]; exact Submodule.zero_mem S
      · intro x y _ _ ihx ihy
        rw [map_add]; exact Submodule.add_mem S ihx ihy
      · intro c x _ ihx
        have hcomm : Dcris.coeffAction (p := p) (dualRep ρ₀) ((p : ℤ_[p]) ^ n)
              (Dcris.coeffAction (p := p) (dualRep ρ₀) c x) =
            Dcris.coeffAction (p := p) (dualRep ρ₀) c
              (Dcris.coeffAction (p := p) (dualRep ρ₀) ((p : ℤ_[p]) ^ n) x) :=
          ((Dcris.moduleCoeff (p := p) (dualRep ρ₀)).mul_smul ((p : ℤ_[p]) ^ n) c x).symm.trans
            (by rw [mul_comm]; exact (Dcris.moduleCoeff (p := p) (dualRep ρ₀)).mul_smul c ((p : ℤ_[p]) ^ n) x)
        change Dcris.coeffAction (p := p) (dualRep ρ₀) ((p : ℤ_[p]) ^ n)
            (Dcris.coeffAction (p := p) (dualRep ρ₀) c x) ∈ S
        rw [hcomm]
        exact Submodule.smul_mem S c ihx
    -- Step 2: Every `q ∈ K.carrier` is `mkQ ⟨s, hsM⟩` for some `s ∈ S`.
    have hK_lift : ∀ q ∈ K.carrier, ∃ s : Dcris (p := p) (dualRep ρ₀),
        s ∈ S ∧ ∃ hsM : s ∈ M₀, (mkQ ⟨s, hsM⟩ : (hM₀.toFLModule.modPow hM₀.sat_p_zp n).Carrier) = q := by
      intro q hq
      rw [← K.span_divFrob] at hq
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hq
      · rintro _ ⟨_, ⟨i, rfl⟩, ⟨x, hxK, rfl⟩⟩
        rcases x.2 with ⟨m, hmFil, hmq⟩
        have hmK : m.1 ∈ K.preimage := ⟨m.2, hmq.symm ▸ hxK⟩
        set y := ((p : ℚ_[p]) ^ i.1)⁻¹ • Dcris.frobQp (p := p) (dualRep ρ₀) m.1
        have hyS : y ∈ S :=
          Submodule.subset_span (Set.mem_iUnion.mpr ⟨i, ⟨m.1, hmK, hmFil, rfl⟩⟩)
        have hyM : y ∈ M₀ := hM₀.divFrob_mem i.1 m.1 m.2 hmFil
        refine ⟨y, hyS, hyM, ?_⟩
        exact (modPow_divFrob_mk_aux hM₀.toFLModule hM₀.sat_p_zp n i.1 m hmFil x hmq).symm
      · exact ⟨0, Submodule.zero_mem S, Submodule.zero_mem M₀, map_zero mkQ⟩
      · rintro q₁ q₂ _ _ ⟨s₁, hs₁S, hs₁M, hq₁⟩ ⟨s₂, hs₂S, hs₂M, hq₂⟩
        refine ⟨s₁ + s₂, Submodule.add_mem S hs₁S hs₂S, Submodule.add_mem M₀ hs₁M hs₂M, ?_⟩
        have hadd : (mkQ ⟨s₁ + s₂, Submodule.add_mem M₀ hs₁M hs₂M⟩ :
              (hM₀.toFLModule.modPow hM₀.sat_p_zp n).Carrier) =
            (mkQ ⟨s₁, hs₁M⟩ : (hM₀.toFLModule.modPow hM₀.sat_p_zp n).Carrier) +
              (mkQ ⟨s₂, hs₂M⟩ : (hM₀.toFLModule.modPow hM₀.sat_p_zp n).Carrier) :=
          mkQ.map_add ⟨s₁, hs₁M⟩ ⟨s₂, hs₂M⟩
        rw [hadd, hq₁, hq₂]
        rfl
      · rintro a q₁ _ ⟨s₁, hs₁S, hs₁M, hq₁⟩
        obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective a
        refine ⟨Dcris.coeffAction (p := p) (dualRep ρ₀) c s₁, Submodule.smul_mem S c hs₁S,
          Submodule.smul_mem M₀ c hs₁M, ?_⟩
        have hsm : (mkQ ⟨Dcris.coeffAction (p := p) (dualRep ρ₀) c s₁, Submodule.smul_mem M₀ c hs₁M⟩ :
              (hM₀.toFLModule.modPow hM₀.sat_p_zp n).Carrier) =
            (Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ n}) c) •
              (mkQ ⟨s₁, hs₁M⟩ : (hM₀.toFLModule.modPow hM₀.sat_p_zp n).Carrier) := rfl
        rw [hsm, hq₁]
        rfl
    -- Step 3: Conclude `K.preimage ≤ S`.
    rintro d ⟨hdM, hdK⟩
    obtain ⟨s, hsS, hsM, hsq⟩ := hK_lift (mkQ ⟨d, hdM⟩) hdK
    obtain ⟨m, hm⟩ := (FLModule.modPowMkQ_eq_iff hM₀.toFLModule n ⟨d, hdM⟩ ⟨s, hsM⟩).mp hsq.symm
    have hsub : d - s = Dcris.coeffAction (p := p) (dualRep ρ₀) ((p : ℤ_[p]) ^ n) m.1 :=
      (congrArg Subtype.val hm).symm
    have hds : d = s + Dcris.coeffAction (p := p) (dualRep ρ₀) ((p : ℤ_[p]) ^ n) m.1 := by
      rw [← hsub]; abel
    rw [hds]
    exact Submodule.add_mem S hsS (hpn_le_S m.1 m.2)

/-- **Pulled-Back & Rescaled Lattice `M(L) := p^{-n} • D_cris(ι^∨)(π_n⁻¹(K)) ⊂ D_cris(L^∨)`**:
for a `Γ`-stable sublattice `p^n • L₀ ≤ L ≤ L₀` and a strict FL-submodule `K ⊆ M₀ / p^n M₀`,
constructs the strongly divisible lattice `M(L) ⊂ D_cris(L^∨)`. -/
def pulledBackLattice {L₀ : Type*} [AddCommGroup L₀] [Module ℤ_[p] L₀]
    (ρ₀ : Representation ℤ_[p] Γ L₀) (L : Submodule ℤ_[p] L₀)
    (hL_gal : ∀ (g : Γ) (x : L₀), x ∈ L → ρ₀ g x ∈ L)
    {M₀ : @Submodule ℤ_[p] (Dcris (p := p) (dualRep ρ₀)) _ _ (Dcris.moduleCoeff (p := p) (dualRep ρ₀))}
    {hM₀ : IsStronglyDivisible (p := p) (dualRep ρ₀) M₀}
    {n : ℕ} (hpn : ∀ x : L₀, ((p : ℤ_[p]) ^ n) • x ∈ L)
    (K : StrictFLSubmodule hM₀.toFLModule hM₀.sat_p_zp n) :
    @Submodule ℤ_[p] (Dcris (p := p) (dualRep (sublatticeRep ρ₀ L hL_gal))) _ _
      (Dcris.moduleCoeff (p := p) (dualRep (sublatticeRep ρ₀ L hL_gal))) :=
  let eD := Dcris.sublatticeDualEquiv (p := p) ρ₀ L hL_gal n hpn
  @Submodule.mk ℤ_[p] (Dcris (p := p) (dualRep (sublatticeRep ρ₀ L hL_gal))) _ _
    (Dcris.moduleCoeff (p := p) (dualRep (sublatticeRep ρ₀ L hL_gal)))
    (toAddSubmonoid :=
      { carrier := { y | ∃ d ∈ K.preimage, (((p : ℚ_[p]) ^ n)⁻¹) • eD d = y }
        add_mem' := by
          rintro _ _ ⟨d₁, h₁, rfl⟩ ⟨d₂, h₂, rfl⟩
          exact ⟨d₁ + d₂, Submodule.add_mem K.preimage h₁ h₂, by rw [map_add, smul_add]⟩
        zero_mem' := ⟨0, Submodule.zero_mem K.preimage, by rw [map_zero, smul_zero]⟩ })
    (smul_mem' := by
      rintro c _ ⟨d, hd, rfl⟩
      refine ⟨Dcris.coeffAction (p := p) (dualRep ρ₀) c d, Submodule.smul_mem K.preimage c hd, ?_⟩
      change (((p : ℚ_[p]) ^ n)⁻¹) • eD (Dcris.coeffAction (p := p) (dualRep ρ₀) c d) =
        Dcris.coeffAction (p := p) (dualRep (sublatticeRep ρ₀ L hL_gal)) c
          ((((p : ℚ_[p]) ^ n)⁻¹) • eD d)
      rw [Dcris.coeffAction_zp_eq_smul, Dcris.coeffAction_zp_eq_smul,
        ← algebraMap_smul ℚ_[p] c d, map_smul, ← algebraMap_smul ℚ_[p] c, smul_comm])

lemma mem_pulledBackLattice_iff {L₀ : Type*} [AddCommGroup L₀] [Module ℤ_[p] L₀]
    (ρ₀ : Representation ℤ_[p] Γ L₀) (L : Submodule ℤ_[p] L₀)
    (hL_gal : ∀ (g : Γ) (x : L₀), x ∈ L → ρ₀ g x ∈ L)
    {M₀ : @Submodule ℤ_[p] (Dcris (p := p) (dualRep ρ₀)) _ _ (Dcris.moduleCoeff (p := p) (dualRep ρ₀))}
    {hM₀ : IsStronglyDivisible (p := p) (dualRep ρ₀) M₀}
    {n : ℕ} (hpn : ∀ x : L₀, ((p : ℤ_[p]) ^ n) • x ∈ L)
    (K : StrictFLSubmodule hM₀.toFLModule hM₀.sat_p_zp n)
    (y : Dcris (p := p) (dualRep (sublatticeRep ρ₀ L hL_gal))) :
    y ∈ pulledBackLattice (p := p) ρ₀ L hL_gal hpn K ↔
      ∃ d ∈ K.preimage,
        (((p : ℚ_[p]) ^ n)⁻¹) • Dcris.sublatticeDualEquiv (p := p) ρ₀ L hL_gal n hpn d = y :=
  Iff.rfl

set_option maxHeartbeats 600000 in
/-- **Strong Divisibility of `M(L) = p^{-n} • D_cris(ι^∨)(π_n⁻¹(K))`**:
`pulledBackLattice ρ₀ L hL_gal hpn K` is strongly divisible in `D_cris(L^∨)`. -/
theorem pulledBackLattice_isStronglyDivisible {L₀ : Type*} [AddCommGroup L₀] [Module ℤ_[p] L₀]
    (ρ₀ : Representation ℤ_[p] Γ L₀) (L : Submodule ℤ_[p] L₀)
    (hL_gal : ∀ (g : Γ) (x : L₀), x ∈ L → ρ₀ g x ∈ L)
    {M₀ : @Submodule ℤ_[p] (Dcris (p := p) (dualRep ρ₀)) _ _ (Dcris.moduleCoeff (p := p) (dualRep ρ₀))}
    {hM₀ : IsStronglyDivisible (p := p) (dualRep ρ₀) M₀}
    {n : ℕ} (hpn : ∀ x : L₀, ((p : ℤ_[p]) ^ n) • x ∈ L)
    (K : StrictFLSubmodule hM₀.toFLModule hM₀.sat_p_zp n) :
    IsStronglyDivisible (p := p) (dualRep (sublatticeRep ρ₀ L hL_gal))
      (pulledBackLattice (p := p) ρ₀ L hL_gal hpn K) := by
  have hK := K.preimage_isStronglyDivisible
  let eD := Dcris.sublatticeDualEquiv (p := p) ρ₀ L hL_gal n hpn
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hfil_iff : ∀ (r : ℤ) (d : Dcris (p := p) (dualRep ρ₀)),
      (((p : ℚ_[p]) ^ n)⁻¹) • eD d ∈
          Dcris.hodgeFil (p := p) (dualRep (sublatticeRep ρ₀ L hL_gal)) r ↔
        d ∈ Dcris.hodgeFil (p := p) (dualRep ρ₀) r := by
    intro r d
    constructor
    · intro h
      have h1 : ((p : ℚ_[p]) ^ n) • ((((p : ℚ_[p]) ^ n)⁻¹) • eD d) ∈
          Dcris.hodgeFil (p := p) (dualRep (sublatticeRep ρ₀ L hL_gal)) r :=
        Dcris.smul_Qp_mem_hodgeFil _ r _ h
      rw [smul_smul, mul_inv_cancel₀ (pow_ne_zero n hp0), one_smul] at h1
      exact (Dcris.sublatticeDualEquiv_mem_hodgeFil_iff ρ₀ L hL_gal n hpn r d).mp h1
    · intro h
      exact Dcris.smul_Qp_mem_hodgeFil _ r _
        ((Dcris.sublatticeDualEquiv_mem_hodgeFil_iff ρ₀ L hL_gal n hpn r d).mpr h)
  have hfrob_eq : ∀ (i : ℕ) (d : Dcris (p := p) (dualRep ρ₀)),
      ((p : ℚ_[p]) ^ i)⁻¹ •
          Dcris.frobQp (p := p) (dualRep (sublatticeRep ρ₀ L hL_gal)) ((((p : ℚ_[p]) ^ n)⁻¹) • eD d) =
        (((p : ℚ_[p]) ^ n)⁻¹) •
          eD (((p : ℚ_[p]) ^ i)⁻¹ • Dcris.frobQp (p := p) (dualRep ρ₀) d) := by
    intro i d
    rw [map_smul, map_smul, ← Dcris.sublatticeDualEquiv_comm_frobQp ρ₀ L hL_gal n hpn d, smul_comm]
  refine
    { fil_zero := by
        rintro _ ⟨d, hd, rfl⟩
        exact (hfil_iff 0 d).mpr (hK.fil_zero d hd)
      fil_top := by
        rintro _ ⟨d, hd, rfl⟩ hfil
        have hd0 : d = 0 := hK.fil_top d hd ((hfil_iff ((p - 1 : ℕ) : ℤ) d).mp hfil)
        rw [hd0, map_zero, smul_zero]
      divFrob_mem := by
        rintro i _ ⟨d, hd, rfl⟩ hfil
        rw [hfrob_eq i d]
        exact ⟨_, hK.divFrob_mem i d hd ((hfil_iff (i : ℤ) d).mp hfil), rfl⟩
      span_divFrob := ?_ }
  let _ : Module ℤ_[p] (Dcris (p := p) (dualRep (sublatticeRep ρ₀ L hL_gal))) :=
    Dcris.moduleCoeff (p := p) (dualRep (sublatticeRep ρ₀ L hL_gal))
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, ⟨_, ⟨d, hd, rfl⟩, hfil, rfl⟩⟩
    rw [hfrob_eq i.1 d]
    exact ⟨_, hK.divFrob_mem i.1 d hd ((hfil_iff (i.1 : ℤ) d).mp hfil), rfl⟩
  · rintro _ ⟨d, hd, rfl⟩
    let _ : Module ℤ_[p] (Dcris (p := p) (dualRep ρ₀)) := Dcris.moduleCoeff (p := p) (dualRep ρ₀)
    have hd_span : d ∈ Submodule.span ℤ_[p]
        (⋃ i : Fin (p - 1),
          { y : Dcris (p := p) (dualRep ρ₀) |
            ∃ x ∈ K.preimage, x ∈ Dcris.hodgeFil (p := p) (dualRep ρ₀) (i.1 : ℤ) ∧
              y = ((p : ℚ_[p]) ^ i.1)⁻¹ • Dcris.frobQp (p := p) (dualRep ρ₀) x }) := by
      rw [hK.span_divFrob]; exact hd
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hd_span
    · rintro _ ⟨_, ⟨i, rfl⟩, ⟨x, hxK, hxFil, rfl⟩⟩
      refine Submodule.subset_span (Set.mem_iUnion.mpr ⟨i, ?_⟩)
      exact ⟨(((p : ℚ_[p]) ^ n)⁻¹) • eD x, ⟨x, hxK, rfl⟩, (hfil_iff (i.1 : ℤ) x).mpr hxFil,
        (hfrob_eq i.1 x).symm⟩
    · rw [map_zero, smul_zero]; exact Submodule.zero_mem _
    · intro x y _ _ ihx ihy
      rw [map_add, smul_add]; exact Submodule.add_mem _ ihx ihy
    · intro c x _ ihx
      have hsm : (((p : ℚ_[p]) ^ n)⁻¹) • eD (Dcris.coeffAction (p := p) (dualRep ρ₀) c x) =
          Dcris.coeffAction (p := p) (dualRep (sublatticeRep ρ₀ L hL_gal)) c
            ((((p : ℚ_[p]) ^ n)⁻¹) • eD x) := by
        have h1 : Dcris.coeffAction (p := p) (dualRep ρ₀) c x = (algebraMap ℤ_[p] ℚ_[p] c) • x :=
          Dcris.coeffAction_algebraMap_zp (R := ℤ_[p]) (dualRep ρ₀) c x
        have h2 : Dcris.coeffAction (p := p) (dualRep (sublatticeRep ρ₀ L hL_gal)) c
              ((((p : ℚ_[p]) ^ n)⁻¹) • eD x) =
            (algebraMap ℤ_[p] ℚ_[p] c) • ((((p : ℚ_[p]) ^ n)⁻¹) • eD x) :=
          Dcris.coeffAction_algebraMap_zp (R := ℤ_[p]) (dualRep (sublatticeRep ρ₀ L hL_gal)) c _
        rw [h1, h2, map_smul, smul_comm]
      change (((p : ℚ_[p]) ^ n)⁻¹) • eD (Dcris.coeffAction (p := p) (dualRep ρ₀) c x) ∈ _
      rw [hsm]
      exact Submodule.smul_mem _ c ihx

end PulledBackStronglyDivisible

/-! ============================================================================================
## Section 3: Explicit Construction of `AcrisIntegralLift` on `M(L)`, Bijectivity of `eval_L`
   and `eval_{L, m}`, and Saturation (Fontaine–Laffaille Theorem 8.4 & GHLS §2.3)
============================================================================================ -/

section PulledBackAcrisLift

variable {p : ℕ} [hp : ThePrime p] {Γ : Type*} [Group Γ] [OverGp Γ p]

/-- Expansion of any element `z ∈ A ⊗[ℤ_[p]] L^∨` in the dual basis `b.dualBasis` using `evalAt`. -/
lemma eq_sum_evalAt_tmul_dualBasis (A : Type*) [CommRing A] [Algebra ℤ_[p] A]
    {L : Type*} [AddCommGroup L] [Module ℤ_[p] L]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℤ_[p] L)
    (z : A ⊗[ℤ_[p]] Module.Dual ℤ_[p] L) :
    z = ∑ i : ι, (evalAt (p := p) A (b i) z) ⊗ₜ[ℤ_[p]] b.dualBasis i := by
  induction z using TensorProduct.inductionOn with
  | tmul a φ =>
    simp only [evalAt_tmul]
    have hsum : ∑ i : ι, ((φ (b i)) • a) ⊗ₜ[ℤ_[p]] b.dualBasis i =
        ∑ i : ι, a ⊗ₜ[ℤ_[p]] ((φ (b i)) • b.dualBasis i) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [TensorProduct.smul_tmul]
    rw [hsum, ← tmul_sum]
    congr 1
    apply b.ext
    intro j
    simp
  | add z₁ z₂ hz₁ hz₂ =>
    simp only [map_add, add_tmul, Finset.sum_add_distrib]
    rw [← hz₁, ← hz₂]

/-- `p^n`-torsion-freeness of `A_cris ⊗[ℤ_[p]] L^∨` for a finite free lattice `L`. -/
lemma p_pow_smul_acrisTensor_inj {L : Type*} [AddCommGroup L] [Module ℤ_[p] L]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℤ_[p] L)
    (n : ℕ) {z₁ z₂ : Acris (p := p) ⊗[ℤ_[p]] Module.Dual ℤ_[p] L}
    (h : ((p : ℤ_[p]) ^ n) • z₁ = ((p : ℤ_[p]) ^ n) • z₂) : z₁ = z₂ := by
  rw [eq_sum_evalAt_tmul_dualBasis (p := p) (Acris (p := p)) b z₁,
    eq_sum_evalAt_tmul_dualBasis (p := p) (Acris (p := p)) b z₂]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  apply Acris.p_pow_regular (p := p) n
  have hev := congrArg (fun z => evalAt (p := p) (Acris (p := p)) (b i) z) h
  have h1 : evalAt (p := p) (Acris (p := p)) (b i) (((p : ℤ_[p]) ^ n) • z₁) =
      (p : Acris (p := p)) ^ n * evalAt (p := p) (Acris (p := p)) (b i) z₁ := by
    have hsm : evalAt (p := p) (Acris (p := p)) (b i) (((p : ℤ_[p]) ^ n) • z₁) =
        ((p : ℤ_[p]) ^ n) • evalAt (p := p) (Acris (p := p)) (b i) z₁ :=
      ((evalAt (p := p) (Acris (p := p)) (b i)).restrictScalars ℤ_[p]).map_smul ((p : ℤ_[p]) ^ n) z₁
    rw [hsm, Algebra.smul_def, map_pow, map_natCast]
  have h2 : evalAt (p := p) (Acris (p := p)) (b i) (((p : ℤ_[p]) ^ n) • z₂) =
      (p : Acris (p := p)) ^ n * evalAt (p := p) (Acris (p := p)) (b i) z₂ := by
    have hsm : evalAt (p := p) (Acris (p := p)) (b i) (((p : ℤ_[p]) ^ n) • z₂) =
        ((p : ℤ_[p]) ^ n) • evalAt (p := p) (Acris (p := p)) (b i) z₂ :=
      ((evalAt (p := p) (Acris (p := p)) (b i)).restrictScalars ℤ_[p]).map_smul ((p : ℤ_[p]) ^ n) z₂
    rw [hsm, Algebra.smul_def, map_pow, map_natCast]
  change (p : Acris (p := p)) ^ n * evalAt (p := p) (Acris (p := p)) (b i) z₁ =
    (p : Acris (p := p)) ^ n * evalAt (p := p) (Acris (p := p)) (b i) z₂
  rw [← h1, ← h2]
  exact hev

/-- **Torsion-Quotient Correspondence Helper**:
if `ℓ ∈ L ↔ ∀ k ∈ K.carrier, (lift₀.evalLMod n (mk ℓ)).toLinearMap k = 0`, then
`ℓ ∈ L ↔ ∀ d ∈ K.preimage, (p : Acris)^n ∣ evalAt Acris ℓ (lift₀.toAcrisTensor d)`. -/
lemma mem_sublattice_iff_p_pow_dvd_of_modPow_ker
    {L₀ : Type*} [AddCommGroup L₀] [Module ℤ_[p] L₀]
    {ρ₀ : Representation ℤ_[p] Γ L₀}
    {M₀ : @Submodule ℤ_[p] (Dcris (p := p) (dualRep ρ₀)) _ _ (Dcris.moduleCoeff (p := p) (dualRep ρ₀))}
    {hM₀ : IsStronglyDivisible (p := p) (dualRep ρ₀) M₀}
    (lift₀ : AcrisIntegralLift (p := p) ρ₀ hM₀)
    (L : Submodule ℤ_[p] L₀) (n : ℕ)
    (K : StrictFLSubmodule hM₀.toFLModule hM₀.sat_p_zp n)
    (hcorr : ∀ ℓ : L₀, ℓ ∈ L ↔
      ∀ q ∈ K.carrier, (lift₀.evalLMod n (Submodule.Quotient.mk ℓ)).toLinearMap q = 0)
    (ℓ : L₀) :
    ℓ ∈ L ↔
      ∀ (d : Dcris (p := p) (dualRep ρ₀)) (hd : d ∈ K.preimage),
        (p : Acris (p := p)) ^ n ∣
          evalAt (p := p) (Acris (p := p)) ℓ (lift₀.toAcrisTensor ⟨d, K.preimage_le hd⟩) := by
  rw [hcorr ℓ]
  have hmk_eq : ∀ (d : Dcris (p := p) (dualRep ρ₀)) (hdM : d ∈ M₀),
      (lift₀.evalLMod n (Submodule.Quotient.mk ℓ)).toLinearMap
          (hM₀.toFLModule.modPowMkQ n ⟨d, hdM⟩) =
        AcrisMod.mk (p := p) n
          (evalAt (p := p) (Acris (p := p)) ℓ (lift₀.toAcrisTensor ⟨d, hdM⟩)) := fun _ _ => rfl
  constructor
  · intro h d hd
    have h0 := h (hM₀.toFLModule.modPowMkQ n ⟨d, K.preimage_le hd⟩) hd.2
    rw [hmk_eq d (K.preimage_le hd)] at h0
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  · intro h q hq
    obtain ⟨m, rfl⟩ := FLModule.modPowMkQ_surjective hM₀.toFLModule hM₀.sat_p_zp n q
    have hdK : m.1 ∈ K.preimage := ⟨m.2, hq⟩
    change AcrisMod.mk (p := p) n
      (evalAt (p := p) (Acris (p := p)) ℓ (lift₀.toAcrisTensor m)) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (h m.1 hdK))

/-- Unique preimage extractor `m' ∈ M(L) ↦ d ∈ K.preimage` with `p^{-n} • eD d = m'`. -/
private def pulledBackPreimage {L₀ : Type*} [AddCommGroup L₀] [Module ℤ_[p] L₀]
    {ρ₀ : Representation ℤ_[p] Γ L₀} {L : Submodule ℤ_[p] L₀}
    {hL_gal : ∀ (g : Γ) (x : L₀), x ∈ L → ρ₀ g x ∈ L}
    {M₀ : @Submodule ℤ_[p] (Dcris (p := p) (dualRep ρ₀)) _ _ (Dcris.moduleCoeff (p := p) (dualRep ρ₀))}
    {hM₀ : IsStronglyDivisible (p := p) (dualRep ρ₀) M₀}
    {n : ℕ} {hpn : ∀ x : L₀, ((p : ℤ_[p]) ^ n) • x ∈ L}
    {K : StrictFLSubmodule hM₀.toFLModule hM₀.sat_p_zp n}
    (m' : pulledBackLattice (p := p) ρ₀ L hL_gal hpn K) :
    Dcris (p := p) (dualRep ρ₀) :=
  ((mem_pulledBackLattice_iff ρ₀ L hL_gal hpn K m'.1).mp m'.2).choose

private lemma pulledBackPreimage_mem {L₀ : Type*} [AddCommGroup L₀] [Module ℤ_[p] L₀]
    {ρ₀ : Representation ℤ_[p] Γ L₀} {L : Submodule ℤ_[p] L₀}
    {hL_gal : ∀ (g : Γ) (x : L₀), x ∈ L → ρ₀ g x ∈ L}
    {M₀ : @Submodule ℤ_[p] (Dcris (p := p) (dualRep ρ₀)) _ _ (Dcris.moduleCoeff (p := p) (dualRep ρ₀))}
    {hM₀ : IsStronglyDivisible (p := p) (dualRep ρ₀) M₀}
    {n : ℕ} {hpn : ∀ x : L₀, ((p : ℤ_[p]) ^ n) • x ∈ L}
    {K : StrictFLSubmodule hM₀.toFLModule hM₀.sat_p_zp n}
    (m' : pulledBackLattice (p := p) ρ₀ L hL_gal hpn K) :
    pulledBackPreimage m' ∈ K.preimage :=
  ((mem_pulledBackLattice_iff ρ₀ L hL_gal hpn K m'.1).mp m'.2).choose_spec.1

private lemma pulledBackPreimage_spec {L₀ : Type*} [AddCommGroup L₀] [Module ℤ_[p] L₀]
    {ρ₀ : Representation ℤ_[p] Γ L₀} {L : Submodule ℤ_[p] L₀}
    {hL_gal : ∀ (g : Γ) (x : L₀), x ∈ L → ρ₀ g x ∈ L}
    {M₀ : @Submodule ℤ_[p] (Dcris (p := p) (dualRep ρ₀)) _ _ (Dcris.moduleCoeff (p := p) (dualRep ρ₀))}
    {hM₀ : IsStronglyDivisible (p := p) (dualRep ρ₀) M₀}
    {n : ℕ} {hpn : ∀ x : L₀, ((p : ℤ_[p]) ^ n) • x ∈ L}
    {K : StrictFLSubmodule hM₀.toFLModule hM₀.sat_p_zp n}
    (m' : pulledBackLattice (p := p) ρ₀ L hL_gal hpn K) :
    (((p : ℚ_[p]) ^ n)⁻¹) •
        Dcris.sublatticeDualEquiv (p := p) ρ₀ L hL_gal n hpn (pulledBackPreimage m') = m'.1 :=
  ((mem_pulledBackLattice_iff ρ₀ L hL_gal hpn K m'.1).mp m'.2).choose_spec.2

private lemma pulledBackPreimage_unique {L₀ : Type*} [AddCommGroup L₀] [Module ℤ_[p] L₀]
    {ρ₀ : Representation ℤ_[p] Γ L₀} {L : Submodule ℤ_[p] L₀}
    {hL_gal : ∀ (g : Γ) (x : L₀), x ∈ L → ρ₀ g x ∈ L}
    {M₀ : @Submodule ℤ_[p] (Dcris (p := p) (dualRep ρ₀)) _ _ (Dcris.moduleCoeff (p := p) (dualRep ρ₀))}
    {hM₀ : IsStronglyDivisible (p := p) (dualRep ρ₀) M₀}
    {n : ℕ} {hpn : ∀ x : L₀, ((p : ℤ_[p]) ^ n) • x ∈ L}
    {K : StrictFLSubmodule hM₀.toFLModule hM₀.sat_p_zp n}
    (m' : pulledBackLattice (p := p) ρ₀ L hL_gal hpn K)
    (d : Dcris (p := p) (dualRep ρ₀))
    (hd : (((p : ℚ_[p]) ^ n)⁻¹) • Dcris.sublatticeDualEquiv (p := p) ρ₀ L hL_gal n hpn d = m'.1) :
    pulledBackPreimage m' = d := by
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  apply (Dcris.sublatticeDualEquiv (p := p) ρ₀ L hL_gal n hpn).injective
  have heq := (pulledBackPreimage_spec m').trans hd.symm
  have hmul := congrArg (((p : ℚ_[p]) ^ n) • ·) heq
  simpa [smul_smul, mul_inv_cancel₀ (pow_ne_zero n hp0)] using hmul

/-- Helper: `TensorProduct.map f id ∘ TensorProduct.map id g = TensorProduct.map id g ∘ TensorProduct.map f id`. -/
private lemma tensorProduct_map_id_comm {A B X Y : Type*}
    [AddCommGroup A] [Module ℤ_[p] A] [AddCommGroup B] [Module ℤ_[p] B]
    [AddCommGroup X] [Module ℤ_[p] X] [AddCommGroup Y] [Module ℤ_[p] Y]
    (f : A →ₗ[ℤ_[p]] B) (g : X →ₗ[ℤ_[p]] Y) (z : A ⊗[ℤ_[p]] X) :
    TensorProduct.map f (LinearMap.id : Y →ₗ[ℤ_[p]] Y)
        (TensorProduct.map (LinearMap.id : A →ₗ[ℤ_[p]] A) g z) =
      TensorProduct.map (LinearMap.id : B →ₗ[ℤ_[p]] B) g
        (TensorProduct.map f (LinearMap.id : X →ₗ[ℤ_[p]] X) z) := by
  induction z using TensorProduct.inductionOn with
  | tmul a x => simp
  | add z₁ z₂ hz₁ hz₂ =>
    rw [LinearMap.map_add, LinearMap.map_add, LinearMap.map_add, LinearMap.map_add, hz₁, hz₂]

/-- Helper: `TensorProduct.map f g₂ ∘ TensorProduct.map id u = TensorProduct.map id u ∘ TensorProduct.map f g₁`
when `u ∘ g₁ = g₂ ∘ u`. -/
private lemma tensorProduct_map_intertwine {A X Y : Type*}
    [AddCommGroup A] [Module ℤ_[p] A]
    [AddCommGroup X] [Module ℤ_[p] X] [AddCommGroup Y] [Module ℤ_[p] Y]
    (f : A →ₗ[ℤ_[p]] A) (g₁ : X →ₗ[ℤ_[p]] X) (g₂ : Y →ₗ[ℤ_[p]] Y) (u : X →ₗ[ℤ_[p]] Y)
    (hu : ∀ x : X, u (g₁ x) = g₂ (u x)) (z : A ⊗[ℤ_[p]] X) :
    TensorProduct.map f g₂ (TensorProduct.map (LinearMap.id : A →ₗ[ℤ_[p]] A) u z) =
      TensorProduct.map (LinearMap.id : A →ₗ[ℤ_[p]] A) u (TensorProduct.map f g₁ z) := by
  induction z using TensorProduct.inductionOn with
  | tmul a x => simp [hu x]
  | add z₁ z₂ hz₁ hz₂ =>
    rw [LinearMap.map_add, LinearMap.map_add, LinearMap.map_add, LinearMap.map_add, hz₁, hz₂]

/-- Helper: raw `A_cris`-tensor lift `M(L) → A_cris ⊗ L^∨` obtained by dividing dual-basis
coordinates by `p^n`. -/
private def pulledBackAcrisRaw
    {L₀ : Type*} [AddCommGroup L₀] [Module ℤ_[p] L₀]
    (ρ₀ : Representation ℤ_[p] Γ L₀) (L : Submodule ℤ_[p] L₀)
    (hL_gal : ∀ (g : Γ) (x : L₀), x ∈ L → ρ₀ g x ∈ L)
    {ιL : Type*} [Fintype ιL] [DecidableEq ιL] (bL : Module.Basis ιL ℤ_[p] L)
    {M₀ : @Submodule ℤ_[p] (Dcris (p := p) (dualRep ρ₀)) _ _ (Dcris.moduleCoeff (p := p) (dualRep ρ₀))}
    {hM₀ : IsStronglyDivisible (p := p) (dualRep ρ₀) M₀}
    (lift₀ : AcrisIntegralLift (p := p) ρ₀ hM₀)
    {n : ℕ} (hpn : ∀ x : L₀, ((p : ℤ_[p]) ^ n) • x ∈ L)
    (K : StrictFLSubmodule hM₀.toFLModule hM₀.sat_p_zp n)
    (hK_dvd : ∀ (ℓ : L) (d : Dcris (p := p) (dualRep ρ₀)) (hd : d ∈ K.preimage),
      (p : Acris (p := p)) ^ n ∣
        evalAt (p := p) (Acris (p := p)) ℓ.1 (lift₀.toAcrisTensor ⟨d, K.preimage_le hd⟩))
    (m' : pulledBackLattice (p := p) ρ₀ L hL_gal hpn K) :
    Acris (p := p) ⊗[ℤ_[p]] Module.Dual ℤ_[p] L :=
  ∑ i : ιL,
    ((hK_dvd (bL i) (pulledBackPreimage m') (pulledBackPreimage_mem m')).choose) ⊗ₜ[ℤ_[p]]
      bL.dualBasis i

private lemma p_pow_smul_pulledBackAcrisRaw
    {L₀ : Type*} [AddCommGroup L₀] [Module ℤ_[p] L₀]
    (ρ₀ : Representation ℤ_[p] Γ L₀) (L : Submodule ℤ_[p] L₀)
    (hL_gal : ∀ (g : Γ) (x : L₀), x ∈ L → ρ₀ g x ∈ L)
    {ιL : Type*} [Fintype ιL] [DecidableEq ιL] (bL : Module.Basis ιL ℤ_[p] L)
    {M₀ : @Submodule ℤ_[p] (Dcris (p := p) (dualRep ρ₀)) _ _ (Dcris.moduleCoeff (p := p) (dualRep ρ₀))}
    {hM₀ : IsStronglyDivisible (p := p) (dualRep ρ₀) M₀}
    (lift₀ : AcrisIntegralLift (p := p) ρ₀ hM₀)
    {n : ℕ} (hpn : ∀ x : L₀, ((p : ℤ_[p]) ^ n) • x ∈ L)
    (K : StrictFLSubmodule hM₀.toFLModule hM₀.sat_p_zp n)
    (hK_dvd : ∀ (ℓ : L) (d : Dcris (p := p) (dualRep ρ₀)) (hd : d ∈ K.preimage),
      (p : Acris (p := p)) ^ n ∣
        evalAt (p := p) (Acris (p := p)) ℓ.1 (lift₀.toAcrisTensor ⟨d, K.preimage_le hd⟩))
    (m' : pulledBackLattice (p := p) ρ₀ L hL_gal hpn K) :
    ((p : ℤ_[p]) ^ n) • pulledBackAcrisRaw (p := p) ρ₀ L hL_gal bL lift₀ hpn K hK_dvd m' =
      TensorProduct.map (LinearMap.id : Acris (p := p) →ₗ[ℤ_[p]] Acris (p := p)) L.subtype.dualMap
        (lift₀.toAcrisTensor ⟨pulledBackPreimage m', K.preimage_le (pulledBackPreimage_mem m')⟩) := by
  rw [eq_sum_evalAt_tmul_dualBasis (p := p) (Acris (p := p)) bL
    (TensorProduct.map LinearMap.id L.subtype.dualMap
      (lift₀.toAcrisTensor ⟨pulledBackPreimage m', K.preimage_le (pulledBackPreimage_mem m')⟩))]
  unfold pulledBackAcrisRaw
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [TensorProduct.smul_tmul', evalAt_map_dual]
  congr 1
  rw [Algebra.smul_def, map_pow, map_natCast,
    ← (hK_dvd (bL i) (pulledBackPreimage m') (pulledBackPreimage_mem m')).choose_spec]
  rfl

private lemma pulledBackAcrisRaw_toBmax_eq
    {L₀ : Type*} [AddCommGroup L₀] [Module ℤ_[p] L₀]
    (ρ₀ : Representation ℤ_[p] Γ L₀) (L : Submodule ℤ_[p] L₀)
    (hL_gal : ∀ (g : Γ) (x : L₀), x ∈ L → ρ₀ g x ∈ L)
    {ιL : Type*} [Fintype ιL] [DecidableEq ιL] (bL : Module.Basis ιL ℤ_[p] L)
    {M₀ : @Submodule ℤ_[p] (Dcris (p := p) (dualRep ρ₀)) _ _ (Dcris.moduleCoeff (p := p) (dualRep ρ₀))}
    {hM₀ : IsStronglyDivisible (p := p) (dualRep ρ₀) M₀}
    (lift₀ : AcrisIntegralLift (p := p) ρ₀ hM₀)
    {n : ℕ} (hpn : ∀ x : L₀, ((p : ℤ_[p]) ^ n) • x ∈ L)
    (K : StrictFLSubmodule hM₀.toFLModule hM₀.sat_p_zp n)
    (hK_dvd : ∀ (ℓ : L) (d : Dcris (p := p) (dualRep ρ₀)) (hd : d ∈ K.preimage),
      (p : Acris (p := p)) ^ n ∣
        evalAt (p := p) (Acris (p := p)) ℓ.1 (lift₀.toAcrisTensor ⟨d, K.preimage_le hd⟩))
    (m' : pulledBackLattice (p := p) ρ₀ L hL_gal hpn K) :
    TensorProduct.map (Acris.toBmax (p := p)).toLinearMap LinearMap.id
        (pulledBackAcrisRaw (p := p) ρ₀ L hL_gal bL lift₀ hpn K hK_dvd m') = m'.1.1 := by
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hmul : ((p : ℚ_[p]) ^ n) •
      TensorProduct.map (Acris.toBmax (p := p)).toLinearMap LinearMap.id
        (pulledBackAcrisRaw (p := p) ρ₀ L hL_gal bL lift₀ hpn K hK_dvd m') =
      ((p : ℚ_[p]) ^ n) • m'.1.1 := by
    have h1 : ((p : ℚ_[p]) ^ n) •
        TensorProduct.map (Acris.toBmax (p := p)).toLinearMap LinearMap.id
          (pulledBackAcrisRaw (p := p) ρ₀ L hL_gal bL lift₀ hpn K hK_dvd m') =
        TensorProduct.map (Acris.toBmax (p := p)).toLinearMap LinearMap.id
          (((p : ℤ_[p]) ^ n) • pulledBackAcrisRaw (p := p) ρ₀ L hL_gal bL lift₀ hpn K hK_dvd m') := by
      rw [map_smul, ← algebraMap_smul ℚ_[p] ((p : ℤ_[p]) ^ n), map_pow, map_natCast]
    rw [h1, p_pow_smul_pulledBackAcrisRaw,
      tensorProduct_map_id_comm (p := p) (Acris.toBmax (p := p)).toLinearMap L.subtype.dualMap,
      lift₀.toBmax_eq]
    have hspec := congrArg (fun d => (((p : ℚ_[p]) ^ n) • d).1) (pulledBackPreimage_spec m')
    rw [smul_smul, mul_inv_cancel₀ (pow_ne_zero n hp0), one_smul] at hspec
    exact hspec
  have hcancel := congrArg ((((p : ℚ_[p]) ^ n)⁻¹) • ·) hmul
  simpa [smul_smul, inv_mul_cancel₀ (pow_ne_zero n hp0)] using hcancel

private lemma pulledBackAcrisRaw_gal_inv
    {L₀ : Type*} [AddCommGroup L₀] [Module ℤ_[p] L₀]
    (ρ₀ : Representation ℤ_[p] Γ L₀) (L : Submodule ℤ_[p] L₀)
    (hL_gal : ∀ (g : Γ) (x : L₀), x ∈ L → ρ₀ g x ∈ L)
    {ιL : Type*} [Fintype ιL] [DecidableEq ιL] (bL : Module.Basis ιL ℤ_[p] L)
    {M₀ : @Submodule ℤ_[p] (Dcris (p := p) (dualRep ρ₀)) _ _ (Dcris.moduleCoeff (p := p) (dualRep ρ₀))}
    {hM₀ : IsStronglyDivisible (p := p) (dualRep ρ₀) M₀}
    (lift₀ : AcrisIntegralLift (p := p) ρ₀ hM₀)
    {n : ℕ} (hpn : ∀ x : L₀, ((p : ℤ_[p]) ^ n) • x ∈ L)
    (K : StrictFLSubmodule hM₀.toFLModule hM₀.sat_p_zp n)
    (hK_dvd : ∀ (ℓ : L) (d : Dcris (p := p) (dualRep ρ₀)) (hd : d ∈ K.preimage),
      (p : Acris (p := p)) ^ n ∣
        evalAt (p := p) (Acris (p := p)) ℓ.1 (lift₀.toAcrisTensor ⟨d, K.preimage_le hd⟩))
    (g : Γ) (m' : pulledBackLattice (p := p) ρ₀ L hL_gal hpn K) :
    tensorActionAcris (p := p) (toGp g) (dualRep (sublatticeRep ρ₀ L hL_gal) g)
        (pulledBackAcrisRaw (p := p) ρ₀ L hL_gal bL lift₀ hpn K hK_dvd m') =
      pulledBackAcrisRaw (p := p) ρ₀ L hL_gal bL lift₀ hpn K hK_dvd m' := by
  apply p_pow_smul_acrisTensor_inj (p := p) bL n
  rw [← LinearMap.map_smul, p_pow_smul_pulledBackAcrisRaw]
  have h1 := tensorProduct_map_intertwine (p := p) (Acris.galAct (p := p) (toGp g)).toLinearMap
    (dualRep ρ₀ g) (dualRep (sublatticeRep ρ₀ L hL_gal) g) L.subtype.dualMap
    (dualRep_dualMap_equivariant (ρ₁ := sublatticeRep ρ₀ L hL_gal) (ρ₂ := ρ₀)
      L.subtype (fun _ _ => rfl) g)
    (lift₀.toAcrisTensor ⟨pulledBackPreimage m', K.preimage_le (pulledBackPreimage_mem m')⟩)
  have h2 := lift₀.gal_inv g ⟨pulledBackPreimage m', K.preimage_le (pulledBackPreimage_mem m')⟩
  exact h1.trans (congrArg (TensorProduct.map (LinearMap.id : Acris (p := p) →ₗ[ℤ_[p]] Acris (p := p)) L.subtype.dualMap) h2)

private lemma pulledBackAcrisRaw_frob_compat
    {L₀ : Type*} [AddCommGroup L₀] [Module ℤ_[p] L₀]
    (ρ₀ : Representation ℤ_[p] Γ L₀) (L : Submodule ℤ_[p] L₀)
    (hL_gal : ∀ (g : Γ) (x : L₀), x ∈ L → ρ₀ g x ∈ L)
    {ιL : Type*} [Fintype ιL] [DecidableEq ιL] (bL : Module.Basis ιL ℤ_[p] L)
    {M₀ : @Submodule ℤ_[p] (Dcris (p := p) (dualRep ρ₀)) _ _ (Dcris.moduleCoeff (p := p) (dualRep ρ₀))}
    {hM₀ : IsStronglyDivisible (p := p) (dualRep ρ₀) M₀}
    (lift₀ : AcrisIntegralLift (p := p) ρ₀ hM₀)
    {n : ℕ} (hpn : ∀ x : L₀, ((p : ℤ_[p]) ^ n) • x ∈ L)
    (K : StrictFLSubmodule hM₀.toFLModule hM₀.sat_p_zp n)
    (hK_dvd : ∀ (ℓ : L) (d : Dcris (p := p) (dualRep ρ₀)) (hd : d ∈ K.preimage),
      (p : Acris (p := p)) ^ n ∣
        evalAt (p := p) (Acris (p := p)) ℓ.1 (lift₀.toAcrisTensor ⟨d, K.preimage_le hd⟩))
    (i : ℕ)
    (m' : (pulledBackLattice_isStronglyDivisible (p := p) ρ₀ L hL_gal hpn K).toFLModule.fil i) :
    frobTensorAcris (p := p)
        (pulledBackAcrisRaw (p := p) ρ₀ L hL_gal bL lift₀ hpn K hK_dvd m'.1) =
      ((p : ℤ_[p]) ^ i) •
        pulledBackAcrisRaw (p := p) ρ₀ L hL_gal bL lift₀ hpn K hK_dvd
          ((pulledBackLattice_isStronglyDivisible (p := p) ρ₀ L hL_gal hpn K).toFLModule.divFrob i m') := by
  apply p_pow_smul_acrisTensor_inj (p := p) bL n
  rw [← LinearMap.map_smul, smul_comm, p_pow_smul_pulledBackAcrisRaw, p_pow_smul_pulledBackAcrisRaw]
  have hpre_fil : pulledBackPreimage m'.1 ∈ Dcris.hodgeFil (p := p) (dualRep ρ₀) (i : ℤ) := by
    have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
    have h1 : ((p : ℚ_[p]) ^ n) • m'.1.1 ∈
        Dcris.hodgeFil (p := p) (dualRep (sublatticeRep ρ₀ L hL_gal)) (i : ℤ) :=
      Dcris.smul_Qp_mem_hodgeFil _ _ _ m'.2
    rw [← pulledBackPreimage_spec m'.1, smul_smul, mul_inv_cancel₀ (pow_ne_zero n hp0),
      one_smul] at h1
    exact (Dcris.sublatticeDualEquiv_mem_hodgeFil_iff ρ₀ L hL_gal n hpn (i : ℤ) _).mp h1
  have hpre_div : pulledBackPreimage
        ((pulledBackLattice_isStronglyDivisible (p := p) ρ₀ L hL_gal hpn K).toFLModule.divFrob i m') =
      ((p : ℚ_[p]) ^ i)⁻¹ • Dcris.frobQp (p := p) (dualRep ρ₀) (pulledBackPreimage m'.1) := by
    apply pulledBackPreimage_unique
    change (((p : ℚ_[p]) ^ n)⁻¹) •
        Dcris.sublatticeDualEquiv (p := p) ρ₀ L hL_gal n hpn
          (((p : ℚ_[p]) ^ i)⁻¹ • Dcris.frobQp (p := p) (dualRep ρ₀) (pulledBackPreimage m'.1)) =
      ((p : ℚ_[p]) ^ i)⁻¹ •
        Dcris.frobQp (p := p) (dualRep (sublatticeRep ρ₀ L hL_gal)) m'.1.1
    rw [map_smul, Dcris.sublatticeDualEquiv_comm_frobQp, ← pulledBackPreimage_spec m'.1,
      map_smul, smul_comm]
  have hstep1 := tensorProduct_map_id_comm (p := p) (Acris.frob (p := p)).toLinearMap L.subtype.dualMap
    (lift₀.toAcrisTensor ⟨pulledBackPreimage m'.1, K.preimage_le (pulledBackPreimage_mem m'.1)⟩)
  have hstep2 := lift₀.frob_compat i
    ⟨⟨pulledBackPreimage m'.1, K.preimage_le (pulledBackPreimage_mem m'.1)⟩, hpre_fil⟩
  exact hstep1.trans
    ((congrArg (TensorProduct.map (LinearMap.id : Acris (p := p) →ₗ[ℤ_[p]] Acris (p := p)) L.subtype.dualMap)
      hstep2).trans
      ((LinearMap.map_smul _ ((p : ℤ_[p]) ^ i) _).trans
        (congrArg (((p : ℤ_[p]) ^ i) • ·)
          (congrArg (TensorProduct.map (LinearMap.id : Acris (p := p) →ₗ[ℤ_[p]] Acris (p := p)) L.subtype.dualMap)
            (congrArg lift₀.toAcrisTensor (Subtype.ext hpre_div.symm))))))

set_option maxHeartbeats 400000 in
/-- **Explicit Construction of `AcrisIntegralLift` on `M(L) = p^{-n} • D_cris(ι^∨)(π_n⁻¹(K))`**
(Fontaine–Laffaille Theorem 8.4):
constructs `M(L) →ₗ[ℤ_[p]] A_cris ⊗ L^∨` directly from `lift₀` on `M₀` by dividing each dual-basis
coordinate by `p^n` using `Acris.p_pow_regular n` — no lift is assumed. -/
def pulledBackAcrisIntegralLift
    {L₀ : Type*} [AddCommGroup L₀] [Module ℤ_[p] L₀]
    (ρ₀ : Representation ℤ_[p] Γ L₀) (L : Submodule ℤ_[p] L₀)
    (hL_gal : ∀ (g : Γ) (x : L₀), x ∈ L → ρ₀ g x ∈ L)
    {ιL : Type*} [Fintype ιL] [DecidableEq ιL] (bL : Module.Basis ιL ℤ_[p] L)
    {M₀ : @Submodule ℤ_[p] (Dcris (p := p) (dualRep ρ₀)) _ _ (Dcris.moduleCoeff (p := p) (dualRep ρ₀))}
    {hM₀ : IsStronglyDivisible (p := p) (dualRep ρ₀) M₀}
    (lift₀ : AcrisIntegralLift (p := p) ρ₀ hM₀)
    {n : ℕ} (hpn : ∀ x : L₀, ((p : ℤ_[p]) ^ n) • x ∈ L)
    (K : StrictFLSubmodule hM₀.toFLModule hM₀.sat_p_zp n)
    (hK_dvd : ∀ (ℓ : L) (d : Dcris (p := p) (dualRep ρ₀)) (hd : d ∈ K.preimage),
      (p : Acris (p := p)) ^ n ∣
        evalAt (p := p) (Acris (p := p)) ℓ.1 (lift₀.toAcrisTensor ⟨d, K.preimage_le hd⟩)) :
    AcrisIntegralLift (p := p) (sublatticeRep ρ₀ L hL_gal)
      (pulledBackLattice_isStronglyDivisible (p := p) ρ₀ L hL_gal hpn K) where
  toAcrisTensor :=
    { toFun := pulledBackAcrisRaw (p := p) ρ₀ L hL_gal bL lift₀ hpn K hK_dvd
      map_add' := fun m₁ m₂ => by
        apply p_pow_smul_acrisTensor_inj (p := p) bL n
        rw [smul_add, p_pow_smul_pulledBackAcrisRaw, p_pow_smul_pulledBackAcrisRaw,
          p_pow_smul_pulledBackAcrisRaw]
        have hpre : pulledBackPreimage (m₁ + m₂) = pulledBackPreimage m₁ + pulledBackPreimage m₂ :=
          pulledBackPreimage_unique (m₁ + m₂) _ (by
            rw [map_add, smul_add, pulledBackPreimage_spec, pulledBackPreimage_spec]; rfl)
        let x₁ : (hM₀.toFLModule).Carrier :=
          ⟨pulledBackPreimage m₁, K.preimage_le (pulledBackPreimage_mem m₁)⟩
        let x₂ : (hM₀.toFLModule).Carrier :=
          ⟨pulledBackPreimage m₂, K.preimage_le (pulledBackPreimage_mem m₂)⟩
        let x₁₂ : (hM₀.toFLModule).Carrier :=
          ⟨pulledBackPreimage (m₁ + m₂), K.preimage_le (pulledBackPreimage_mem (m₁ + m₂))⟩
        have hx : x₁₂ = (hM₀.toFLModule).addCommGroup.add x₁ x₂ := Subtype.ext hpre
        let f := TensorProduct.map (LinearMap.id : Acris (p := p) →ₗ[ℤ_[p]] Acris (p := p)) L.subtype.dualMap
        exact (congrArg f (congrArg lift₀.toAcrisTensor hx)).trans
          ((congrArg f (lift₀.toAcrisTensor.map_add x₁ x₂)).trans (f.map_add _ _))
      map_smul' := fun c m' => by
        apply p_pow_smul_acrisTensor_inj (p := p) bL n
        rw [smul_comm, p_pow_smul_pulledBackAcrisRaw, p_pow_smul_pulledBackAcrisRaw]
        have hpre : pulledBackPreimage (c • m') =
            Dcris.coeffAction (p := p) (dualRep ρ₀) c (pulledBackPreimage m') :=
          pulledBackPreimage_unique (c • m') _ (by
            have h1 := Dcris.coeffAction_algebraMap_zp (R := ℤ_[p]) (dualRep ρ₀) c (pulledBackPreimage m')
            have h2 := Dcris.coeffAction_algebraMap_zp (R := ℤ_[p]) (dualRep (sublatticeRep ρ₀ L hL_gal)) c m'.1
            simp only [Algebra.algebraMap_self, RingHom.id_apply] at h1 h2
            rw [h1, map_smul, smul_comm, pulledBackPreimage_spec, ← h2]
            rfl)
        let x : (hM₀.toFLModule).Carrier :=
          ⟨pulledBackPreimage m', K.preimage_le (pulledBackPreimage_mem m')⟩
        let cx : (hM₀.toFLModule).Carrier :=
          ⟨pulledBackPreimage (c • m'), K.preimage_le (pulledBackPreimage_mem (c • m'))⟩
        have hx : cx = (hM₀.toFLModule).module.smul c x := Subtype.ext hpre
        let f := TensorProduct.map (LinearMap.id : Acris (p := p) →ₗ[ℤ_[p]] Acris (p := p)) L.subtype.dualMap
        exact (congrArg f (congrArg lift₀.toAcrisTensor hx)).trans
          ((congrArg f (lift₀.toAcrisTensor.map_smul c x)).trans (f.map_smul c _)) }
  toBmax_eq := pulledBackAcrisRaw_toBmax_eq (p := p) ρ₀ L hL_gal bL lift₀ hpn K hK_dvd
  gal_inv := pulledBackAcrisRaw_gal_inv (p := p) ρ₀ L hL_gal bL lift₀ hpn K hK_dvd
  frob_compat := pulledBackAcrisRaw_frob_compat (p := p) ρ₀ L hL_gal bL lift₀ hpn K hK_dvd

/-- Key `p^n`-scaling identity for `pulledBackAcrisIntegralLift`. -/
lemma p_pow_smul_pulledBackAcrisIntegralLift
    {L₀ : Type*} [AddCommGroup L₀] [Module ℤ_[p] L₀]
    (ρ₀ : Representation ℤ_[p] Γ L₀) (L : Submodule ℤ_[p] L₀)
    (hL_gal : ∀ (g : Γ) (x : L₀), x ∈ L → ρ₀ g x ∈ L)
    {ιL : Type*} [Fintype ιL] [DecidableEq ιL] (bL : Module.Basis ιL ℤ_[p] L)
    {M₀ : @Submodule ℤ_[p] (Dcris (p := p) (dualRep ρ₀)) _ _ (Dcris.moduleCoeff (p := p) (dualRep ρ₀))}
    {hM₀ : IsStronglyDivisible (p := p) (dualRep ρ₀) M₀}
    (lift₀ : AcrisIntegralLift (p := p) ρ₀ hM₀)
    {n : ℕ} (hpn : ∀ x : L₀, ((p : ℤ_[p]) ^ n) • x ∈ L)
    (K : StrictFLSubmodule hM₀.toFLModule hM₀.sat_p_zp n)
    (hK_dvd : ∀ (ℓ : L) (d : Dcris (p := p) (dualRep ρ₀)) (hd : d ∈ K.preimage),
      (p : Acris (p := p)) ^ n ∣
        evalAt (p := p) (Acris (p := p)) ℓ.1 (lift₀.toAcrisTensor ⟨d, K.preimage_le hd⟩))
    (m' : pulledBackLattice (p := p) ρ₀ L hL_gal hpn K)
    (d : Dcris (p := p) (dualRep ρ₀)) (hdM : d ∈ M₀)
    (hd_eq : (((p : ℚ_[p]) ^ n)⁻¹) • Dcris.sublatticeDualEquiv (p := p) ρ₀ L hL_gal n hpn d = m'.1) :
    ((p : ℤ_[p]) ^ n) •
        (pulledBackAcrisIntegralLift (p := p) ρ₀ L hL_gal bL lift₀ hpn K hK_dvd).toAcrisTensor m' =
      TensorProduct.map (LinearMap.id : Acris (p := p) →ₗ[ℤ_[p]] Acris (p := p)) L.subtype.dualMap
        (lift₀.toAcrisTensor ⟨d, hdM⟩) := by
  have hpre : pulledBackPreimage m' = d := pulledBackPreimage_unique m' d hd_eq
  rw [eq_sum_evalAt_tmul_dualBasis (p := p) (Acris (p := p)) bL
    (TensorProduct.map LinearMap.id L.subtype.dualMap (lift₀.toAcrisTensor ⟨d, hdM⟩))]
  change ((p : ℤ_[p]) ^ n) •
      (∑ i : ιL,
        ((hK_dvd (bL i) (pulledBackPreimage m') (pulledBackPreimage_mem m')).choose) ⊗ₜ[ℤ_[p]]
          bL.dualBasis i) = _
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [TensorProduct.smul_tmul', evalAt_map_dual]
  congr 1
  rw [Algebra.smul_def, map_pow, map_natCast,
    ← (hK_dvd (bL i) (pulledBackPreimage m') (pulledBackPreimage_mem m')).choose_spec]
  have hsub : (⟨pulledBackPreimage m', K.preimage_le (pulledBackPreimage_mem m')⟩ :
        (hM₀.toFLModule).Carrier) = ⟨d, hdM⟩ := Subtype.ext hpre
  rw [hsub]
  rfl

/-- Canonical `FLModule.Hom` inclusion `M₀ ↪ M(L)` sending `m₀ ↦ D_cris(ι^∨)(m₀) = p^{-n} • D_cris(ι^∨)(p^n • m₀)`. -/
def pulledBackInclusionHom
    {L₀ : Type*} [AddCommGroup L₀] [Module ℤ_[p] L₀]
    (ρ₀ : Representation ℤ_[p] Γ L₀) (L : Submodule ℤ_[p] L₀)
    (hL_gal : ∀ (g : Γ) (x : L₀), x ∈ L → ρ₀ g x ∈ L)
    {M₀ : @Submodule ℤ_[p] (Dcris (p := p) (dualRep ρ₀)) _ _ (Dcris.moduleCoeff (p := p) (dualRep ρ₀))}
    {hM₀ : IsStronglyDivisible (p := p) (dualRep ρ₀) M₀}
    {n : ℕ} (hpn : ∀ x : L₀, ((p : ℤ_[p]) ^ n) • x ∈ L)
    (K : StrictFLSubmodule hM₀.toFLModule hM₀.sat_p_zp n) :
    FLModule.Hom hM₀.toFLModule
      (pulledBackLattice_isStronglyDivisible (p := p) ρ₀ L hL_gal hpn K).toFLModule := by
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hmem : ∀ m₀ : M₀, Dcris.sublatticeDualEquiv (p := p) ρ₀ L hL_gal n hpn m₀.1 ∈
      pulledBackLattice (p := p) ρ₀ L hL_gal hpn K := fun m₀ => by
    refine ⟨((p : ℤ_[p]) ^ n) • m₀.1, K.p_pow_smul_mem_preimage m₀.2, ?_⟩
    rw [← algebraMap_smul ℚ_[p] ((p : ℤ_[p]) ^ n), map_smul, smul_smul, map_pow, map_natCast,
      inv_mul_cancel₀ (pow_ne_zero n hp0), one_smul]
  exact
    { toLinearMap :=
        { toFun := fun m₀ => ⟨Dcris.sublatticeDualEquiv (p := p) ρ₀ L hL_gal n hpn m₀.1, hmem m₀⟩
          map_add' := fun m₁ m₂ => Subtype.ext (map_add _ m₁.1 m₂.1)
          map_smul' := fun c m₀ => Subtype.ext (by
            change Dcris.sublatticeDualEquiv (p := p) ρ₀ L hL_gal n hpn
                (Dcris.coeffAction (p := p) (dualRep ρ₀) c m₀.1) =
              Dcris.coeffAction (p := p) (dualRep (sublatticeRep ρ₀ L hL_gal)) c
                (Dcris.sublatticeDualEquiv (p := p) ρ₀ L hL_gal n hpn m₀.1)
            have h1 := Dcris.coeffAction_algebraMap_zp (R := ℤ_[p]) (dualRep ρ₀) c m₀.1
            have h2 := Dcris.coeffAction_algebraMap_zp (R := ℤ_[p]) (dualRep (sublatticeRep ρ₀ L hL_gal)) c
              (Dcris.sublatticeDualEquiv (p := p) ρ₀ L hL_gal n hpn m₀.1)
            simp only [Algebra.algebraMap_self, RingHom.id_apply] at h1 h2
            rw [h1, h2, map_smul]) }
      map_fil := fun i => by
        rintro _ ⟨m₀, hm₀, rfl⟩
        exact (Dcris.sublatticeDualEquiv_mem_hodgeFil_iff ρ₀ L hL_gal n hpn (i : ℤ) m₀.1).mpr hm₀
      comm_divFrob := fun i m₀ => Subtype.ext (by
        change Dcris.sublatticeDualEquiv (p := p) ρ₀ L hL_gal n hpn
            (((p : ℚ_[p]) ^ i)⁻¹ • Dcris.frobQp (p := p) (dualRep ρ₀) m₀.1.1) =
          ((p : ℚ_[p]) ^ i)⁻¹ •
            Dcris.frobQp (p := p) (dualRep (sublatticeRep ρ₀ L hL_gal))
              (Dcris.sublatticeDualEquiv (p := p) ρ₀ L hL_gal n hpn m₀.1.1)
        rw [map_smul, Dcris.sublatticeDualEquiv_comm_frobQp]) }

set_option maxHeartbeats 400000 in
/-- **Fontaine–Laffaille Theorem 8.4 + GHLS §2.3 — Prescribed Integral Lattice Realization**:
if `M₀ ⊂ D_cris(L₀^∨)` realizes `L₀` (`lift₀.evalL` is bijective) and `K ⊆ M₀ / p^n M₀` is the
strict FL-submodule corresponding to the quotient `L₀ / L` (for `p^n • L₀ ≤ L ≤ L₀`), then
the explicitly constructed `pulledBackAcrisIntegralLift` on `M(L) = p^{-n} D_cris(ι^∨)(π_n⁻¹(K))`
induces a `Γ`-equivariant bijection
`eval_L : L ≃ₗ[ℤ_[p]] T_cris^*(M(L), A_cris)`. -/
theorem pulledBackAcrisIntegralLift_evalL_bijective
    {L₀ : Type*} [AddCommGroup L₀] [Module ℤ_[p] L₀]
    (ρ₀ : Representation ℤ_[p] Γ L₀) (L : Submodule ℤ_[p] L₀)
    (hL_gal : ∀ (g : Γ) (x : L₀), x ∈ L → ρ₀ g x ∈ L)
    {ιL : Type*} [Fintype ιL] [DecidableEq ιL] (bL : Module.Basis ιL ℤ_[p] L)
    {M₀ : @Submodule ℤ_[p] (Dcris (p := p) (dualRep ρ₀)) _ _ (Dcris.moduleCoeff (p := p) (dualRep ρ₀))}
    {hM₀ : IsStronglyDivisible (p := p) (dualRep ρ₀) M₀}
    (lift₀ : AcrisIntegralLift (p := p) ρ₀ hM₀)
    {n : ℕ} (hpn : ∀ x : L₀, ((p : ℤ_[p]) ^ n) • x ∈ L)
    (K : StrictFLSubmodule hM₀.toFLModule hM₀.sat_p_zp n)
    (hK_corr : ∀ ℓ : L₀, ℓ ∈ L ↔
      ∀ (d : Dcris (p := p) (dualRep ρ₀)) (hd : d ∈ K.preimage),
        (p : Acris (p := p)) ^ n ∣
          evalAt (p := p) (Acris (p := p)) ℓ (lift₀.toAcrisTensor ⟨d, K.preimage_le hd⟩))
    (hbij₀ : Function.Bijective lift₀.evalL) :
    Function.Bijective
      (pulledBackAcrisIntegralLift (p := p) ρ₀ L hL_gal bL lift₀ hpn K
        (fun ℓ d hd => (hK_corr ℓ.1).mp ℓ.2 d hd)).evalL := by
  let hK_dvd := fun (ℓ : L) (d : Dcris (p := p) (dualRep ρ₀)) (hd : d ∈ K.preimage) =>
    (hK_corr ℓ.1).mp ℓ.2 d hd
  let liftL := pulledBackAcrisIntegralLift (p := p) ρ₀ L hL_gal bL lift₀ hpn K hK_dvd
  let j := pulledBackInclusionHom (p := p) ρ₀ L hL_gal hpn K
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  -- Compatibility `liftL (j m₀) = (id ⊗ L.subtype.dualMap) (lift₀ m₀)`.
  have hcompat : ∀ m₀ : M₀,
      liftL.toAcrisTensor (j.toLinearMap m₀) =
        TensorProduct.map (LinearMap.id : Acris (p := p) →ₗ[ℤ_[p]] Acris (p := p)) L.subtype.dualMap
          (lift₀.toAcrisTensor m₀) := by
    intro m₀
    apply p_pow_smul_acrisTensor_inj (p := p) bL n
    have hpm : ((p : ℤ_[p]) ^ n) • m₀.1 ∈ M₀ := by
      rw [← Dcris.coeffAction_zp_eq_smul]
      exact Submodule.smul_mem M₀ ((p : ℤ_[p]) ^ n) m₀.2
    have hspec : (((p : ℚ_[p]) ^ n)⁻¹) •
        Dcris.sublatticeDualEquiv (p := p) ρ₀ L hL_gal n hpn (((p : ℤ_[p]) ^ n) • m₀.1) =
        (j.toLinearMap m₀).1 := by
      rw [← algebraMap_smul ℚ_[p] ((p : ℤ_[p]) ^ n), map_smul, smul_smul, map_pow, map_natCast,
        inv_mul_cancel₀ (pow_ne_zero n hp0), one_smul]
      rfl
    rw [p_pow_smul_pulledBackAcrisIntegralLift ρ₀ L hL_gal bL lift₀ hpn K hK_dvd
      (j.toLinearMap m₀) (((p : ℤ_[p]) ^ n) • m₀.1) hpm hspec, ← map_smul, ← map_smul]
    congr 2
    exact Subtype.ext (Dcris.coeffAction_zp_eq_smul (dualRep ρ₀) _ m₀.1).symm
  -- Naturality: `TcrisHom.map j (liftL.evalL ℓ) = lift₀.evalL ℓ.1`.
  have hnat : ∀ ℓ : L,
      TcrisHom.map ((AcrisPeriodTarget (p := p)).compGroupHom (toGp (Γ := Γ))) j (liftL.evalL ℓ) =
        lift₀.evalL ℓ.1 :=
    fun ℓ => AcrisIntegralLift.evalL_natural liftL lift₀ L.subtype j hcompat ℓ
  -- Key relation: for any `m' ∈ M(L)` with preimage `d ∈ K.preimage`, `j ⟨d, _⟩ = p^n • m'`.
  have hj_eq_smul : ∀ (m' : pulledBackLattice (p := p) ρ₀ L hL_gal hpn K),
      j.toLinearMap ⟨pulledBackPreimage m', K.preimage_le (pulledBackPreimage_mem m')⟩ =
        ((p : ℤ_[p]) ^ n) • m' := by
    intro m'
    apply Subtype.ext
    change Dcris.sublatticeDualEquiv (p := p) ρ₀ L hL_gal n hpn (pulledBackPreimage m') =
      Dcris.coeffAction (p := p) (dualRep (sublatticeRep ρ₀ L hL_gal)) ((p : ℤ_[p]) ^ n) m'.1
    have hc := Dcris.coeffAction_algebraMap_zp (R := ℤ_[p])
      (dualRep (sublatticeRep ρ₀ L hL_gal)) ((p : ℤ_[p]) ^ n) m'.1
    simp only [Algebra.algebraMap_self, RingHom.id_apply] at hc
    rw [hc, map_pow, map_natCast,
      ← pulledBackPreimage_spec m', smul_smul, mul_inv_cancel₀ (pow_ne_zero n hp0), one_smul]
  constructor
  · -- Injectivity: follows immediately from `hnat` and injectivity of `lift₀.evalL`.
    intro ℓ₁ ℓ₂ h
    apply Subtype.ext
    apply hbij₀.1
    rw [← hnat ℓ₁, ← hnat ℓ₂, h]
  · -- Surjectivity: map `f` via `j` to `T_cris^*(M₀)`, pull back to `ℓ₀ ∈ L₀`, show `ℓ₀ ∈ L`.
    intro f
    obtain ⟨ℓ₀, hℓ₀⟩ := hbij₀.2
      (TcrisHom.map ((AcrisPeriodTarget (p := p)).compGroupHom (toGp (Γ := Γ))) j f)
    have hℓ₀_mem : ℓ₀ ∈ L := by
      rw [hK_corr ℓ₀]
      intro d hd
      set m' : pulledBackLattice (p := p) ρ₀ L hL_gal hpn K :=
        ⟨(((p : ℚ_[p]) ^ n)⁻¹) • Dcris.sublatticeDualEquiv (p := p) ρ₀ L hL_gal n hpn d,
          ⟨d, hd, rfl⟩⟩
      have hpre : pulledBackPreimage m' = d := pulledBackPreimage_unique m' d rfl
      have hjm : j.toLinearMap ⟨d, K.preimage_le hd⟩ = ((p : ℤ_[p]) ^ n) • m' := by
        have h1 := hj_eq_smul m'
        have hsub : (⟨pulledBackPreimage m', K.preimage_le (pulledBackPreimage_mem m')⟩ :
              (hM₀.toFLModule).Carrier) = ⟨d, K.preimage_le hd⟩ := Subtype.ext hpre
        rwa [hsub] at h1
      refine ⟨asAcrisP (f.toLinearMap m'), ?_⟩
      have heval := congrArg (fun g => asAcrisP (g.toLinearMap ⟨d, K.preimage_le hd⟩)) hℓ₀
      change evalAt (p := p) (Acris (p := p)) ℓ₀ (lift₀.toAcrisTensor ⟨d, K.preimage_le hd⟩) =
        asAcrisP (f.toLinearMap (j.toLinearMap ⟨d, K.preimage_le hd⟩)) at heval
      rw [heval, hjm]
      have hsm : asAcrisP (f.toLinearMap (((p : ℤ_[p]) ^ n) • m')) =
          ((p : ℤ_[p]) ^ n) • asAcrisP (f.toLinearMap m') :=
        LinearMap.map_smul f.toLinearMap ((p : ℤ_[p]) ^ n) m'
      rw [hsm, Algebra.smul_def, map_pow, map_natCast]
    refine ⟨⟨ℓ₀, hℓ₀_mem⟩, TcrisHom.ext fun m' => ?_⟩
    apply Acris.p_pow_regular (p := p) n
    have hsm1 : (p : Acris (p := p)) ^ n * asAcrisP ((liftL.evalL ⟨ℓ₀, hℓ₀_mem⟩).toLinearMap m') =
        asAcrisP ((liftL.evalL ⟨ℓ₀, hℓ₀_mem⟩).toLinearMap (((p : ℤ_[p]) ^ n) • m')) := by
      have h := LinearMap.map_smul (liftL.evalL ⟨ℓ₀, hℓ₀_mem⟩).toLinearMap ((p : ℤ_[p]) ^ n) m'
      rw [h]
      change (p : Acris (p := p)) ^ n * asAcrisP ((liftL.evalL ⟨ℓ₀, hℓ₀_mem⟩).toLinearMap m') =
        ((p : ℤ_[p]) ^ n) • asAcrisP ((liftL.evalL ⟨ℓ₀, hℓ₀_mem⟩).toLinearMap m')
      rw [Algebra.smul_def, map_pow, map_natCast]
    have hsm2 : (p : Acris (p := p)) ^ n * asAcrisP (f.toLinearMap m') =
        asAcrisP (f.toLinearMap (((p : ℤ_[p]) ^ n) • m')) := by
      have h := LinearMap.map_smul f.toLinearMap ((p : ℤ_[p]) ^ n) m'
      rw [h]
      change (p : Acris (p := p)) ^ n * asAcrisP (f.toLinearMap m') =
        ((p : ℤ_[p]) ^ n) • asAcrisP (f.toLinearMap m')
      rw [Algebra.smul_def, map_pow, map_natCast]
    change (p : Acris (p := p)) ^ n * asAcrisP ((liftL.evalL ⟨ℓ₀, hℓ₀_mem⟩).toLinearMap m') =
      (p : Acris (p := p)) ^ n * asAcrisP (f.toLinearMap m')
    rw [hsm1, hsm2, ← hj_eq_smul m']
    have hnat_m := congrArg (fun g => asAcrisP (g.toLinearMap
        ⟨pulledBackPreimage m', K.preimage_le (pulledBackPreimage_mem m')⟩)) (hnat ⟨ℓ₀, hℓ₀_mem⟩)
    have hℓ₀_m := congrArg (fun g => asAcrisP (g.toLinearMap
        ⟨pulledBackPreimage m', K.preimage_le (pulledBackPreimage_mem m')⟩)) hℓ₀
    exact hnat_m.trans hℓ₀_m

/-- **Mod-`p^m` Prescribed Lattice Realization for all `m : ℕ`**:
if `M(L)` admits a rank-1 dévissage, then `eval_{L, m} : L / p^m L → T_cris^*(M(L) / p^m, A_cris / p^m)`
is a `Γ`-equivariant bijection for every `m : ℕ`. -/
theorem pulledBackAcrisIntegralLift_evalLMod_bijective
    {L₀ : Type*} [AddCommGroup L₀] [Module ℤ_[p] L₀]
    (ρ₀ : Representation ℤ_[p] Γ L₀) (L : Submodule ℤ_[p] L₀)
    (hL_gal : ∀ (g : Γ) (x : L₀), x ∈ L → ρ₀ g x ∈ L)
    {ιL : Type*} [Fintype ιL] [DecidableEq ιL] (bL : Module.Basis ιL ℤ_[p] L)
    {M₀ : @Submodule ℤ_[p] (Dcris (p := p) (dualRep ρ₀)) _ _ (Dcris.moduleCoeff (p := p) (dualRep ρ₀))}
    {hM₀ : IsStronglyDivisible (p := p) (dualRep ρ₀) M₀}
    (lift₀ : AcrisIntegralLift (p := p) ρ₀ hM₀)
    {n : ℕ} (hpn : ∀ x : L₀, ((p : ℤ_[p]) ^ n) • x ∈ L)
    (K : StrictFLSubmodule hM₀.toFLModule hM₀.sat_p_zp n)
    (hK_corr : ∀ ℓ : L₀, ℓ ∈ L ↔
      ∀ (d : Dcris (p := p) (dualRep ρ₀)) (hd : d ∈ K.preimage),
        (p : Acris (p := p)) ^ n ∣
          evalAt (p := p) (Acris (p := p)) ℓ (lift₀.toAcrisTensor ⟨d, K.preimage_le hd⟩))
    (hbij₀ : Function.Bijective lift₀.evalL)
    (hdev : FLModule.HasRankOneDevissage
      (pulledBackLattice_isStronglyDivisible (p := p) ρ₀ L hL_gal hpn K).toFLModule)
    (m : ℕ) :
    Function.Bijective
      ((pulledBackAcrisIntegralLift (p := p) ρ₀ L hL_gal bL lift₀ hpn K
        (fun ℓ d hd => (hK_corr ℓ.1).mp ℓ.2 d hd)).evalLMod m) :=
  AcrisIntegralLift.evalLMod_bijective_of_evalL_bijective
    (pulledBackAcrisIntegralLift (p := p) ρ₀ L hL_gal bL lift₀ hpn K
      (fun ℓ d hd => (hK_corr ℓ.1).mp ℓ.2 d hd))
    hdev
    (pulledBackAcrisIntegralLift_evalL_bijective ρ₀ L hL_gal bL lift₀ hpn K hK_corr hbij₀) m

/-- **Saturation of `M(L)`**:
for any compatible `B_cris`-comparison isomorphism `eComp : B_cris ⊗ M(L) ≃ B_cris ⊗ L^∨`,
`compToBcrisLattice bL eComp` lands inside `1 ⊗ L ⊂ B_cris ⊗ L`. -/
theorem pulledBackAcrisIntegralLift_saturated
    {L₀ : Type*} [AddCommGroup L₀] [Module ℤ_[p] L₀]
    (ρ₀ : Representation ℤ_[p] Γ L₀) (L : Submodule ℤ_[p] L₀)
    (hL_gal : ∀ (g : Γ) (x : L₀), x ∈ L → ρ₀ g x ∈ L)
    {ιL : Type*} [Fintype ιL] [DecidableEq ιL] (bL : Module.Basis ιL ℤ_[p] L)
    {M₀ : @Submodule ℤ_[p] (Dcris (p := p) (dualRep ρ₀)) _ _ (Dcris.moduleCoeff (p := p) (dualRep ρ₀))}
    {hM₀ : IsStronglyDivisible (p := p) (dualRep ρ₀) M₀}
    (lift₀ : AcrisIntegralLift (p := p) ρ₀ hM₀)
    {n : ℕ} (hpn : ∀ x : L₀, ((p : ℤ_[p]) ^ n) • x ∈ L)
    (K : StrictFLSubmodule hM₀.toFLModule hM₀.sat_p_zp n)
    (hK_corr : ∀ ℓ : L₀, ℓ ∈ L ↔
      ∀ (d : Dcris (p := p) (dualRep ρ₀)) (hd : d ∈ K.preimage),
        (p : Acris (p := p)) ^ n ∣
          evalAt (p := p) (Acris (p := p)) ℓ (lift₀.toAcrisTensor ⟨d, K.preimage_le hd⟩))
    (hbij₀ : Function.Bijective lift₀.evalL)
    (eComp : (Bcris (p := p) ⊗[ℤ_[p]]
        (pulledBackLattice_isStronglyDivisible (p := p) ρ₀ L hL_gal hpn K).toFLModule.Carrier) ≃ₗ[Bcris (p := p)]
      (Bcris (p := p) ⊗[ℤ_[p]] Module.Dual ℤ_[p] L))
    (heComp : ∀ m' : pulledBackLattice (p := p) ρ₀ L hL_gal hpn K,
      eComp ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] m') =
        TensorProduct.map
          (IsScalarTower.toAlgHom ℤ_[p] (Acris (p := p)) (Bcris (p := p))).toLinearMap
          LinearMap.id
          ((pulledBackAcrisIntegralLift (p := p) ρ₀ L hL_gal bL lift₀ hpn K
            (fun ℓ d hd => (hK_corr ℓ.1).mp ℓ.2 d hd)).toAcrisTensor m'))
    (f : TcrisHom (pulledBackLattice_isStronglyDivisible (p := p) ρ₀ L hL_gal hpn K).toFLModule
      ((AcrisPeriodTarget (p := p)).compGroupHom (toGp (Γ := Γ)))) :
    ∃ ℓ : L,
      (pulledBackLattice_isStronglyDivisible (p := p) ρ₀ L hL_gal hpn K).compToBcrisLattice bL eComp f =
        (1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] ℓ :=
  ((pulledBackAcrisIntegralLift (p := p) ρ₀ L hL_gal bL lift₀ hpn K
      (fun ℓ d hd => (hK_corr ℓ.1).mp ℓ.2 d hd)).evalL_bijective_iff_range_compToBcrisLattice bL
      eComp heComp
      ((pulledBackLattice_isStronglyDivisible (p := p) ρ₀ L hL_gal hpn K).compToBcrisLattice_injective
        bL eComp)).mp
    (pulledBackAcrisIntegralLift_evalL_bijective ρ₀ L hL_gal bL lift₀ hpn K hK_corr hbij₀) f

end PulledBackAcrisLift

/-! ============================================================================================
## Section 4: Extension Class Recovery (Strict Equivalence of Yoneda Extensions)
============================================================================================ -/

section ExtensionClassRecovery

variable {p : ℕ} [hp : ThePrime p] {Γ : Type*} [Group Γ] [OverGp Γ p]

/-- **Extension Class Recovery (Integral)**:
for a `Γ`-equivariant short exact sequence of prescribed lattices `0 → L₁ —ι→ L —π→ L₂ → 0`
realized by a strict short exact sequence of strongly divisible lattices `0 → M₂ → M → M₁ → 0`,
the realization maps `eval_{L₁}`, `eval_L`, `eval_{L₂}` form a `Γ`-equivariant isomorphism of
short exact sequences (hence recover the exact Yoneda extension class in `Ext¹_{ℤ_[p][Γ]}(L₂, L₁)`). -/
theorem AcrisIntegralLift.evalL_recovers_extension_class.{u}
    {L₁ L L₂ : Type u} [AddCommGroup L₁] [Module ℤ_[p] L₁]
    [AddCommGroup L] [Module ℤ_[p] L] [AddCommGroup L₂] [Module ℤ_[p] L₂]
    {ρ₁ : Representation ℤ_[p] Γ L₁} {ρ : Representation ℤ_[p] Γ L}
    {ρ₂ : Representation ℤ_[p] Γ L₂}
    (ι : L₁ →ₗ[ℤ_[p]] L) (π : L →ₗ[ℤ_[p]] L₂)
    (hι : Function.Injective ι) (hπ : Function.Surjective π)
    (hex : LinearMap.range ι = LinearMap.ker π)
    {M₁ : @Submodule ℤ_[p] (Dcris (p := p) (dualRep ρ₁)) _ _ (Dcris.moduleCoeff (p := p) (dualRep ρ₁))}
    {M : @Submodule ℤ_[p] (Dcris (p := p) (dualRep ρ)) _ _ (Dcris.moduleCoeff (p := p) (dualRep ρ))}
    {M₂ : @Submodule ℤ_[p] (Dcris (p := p) (dualRep ρ₂)) _ _ (Dcris.moduleCoeff (p := p) (dualRep ρ₂))}
    {hM₁ : IsStronglyDivisible (p := p) (dualRep ρ₁) M₁}
    {hM : IsStronglyDivisible (p := p) (dualRep ρ) M}
    {hM₂ : IsStronglyDivisible (p := p) (dualRep ρ₂) M₂}
    (lift₁ : AcrisIntegralLift (p := p) ρ₁ hM₁)
    (lift : AcrisIntegralLift (p := p) ρ hM)
    (lift₂ : AcrisIntegralLift (p := p) ρ₂ hM₂)
    (S : FLModule.StrictShortExact hM₂.toFLModule hM.toFLModule hM₁.toFLModule)
    (hdev₁ : FLModule.HasRankOneDevissage hM₁.toFLModule)
    (hcompat_ι : ∀ m : M,
      lift₁.toAcrisTensor (S.π.toLinearMap m) =
        TensorProduct.map (LinearMap.id : Acris (p := p) →ₗ[ℤ_[p]] Acris (p := p)) ι.dualMap
          (lift.toAcrisTensor m))
    (hcompat_π : ∀ m₂ : M₂,
      lift.toAcrisTensor (S.ι.toLinearMap m₂) =
        TensorProduct.map (LinearMap.id : Acris (p := p) →ₗ[ℤ_[p]] Acris (p := p)) π.dualMap
          (lift₂.toAcrisTensor m₂))
    (hbij₁ : Function.Bijective lift₁.evalL)
    (hbij₂ : Function.Bijective lift₂.evalL) :
    Function.Bijective lift.evalL ∧
      (∀ (g : Γ) (ℓ : L), lift.evalL (ρ g ℓ) =
        TcrisHom.galAction hM.toFLModule
          ((AcrisPeriodTarget (p := p)).compGroupHom (toGp (Γ := Γ))) g (lift.evalL ℓ)) ∧
      (∀ ℓ₁ : L₁, lift.evalL (ι ℓ₁) =
        TcrisHom.map ((AcrisPeriodTarget (p := p)).compGroupHom (toGp (Γ := Γ))) S.π
          (lift₁.evalL ℓ₁)) ∧
      (∀ ℓ : L,
        TcrisHom.map ((AcrisPeriodTarget (p := p)).compGroupHom (toGp (Γ := Γ))) S.ι
          (lift.evalL ℓ) = lift₂.evalL (π ℓ)) :=
  ⟨AcrisIntegralLift.evalL_bijective_of_ext ι π hι hπ hex lift₁ lift lift₂ S hdev₁
      hcompat_ι hcompat_π hbij₁ hbij₂,
    fun g ℓ => lift.evalL_galAct g ℓ,
    fun ℓ₁ => (AcrisIntegralLift.evalL_natural lift₁ lift ι S.π hcompat_ι ℓ₁).symm,
    fun ℓ => AcrisIntegralLift.evalL_natural lift lift₂ π S.ι hcompat_π ℓ⟩

/-- **Exact Splitting Equivalence of Extensions**:
under the hypotheses of `evalL_recovers_extension_class`, the extension `0 → L₁ → L → L₂ → 0`
admits a `Γ`-equivariant section `s : L₂ →ₗ[ℤ_[p]] L` (`π ∘ s = id`) if and only if the
realized extension `0 → T_cris^*(M₁) → T_cris^*(M) → T_cris^*(M₂) → 0` admits a `Γ`-equivariant
section. -/
theorem AcrisIntegralLift.evalL_splits_iff_tcris_splits.{u}
    {L₁ L L₂ : Type u} [AddCommGroup L₁] [Module ℤ_[p] L₁]
    [AddCommGroup L] [Module ℤ_[p] L] [AddCommGroup L₂] [Module ℤ_[p] L₂]
    {ρ₁ : Representation ℤ_[p] Γ L₁} {ρ : Representation ℤ_[p] Γ L}
    {ρ₂ : Representation ℤ_[p] Γ L₂}
    (ι : L₁ →ₗ[ℤ_[p]] L) (π : L →ₗ[ℤ_[p]] L₂)
    (hι : Function.Injective ι) (hπ : Function.Surjective π)
    (hex : LinearMap.range ι = LinearMap.ker π)
    {M₁ : @Submodule ℤ_[p] (Dcris (p := p) (dualRep ρ₁)) _ _ (Dcris.moduleCoeff (p := p) (dualRep ρ₁))}
    {M : @Submodule ℤ_[p] (Dcris (p := p) (dualRep ρ)) _ _ (Dcris.moduleCoeff (p := p) (dualRep ρ))}
    {M₂ : @Submodule ℤ_[p] (Dcris (p := p) (dualRep ρ₂)) _ _ (Dcris.moduleCoeff (p := p) (dualRep ρ₂))}
    {hM₁ : IsStronglyDivisible (p := p) (dualRep ρ₁) M₁}
    {hM : IsStronglyDivisible (p := p) (dualRep ρ) M}
    {hM₂ : IsStronglyDivisible (p := p) (dualRep ρ₂) M₂}
    (lift₁ : AcrisIntegralLift (p := p) ρ₁ hM₁)
    (lift : AcrisIntegralLift (p := p) ρ hM)
    (lift₂ : AcrisIntegralLift (p := p) ρ₂ hM₂)
    (S : FLModule.StrictShortExact hM₂.toFLModule hM.toFLModule hM₁.toFLModule)
    (hdev₁ : FLModule.HasRankOneDevissage hM₁.toFLModule)
    (hcompat_ι : ∀ m : M,
      lift₁.toAcrisTensor (S.π.toLinearMap m) =
        TensorProduct.map (LinearMap.id : Acris (p := p) →ₗ[ℤ_[p]] Acris (p := p)) ι.dualMap
          (lift.toAcrisTensor m))
    (hcompat_π : ∀ m₂ : M₂,
      lift.toAcrisTensor (S.ι.toLinearMap m₂) =
        TensorProduct.map (LinearMap.id : Acris (p := p) →ₗ[ℤ_[p]] Acris (p := p)) π.dualMap
          (lift₂.toAcrisTensor m₂))
    (hbij₁ : Function.Bijective lift₁.evalL)
    (hbij₂ : Function.Bijective lift₂.evalL) :
    (∃ s : L₂ →ₗ[ℤ_[p]] L, (∀ x, π (s x) = x) ∧ (∀ g x, s (ρ₂ g x) = ρ g (s x))) ↔
      (∃ t : TcrisHom hM₂.toFLModule ((AcrisPeriodTarget (p := p)).compGroupHom (toGp (Γ := Γ))) →ₗ[ℤ_[p]]
          TcrisHom hM.toFLModule ((AcrisPeriodTarget (p := p)).compGroupHom (toGp (Γ := Γ))),
        (∀ f, TcrisHom.map ((AcrisPeriodTarget (p := p)).compGroupHom (toGp (Γ := Γ))) S.ι (t f) = f) ∧
        (∀ g f, t (TcrisHom.galAction _ _ g f) = TcrisHom.galAction _ _ g (t f))) := by
  have hrec := AcrisIntegralLift.evalL_recovers_extension_class ι π hι hπ hex
    lift₁ lift lift₂ S hdev₁ hcompat_ι hcompat_π hbij₁ hbij₂
  let eL := LinearEquiv.ofBijective lift.evalL hrec.1
  let eL₂ := LinearEquiv.ofBijective lift₂.evalL hbij₂
  constructor
  · rintro ⟨s, hsec, hgal⟩
    refine ⟨(eL.toLinearMap.comp s).comp eL₂.symm.toLinearMap, fun f => ?_, fun g f => ?_⟩
    · change TcrisHom.map _ S.ι (lift.evalL (s (eL₂.symm f))) = f
      rw [hrec.2.2.2, hsec]
      exact eL₂.apply_symm_apply f
    · have hsymm_gal : eL₂.symm (TcrisHom.galAction _ _ g f) = ρ₂ g (eL₂.symm f) := by
        apply eL₂.injective
        rw [LinearEquiv.apply_symm_apply]
        change TcrisHom.galAction _ _ g f = lift₂.evalL (ρ₂ g (eL₂.symm f))
        rw [lift₂.evalL_galAct, show lift₂.evalL (eL₂.symm f) = f from eL₂.apply_symm_apply f]
      change lift.evalL (s (eL₂.symm (TcrisHom.galAction _ _ g f))) =
        TcrisHom.galAction _ _ g (lift.evalL (s (eL₂.symm f)))
      rw [hsymm_gal, hgal, lift.evalL_galAct]
  · rintro ⟨t, hsec, hgal⟩
    refine ⟨(eL.symm.toLinearMap.comp t).comp eL₂.toLinearMap, fun x => ?_, fun g x => ?_⟩
    · apply eL₂.injective
      change lift₂.evalL (π (eL.symm (t (lift₂.evalL x)))) = lift₂.evalL x
      rw [← hrec.2.2.2, show lift.evalL (eL.symm (t (lift₂.evalL x))) = t (lift₂.evalL x) from
        eL.apply_symm_apply _, hsec]
    · apply eL.injective
      change lift.evalL (eL.symm (t (lift₂.evalL (ρ₂ g x)))) =
        lift.evalL (ρ g (eL.symm (t (lift₂.evalL x))))
      rw [show lift.evalL (eL.symm (t (lift₂.evalL (ρ₂ g x)))) = t (lift₂.evalL (ρ₂ g x)) from
          eL.apply_symm_apply _,
        lift₂.evalL_galAct, hgal, lift.evalL_galAct,
        show lift.evalL (eL.symm (t (lift₂.evalL x))) = t (lift₂.evalL x) from eL.apply_symm_apply _]

/-- **Mod-`p^n` Exact Splitting Equivalence of Extensions**:
for `L₂` `p`-torsion-free, the mod-`p^n` extension `0 → L₁ / p^n → L / p^n → L₂ / p^n → 0` splits
`Γ`-equivariantly if and only if the realized mod-`p^n` extension
`0 → T_cris^*(M₁ / p^n) → T_cris^*(M / p^n) → T_cris^*(M₂ / p^n) → 0` splits `Γ`-equivariantly. -/
theorem AcrisIntegralLift.evalLMod_splits_iff_tcris_splits.{u}
    {L₁ L L₂ : Type u} [AddCommGroup L₁] [Module ℤ_[p] L₁]
    [AddCommGroup L] [Module ℤ_[p] L] [AddCommGroup L₂] [Module ℤ_[p] L₂]
    {ρ₁ : Representation ℤ_[p] Γ L₁} {ρ : Representation ℤ_[p] Γ L}
    {ρ₂ : Representation ℤ_[p] Γ L₂}
    (ι : L₁ →ₗ[ℤ_[p]] L) (π : L →ₗ[ℤ_[p]] L₂)
    (hι : Function.Injective ι) (hπ : Function.Surjective π)
    (hex : LinearMap.range ι = LinearMap.ker π)
    (htf₂ : ∀ x : L₂, (p : ℤ_[p]) • x = 0 → x = 0)
    {M₁ : @Submodule ℤ_[p] (Dcris (p := p) (dualRep ρ₁)) _ _ (Dcris.moduleCoeff (p := p) (dualRep ρ₁))}
    {M : @Submodule ℤ_[p] (Dcris (p := p) (dualRep ρ)) _ _ (Dcris.moduleCoeff (p := p) (dualRep ρ))}
    {M₂ : @Submodule ℤ_[p] (Dcris (p := p) (dualRep ρ₂)) _ _ (Dcris.moduleCoeff (p := p) (dualRep ρ₂))}
    {hM₁ : IsStronglyDivisible (p := p) (dualRep ρ₁) M₁}
    {hM : IsStronglyDivisible (p := p) (dualRep ρ) M}
    {hM₂ : IsStronglyDivisible (p := p) (dualRep ρ₂) M₂}
    (lift₁ : AcrisIntegralLift (p := p) ρ₁ hM₁)
    (lift : AcrisIntegralLift (p := p) ρ hM)
    (lift₂ : AcrisIntegralLift (p := p) ρ₂ hM₂)
    (S : FLModule.StrictShortExact hM₂.toFLModule hM.toFLModule hM₁.toFLModule)
    (hdev₁ : FLModule.HasRankOneDevissage hM₁.toFLModule)
    (hcompat_ι : ∀ m : M,
      lift₁.toAcrisTensor (S.π.toLinearMap m) =
        TensorProduct.map (LinearMap.id : Acris (p := p) →ₗ[ℤ_[p]] Acris (p := p)) ι.dualMap
          (lift.toAcrisTensor m))
    (hcompat_π : ∀ m₂ : M₂,
      lift.toAcrisTensor (S.ι.toLinearMap m₂) =
        TensorProduct.map (LinearMap.id : Acris (p := p) →ₗ[ℤ_[p]] Acris (p := p)) π.dualMap
          (lift₂.toAcrisTensor m₂))
    (n : ℕ)
    (hbij₁ : Function.Bijective (lift₁.evalLMod n))
    (hbij₂ : Function.Bijective (lift₂.evalLMod n)) :
    (∃ s : (L₂ ⧸ (Ideal.span {(p : ℤ_[p]) ^ n} • (⊤ : Submodule ℤ_[p] L₂))) →ₗ[ℤ_[p]]
        (L ⧸ (Ideal.span {(p : ℤ_[p]) ^ n} • (⊤ : Submodule ℤ_[p] L))),
      (∀ x, modPowLinearMap π n (s x) = x) ∧
      (∀ g x, s (modPowRep ρ₂ n g x) = modPowRep ρ n g (s x))) ↔
    (∃ t : TcrisHom ((hM₂.toFLModule).modPow hM₂.sat_p_zp n)
          ((AcrisModPeriodTargetQuot (p := p) n).compGroupHom (toGp (Γ := Γ))) →ₗ[ℤ_[p]]
        TcrisHom ((hM.toFLModule).modPow hM.sat_p_zp n)
          ((AcrisModPeriodTargetQuot (p := p) n).compGroupHom (toGp (Γ := Γ))),
      (∀ f, TcrisHom.map ((AcrisModPeriodTargetQuot (p := p) n).compGroupHom (toGp (Γ := Γ)))
          (S.ι.modPow hM₂.sat_p_zp hM.sat_p_zp n) (t f) = f) ∧
      (∀ g f, t (TcrisHom.galAction _ _ g f) = TcrisHom.galAction _ _ g (t f))) := by
  have hbij := AcrisIntegralLift.evalLMod_bijective_of_ext ι π hι hπ hex htf₂
    lift₁ lift lift₂ S hdev₁ hcompat_ι hcompat_π n hbij₁ hbij₂
  let eL := LinearEquiv.ofBijective (lift.evalLMod n) hbij
  let eL₂ := LinearEquiv.ofBijective (lift₂.evalLMod n) hbij₂
  have hnat_π := AcrisIntegralLift.evalLMod_natural lift lift₂ π S.ι hcompat_π n
  constructor
  · rintro ⟨s, hsec, hgal⟩
    refine ⟨(eL.toLinearMap.comp s).comp eL₂.symm.toLinearMap, fun f => ?_, fun g f => ?_⟩
    · change TcrisHom.map _ (S.ι.modPow hM₂.sat_p_zp hM.sat_p_zp n)
        (lift.evalLMod n (s (eL₂.symm f))) = f
      rw [hnat_π, hsec]
      exact eL₂.apply_symm_apply f
    · have hsymm_gal : eL₂.symm (TcrisHom.galAction _ _ g f) = modPowRep ρ₂ n g (eL₂.symm f) := by
        apply eL₂.injective
        rw [LinearEquiv.apply_symm_apply]
        change TcrisHom.galAction _ _ g f = lift₂.evalLMod n (modPowRep ρ₂ n g (eL₂.symm f))
        rw [lift₂.evalLMod_galAct, show lift₂.evalLMod n (eL₂.symm f) = f from eL₂.apply_symm_apply f]
      change lift.evalLMod n (s (eL₂.symm (TcrisHom.galAction _ _ g f))) =
        TcrisHom.galAction _ _ g (lift.evalLMod n (s (eL₂.symm f)))
      rw [hsymm_gal, hgal, lift.evalLMod_galAct]
  · rintro ⟨t, hsec, hgal⟩
    refine ⟨(eL.symm.toLinearMap.comp t).comp eL₂.toLinearMap, fun x => ?_, fun g x => ?_⟩
    · apply eL₂.injective
      change lift₂.evalLMod n (modPowLinearMap π n (eL.symm (t (lift₂.evalLMod n x)))) =
        lift₂.evalLMod n x
      rw [← hnat_π, show lift.evalLMod n (eL.symm (t (lift₂.evalLMod n x))) = t (lift₂.evalLMod n x) from
        eL.apply_symm_apply _, hsec]
    · apply eL.injective
      change lift.evalLMod n (eL.symm (t (lift₂.evalLMod n (modPowRep ρ₂ n g x)))) =
        lift.evalLMod n (modPowRep ρ n g (eL.symm (t (lift₂.evalLMod n x))))
      rw [show lift.evalLMod n (eL.symm (t (lift₂.evalLMod n (modPowRep ρ₂ n g x)))) =
          t (lift₂.evalLMod n (modPowRep ρ₂ n g x)) from eL.apply_symm_apply _,
        lift₂.evalLMod_galAct, hgal, lift.evalLMod_galAct,
        show lift.evalLMod n (eL.symm (t (lift₂.evalLMod n x))) = t (lift₂.evalLMod n x) from
          eL.apply_symm_apply _]

end ExtensionClassRecovery

/-! ============================================================================================
## Section 5: Examples
   1. Weight-0 Rank-1 `A_cris`-Saturation (`evalL_bijective_of_acrisEquiv`)
   2. Nontrivial Prescribed Sublattice `p L₀ ⊂neq L ⊂neq L₀` with `M(L) ≠ M(L₀)`.
============================================================================================ -/

section ConcreteRegressions

variable {p : ℕ} [hp : ThePrime p]

/-- Canonical `OverGp (Gp p) p` instance via the identity homomorphism on `Gp p`. -/
local instance instOverGpSelfPrescribed : OverGp (Gp p) p where
  toGp := MonoidHom.id (Gp p)
  isOpen_range := ⟨by simp⟩

/-- `0 < p - 1` holds for every prime `p`. -/
private lemma zero_lt_p_sub_one : 0 < p - 1 := by
  have := hp.out.two_le; omega

/-- Helper linear equivalence `ℤ_[p] ≃ₗ[ℤ_[p]] M_0` for the weight-0 strongly divisible lattice. -/
private def rankZeroLinearEquiv :
    ℤ_[p] ≃ₗ[ℤ_[p]]
      (rankOneStronglyDivisible (p := p) 0 (zero_lt_p_sub_one (p := p))).toFLModule.Carrier where
  toFun := (rankOneStronglyDivisibleIso (p := p) 0 (zero_lt_p_sub_one (p := p))).toLinearMap
  invFun := (rankOneStronglyDivisibleIsoSymm (p := p) 0 (zero_lt_p_sub_one (p := p))).toLinearMap
  map_add' := map_add _
  map_smul' := map_smul _
  left_inv c := rankOneDcrisGen_smul_inj 0
    (((mem_rankOneStronglyDivisibleSubmodule_iff 0 _).mp
      ((rankOneStronglyDivisibleIso (p := p) 0 (zero_lt_p_sub_one (p := p))).toLinearMap c).2).choose_spec)
  right_inv m := Subtype.ext
    (((mem_rankOneStronglyDivisibleSubmodule_iff 0 m.1).mp m.2).choose_spec)

/-- Explicit `A_cris`-linear comparison isomorphism `A_cris ⊗ M_0 ≃ₗ[A_cris] A_cris ⊗ ℤ_[p]^∨`
for the weight-0 rank-1 crystalline lattice `ℤ_[p](0)`. -/
def rankZeroAcrisCompEquiv :
    (Acris (p := p) ⊗[ℤ_[p]]
        (rankOneStronglyDivisible (p := p) 0 (zero_lt_p_sub_one (p := p))).toFLModule.Carrier) ≃ₗ[Acris (p := p)]
      (Acris (p := p) ⊗[ℤ_[p]] Module.Dual ℤ_[p] ℤ_[p]) :=
  (((Module.Basis.singleton Unit ℤ_[p]).map (rankZeroLinearEquiv (p := p))).baseChange (Acris (p := p))).equiv
    (((Module.Basis.singleton Unit ℤ_[p]).dualBasis).baseChange (Acris (p := p))) (Equiv.refl Unit)

/-- Matching `B_cris`-linear comparison isomorphism `B_cris ⊗ M_0 ≃ₗ[B_cris] B_cris ⊗ ℤ_[p]^∨`
for the weight-0 rank-1 crystalline lattice `ℤ_[p](0)`. -/
def rankZeroBcrisCompEquiv :
    (Bcris (p := p) ⊗[ℤ_[p]]
        (rankOneStronglyDivisible (p := p) 0 (zero_lt_p_sub_one (p := p))).toFLModule.Carrier) ≃ₗ[Bcris (p := p)]
      (Bcris (p := p) ⊗[ℤ_[p]] Module.Dual ℤ_[p] ℤ_[p]) :=
  (((Module.Basis.singleton Unit ℤ_[p]).map (rankZeroLinearEquiv (p := p))).baseChange (Bcris (p := p))).equiv
    (((Module.Basis.singleton Unit ℤ_[p]).dualBasis).baseChange (Bcris (p := p))) (Equiv.refl Unit)

set_option maxHeartbeats 400000 in
/-- **Example 1 (Weight-0 `A_cris`-Saturation)**:
for the weight-0 lattice `ℤ_[p](0)`, `rankZeroAcrisCompEquiv` extends `rankOneAcrisIntegralLift 0`,
so `evalL_bijective_of_acrisEquiv` proves bijectivity of `eval_L` directly via `A_cris^{φ=1} = ℤ_[p]`. -/
theorem rankZero_evalL_bijective_via_acrisEquiv :
    Function.Bijective
      (rankOneAcrisIntegralLift (p := p) 0 (zero_lt_p_sub_one (p := p))).evalL := by
  have h0 := zero_lt_p_sub_one (p := p)
  have hdual_id : (Module.Basis.singleton Unit ℤ_[p]).dualBasis () =
      (LinearMap.id : ℤ_[p] →ₗ[ℤ_[p]] ℤ_[p]) :=
    (Module.Basis.singleton Unit ℤ_[p]).ext fun u => by
      cases u
      simp
  refine AcrisIntegralLift.evalL_bijective_of_acrisEquiv
    (Module.Basis.singleton Unit ℤ_[p])
    (rankOneAcrisIntegralLift (p := p) 0 h0)
    (rankZeroAcrisCompEquiv (p := p)) ?_
    (rankZeroBcrisCompEquiv (p := p)) ?_
  · intro m
    obtain ⟨c, hc⟩ := (mem_rankOneStronglyDivisibleSubmodule_iff 0 m.1).mp m.2
    have hm : m = c • (rankZeroLinearEquiv (p := p)) (1 : ℤ_[p]) := by
      apply Subtype.ext
      change m.1 = Dcris.coeffAction (p := p) (dualRep (cyclotomicRep (p := p) 0)) c
        ((1 : ℤ_[p]) • rankOneDcrisGen (p := p) 0)
      rw [Dcris.coeffAction_zp_eq_smul, one_smul, hc]
    have htmul : (1 : Acris (p := p)) ⊗ₜ[ℤ_[p]] m =
        (algebraMap ℤ_[p] (Acris (p := p)) c) •
          ((1 : Acris (p := p)) ⊗ₜ[ℤ_[p]] (rankZeroLinearEquiv (p := p)) (1 : ℤ_[p])) := by
      rw [hm, TensorProduct.tmul_smul, ← algebraMap_smul (Acris (p := p)) c,
        TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [htmul, map_smul]
    have hgen : rankZeroAcrisCompEquiv (p := p)
        ((1 : Acris (p := p)) ⊗ₜ[ℤ_[p]] (rankZeroLinearEquiv (p := p)) (1 : ℤ_[p])) =
        (1 : Acris (p := p)) ⊗ₜ[ℤ_[p]] (LinearMap.id : ℤ_[p] →ₗ[ℤ_[p]] ℤ_[p]) := by
      have h1 : (1 : Acris (p := p)) ⊗ₜ[ℤ_[p]] (rankZeroLinearEquiv (p := p)) (1 : ℤ_[p]) =
          (((Module.Basis.singleton Unit ℤ_[p]).map (rankZeroLinearEquiv (p := p))).baseChange
            (Acris (p := p))) () := by
        rw [Module.Basis.baseChange_apply, Module.Basis.map_apply, Module.Basis.singleton_apply]
      rw [h1]
      unfold rankZeroAcrisCompEquiv
      rw [Module.Basis.equiv_apply, Equiv.refl_apply, Module.Basis.baseChange_apply, hdual_id]
    rw [hgen, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    have hcoord : ((mem_rankOneStronglyDivisibleSubmodule_iff 0 m.1).mp m.2).choose = c :=
      rankOneDcrisGen_smul_inj 0
        ((((mem_rankOneStronglyDivisibleSubmodule_iff 0 m.1).mp m.2).choose_spec).trans hc.symm)
    change (algebraMap ℤ_[p] (Acris (p := p)) c) ⊗ₜ[ℤ_[p]] (LinearMap.id : ℤ_[p] →ₗ[ℤ_[p]] ℤ_[p]) =
      (((mem_rankOneStronglyDivisibleSubmodule_iff 0 m.1).mp m.2).choose •
        Acris.tFontaine (p := p) ^ 0) ⊗ₜ[ℤ_[p]] (LinearMap.id : ℤ_[p] →ₗ[ℤ_[p]] ℤ_[p])
    rw [hcoord, pow_zero, Algebra.smul_def, mul_one]
  · intro m
    obtain ⟨c, hc⟩ := (mem_rankOneStronglyDivisibleSubmodule_iff 0 m.1).mp m.2
    have hcoord : ((mem_rankOneStronglyDivisibleSubmodule_iff 0 m.1).mp m.2).choose = c :=
      rankOneDcrisGen_smul_inj 0
        ((((mem_rankOneStronglyDivisibleSubmodule_iff 0 m.1).mp m.2).choose_spec).trans hc.symm)
    have hm : m = c • (rankZeroLinearEquiv (p := p)) (1 : ℤ_[p]) := by
      apply Subtype.ext
      change m.1 = Dcris.coeffAction (p := p) (dualRep (cyclotomicRep (p := p) 0)) c
        ((1 : ℤ_[p]) • rankOneDcrisGen (p := p) 0)
      rw [Dcris.coeffAction_zp_eq_smul, one_smul, hc]
    have htmul : (1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] m =
        (algebraMap ℤ_[p] (Bcris (p := p)) c) •
          ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] (rankZeroLinearEquiv (p := p)) (1 : ℤ_[p])) := by
      rw [hm, TensorProduct.tmul_smul, ← algebraMap_smul (Bcris (p := p)) c,
        TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [htmul, map_smul]
    have hgen : rankZeroBcrisCompEquiv (p := p)
        ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] (rankZeroLinearEquiv (p := p)) (1 : ℤ_[p])) =
        (1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] (LinearMap.id : ℤ_[p] →ₗ[ℤ_[p]] ℤ_[p]) := by
      have h1 : (1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] (rankZeroLinearEquiv (p := p)) (1 : ℤ_[p]) =
          (((Module.Basis.singleton Unit ℤ_[p]).map (rankZeroLinearEquiv (p := p))).baseChange
            (Bcris (p := p))) () := by
        rw [Module.Basis.baseChange_apply, Module.Basis.map_apply, Module.Basis.singleton_apply]
      rw [h1]
      unfold rankZeroBcrisCompEquiv
      rw [Module.Basis.equiv_apply, Equiv.refl_apply, Module.Basis.baseChange_apply, hdual_id]
    rw [hgen, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    change (algebraMap ℤ_[p] (Bcris (p := p)) c) ⊗ₜ[ℤ_[p]] (LinearMap.id : ℤ_[p] →ₗ[ℤ_[p]] ℤ_[p]) =
      (algebraMap (Acris (p := p)) (Bcris (p := p))
        (((mem_rankOneStronglyDivisibleSubmodule_iff 0 m.1).mp m.2).choose •
          Acris.tFontaine (p := p) ^ 0)) ⊗ₜ[ℤ_[p]] (LinearMap.id : ℤ_[p] →ₗ[ℤ_[p]] ℤ_[p])
    rw [hcoord, pow_zero, Algebra.smul_def, mul_one,
      ← IsScalarTower.algebraMap_apply ℤ_[p] (Acris (p := p)) (Bcris (p := p))]

/-! ### Example 2: Nontrivial Prescribed Sublattice `p L₀ ⊂neq L ⊂neq L₀` with `M(L) ≠ M(L₀)` -/

/-- Product representation `ρ₁ × ρ₂` on `L₁ × L₂`. -/
def prodRep {Γ : Type*} [Group Γ] {L₁ L₂ : Type*} [AddCommGroup L₁] [Module ℤ_[p] L₁]
    [AddCommGroup L₂] [Module ℤ_[p] L₂]
    (ρ₁ : Representation ℤ_[p] Γ L₁) (ρ₂ : Representation ℤ_[p] Γ L₂) :
    Representation ℤ_[p] Γ (L₁ × L₂) where
  toFun g := LinearMap.prodMap (ρ₁ g) (ρ₂ g)
  map_one' := LinearMap.ext fun ⟨x, y⟩ => Prod.ext (by simp) (by simp)
  map_mul' g₁ g₂ := LinearMap.ext fun ⟨x, y⟩ => Prod.ext (by simp) (by simp)

/-- Nontrivial prescribed sublattice `L = p ℤ_[p] × ℤ_[p] ⊂ ℤ_[p] × ℤ_[p] = L₀`. -/
def prescribedSublatticeRankTwo : Submodule ℤ_[p] (ℤ_[p] × ℤ_[p]) where
  carrier := { x : ℤ_[p] × ℤ_[p] | (p : ℤ_[p]) ∣ x.1 }
  add_mem' := fun hx hy => dvd_add hx hy
  zero_mem' := dvd_zero _
  smul_mem' := fun c _ hx => dvd_mul_of_dvd_right hx c

/-- `(p : ℤ_[p])` does not divide `1` in `ℤ_[p]`. -/
private lemma p_not_dvd_one_zp : ¬ ((p : ℤ_[p]) ∣ (1 : ℤ_[p])) := by
  intro hdvd
  have : Fact p.Prime := ⟨hp.out⟩
  have hnorm := PadicInt.isUnit_iff.mp (isUnit_of_dvd_one hdvd)
  have hnp : ‖(p : ℤ_[p])‖ = (p : ℝ)⁻¹ := by
    change ‖((p : ℤ_[p]) : ℚ_[p])‖ = (p : ℝ)⁻¹
    simp [Padic.norm_p]
  rw [hnp] at hnorm
  have hlt : ((p : ℝ)⁻¹) < 1 := inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.mpr hp.out.one_lt)
  linarith

/-- **Strictness of `p L₀ ⊂neq L ⊂neq L₀`**:
`prescribedSublatticeRankTwo` sits strictly between `p • (ℤ_[p] × ℤ_[p])` and `ℤ_[p] × ℤ_[p]`. -/
theorem prescribedSublatticeRankTwo_strict_sandwich :
    Ideal.span {(p : ℤ_[p])} • (⊤ : Submodule ℤ_[p] (ℤ_[p] × ℤ_[p])) <
      prescribedSublatticeRankTwo (p := p) ∧
    prescribedSublatticeRankTwo (p := p) < (⊤ : Submodule ℤ_[p] (ℤ_[p] × ℤ_[p])) := by
  constructor
  · refine lt_of_le_of_ne ?_ ?_
    · rw [Submodule.smul_le]
      intro a ha x _
      rcases Ideal.mem_span_singleton.mp ha with ⟨c, rfl⟩
      change (p : ℤ_[p]) ∣ (p : ℤ_[p]) * c * x.1
      exact ⟨c * x.1, by ring⟩
    · intro heq
      have hmem : ((0 : ℤ_[p]), (1 : ℤ_[p])) ∈
          Ideal.span {(p : ℤ_[p])} • (⊤ : Submodule ℤ_[p] (ℤ_[p] × ℤ_[p])) := by
        rw [heq]; exact dvd_zero _
      have hex : ∃ y : ℤ_[p] × ℤ_[p], (p : ℤ_[p]) • y = (0, 1) := by
        refine Submodule.smul_induction_on hmem ?_ ?_
        · intro a ha y _
          rcases Ideal.mem_span_singleton.mp ha with ⟨c, rfl⟩
          exact ⟨c • y, by rw [mul_comm, mul_smul, smul_comm]⟩
        · rintro _ _ ⟨y₁, rfl⟩ ⟨y₂, rfl⟩
          exact ⟨y₁ + y₂, smul_add _ y₁ y₂⟩
      rcases hex with ⟨y, hy⟩
      have h1 : (p : ℤ_[p]) * y.2 = 1 := congrArg Prod.snd hy
      exact p_not_dvd_one_zp (p := p) ⟨y.2, h1.symm⟩
  · refine lt_of_le_of_ne le_top ?_
    intro heq
    have hmem : ((1 : ℤ_[p]), (0 : ℤ_[p])) ∈ prescribedSublatticeRankTwo (p := p) := by
      rw [heq]; trivial
    exact p_not_dvd_one_zp (p := p) hmem

/-- `prescribedSublatticeRankTwo` is `Gp p`-stable under `prodRep (cyclotomicRep r₁) (cyclotomicRep r₂)`. -/
lemma prescribedSublatticeRankTwo_gal_stable (r₁ r₂ : ℕ) (g : Gp p) (x : ℤ_[p] × ℤ_[p])
    (hx : x ∈ prescribedSublatticeRankTwo (p := p)) :
    prodRep (cyclotomicRep (p := p) r₁) (cyclotomicRep (p := p) r₂) g x ∈
      prescribedSublatticeRankTwo (p := p) := by
  rcases hx with ⟨c, hc⟩
  refine ⟨(cyclotomicGp g : ℤ_[p]) ^ r₁ * c, ?_⟩
  change ((cyclotomicGp g : ℤ_[p]) ^ r₁) * x.1 = (p : ℤ_[p]) * ((cyclotomicGp g : ℤ_[p]) ^ r₁ * c)
  rw [hc]; ring

/-- Explicit `ℤ_[p]`-basis `{(p, 0), (0, 1)}` of `prescribedSublatticeRankTwo`. -/
def prescribedSublatticeRankTwoBasis :
    Module.Basis (Fin 2) ℤ_[p] (prescribedSublatticeRankTwo (p := p)) :=
  Module.Basis.ofEquivFun
    { toFun := fun x => ![((x.2).choose), x.1.2]
      invFun := fun v => ⟨((p : ℤ_[p]) * v 0, v 1), ⟨v 0, rfl⟩⟩
      map_add' := fun x y => funext fun i => by
        fin_cases i
        · change (x + y).2.choose = x.2.choose + y.2.choose
          have hp0 : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
          apply mul_left_cancel₀ hp0
          rw [mul_add, ← x.2.choose_spec, ← y.2.choose_spec, ← (x + y).2.choose_spec]
          rfl
        · rfl
      map_smul' := fun c x => funext fun i => by
        fin_cases i
        · change (c • x).2.choose = c * x.2.choose
          have hp0 : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
          apply mul_left_cancel₀ hp0
          rw [← (c • x).2.choose_spec]
          change c * x.1.1 = (p : ℤ_[p]) * (c * x.2.choose)
          have hx_eq := x.2.choose_spec
          conv_lhs => rw [hx_eq]
          ring
        · rfl
      left_inv := fun x => Subtype.ext (Prod.ext x.2.choose_spec.symm rfl)
      right_inv := fun v => funext fun i => by
        fin_cases i
        · have hp0 : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
          apply mul_left_cancel₀ hp0
          exact (⟨v 0, rfl⟩ : (p : ℤ_[p]) ∣ (p : ℤ_[p]) * v 0).choose_spec.symm
        · rfl }

set_option maxHeartbeats 400000 in
/-- **Example 2 (Nontrivial Rank-1 Sublattice `p ℤ_[p](r) ⊂neq ℤ_[p](r)` with `M(L) ≠ M(L₀)`)**:
for `L₀ = ℤ_[p](r)` (`0 ≤ r < p - 1`), `L = p • ℤ_[p](r) ⊂neq L₀`, and `K = ⊤` on `M_r / p M_r`,
the pulled-back lattice `M(L) = p^{-1} • D_cris(ι^∨)(M_r)` is strongly divisible, strictly larger
than `eD(M_r)` (`M(L) ≠ eD(M_r)`), carries the explicitly constructed `pulledBackAcrisIntegralLift`,
and realizes `L` via a `Gp p`-equivariant bijection `L ≃ₗ[ℤ_[p]] T_cris^*(M(L), A_cris)` with
nonzero mod-`p` evaluation. -/
theorem rankOne_p_sublattice_prescribed_realization (r : ℕ) (hr : r < p - 1) :
    let ρ₀ := cyclotomicRep (p := p) r
    let L : Submodule ℤ_[p] ℤ_[p] := Ideal.span {(p : ℤ_[p])}
    have hL_gal : ∀ (g : Gp p) (x : ℤ_[p]), x ∈ L → ρ₀ g x ∈ L := fun g x hx => by
      rcases Ideal.mem_span_singleton.mp hx with ⟨c, rfl⟩
      exact Ideal.mem_span_singleton.mpr ⟨(cyclotomicGp g : ℤ_[p]) ^ r * c, by
        change (cyclotomicGp g : ℤ_[p]) ^ r * ((p : ℤ_[p]) * c) = _; ring⟩
    have hpn : ∀ x : ℤ_[p], ((p : ℤ_[p]) ^ 1) • x ∈ L := fun x => by
      rw [pow_one, smul_eq_mul]; exact Ideal.mem_span_singleton.mpr ⟨x, rfl⟩
    let M₀ := rankOneStronglyDivisibleSubmodule (p := p) r
    let hM₀ := rankOneStronglyDivisible (p := p) r hr
    let K : StrictFLSubmodule hM₀.toFLModule hM₀.sat_p_zp 1 :=
      { carrier := ⊤
        divFrob_mem := fun _ _ _ => trivial
        span_divFrob := by
          rw [eq_top_iff]
          intro q _
          have hspan := (hM₀.toFLModule.modPow hM₀.sat_p_zp 1).span_range_divFrob
          have hq : q ∈ Submodule.span (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ 1})
              (⋃ i : Fin (p - 1), Set.range ((hM₀.toFLModule.modPow hM₀.sat_p_zp 1).divFrob i.1)) := by
            rw [hspan]; trivial
          refine Submodule.span_mono ?_ hq
          rintro _ ⟨_, ⟨i, rfl⟩, ⟨x, rfl⟩⟩
          exact Set.mem_iUnion.mpr ⟨i, ⟨x, trivial, rfl⟩⟩ }
    let bL : Module.Basis Unit ℤ_[p] L :=
      Module.Basis.ofEquivFun
        { toFun := fun x _ => (Ideal.mem_span_singleton.mp x.2).choose
          invFun := fun v => ⟨(p : ℤ_[p]) * v (), Ideal.mem_span_singleton.mpr ⟨v (), rfl⟩⟩
          map_add' := fun x y => funext fun _ => by
            have hp0 : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
            apply mul_left_cancel₀ hp0
            change (p : ℤ_[p]) * (Ideal.mem_span_singleton.mp (x + y).2).choose =
              (p : ℤ_[p]) * ((Ideal.mem_span_singleton.mp x.2).choose +
                (Ideal.mem_span_singleton.mp y.2).choose)
            rw [mul_add, ← (Ideal.mem_span_singleton.mp x.2).choose_spec,
              ← (Ideal.mem_span_singleton.mp y.2).choose_spec,
              ← (Ideal.mem_span_singleton.mp (x + y).2).choose_spec]
            rfl
          map_smul' := fun c x => funext fun _ => by
            have hp0 : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
            apply mul_left_cancel₀ hp0
            change (p : ℤ_[p]) * (Ideal.mem_span_singleton.mp (c • x).2).choose =
              (p : ℤ_[p]) * (c * (Ideal.mem_span_singleton.mp x.2).choose)
            have hx_eq := (Ideal.mem_span_singleton.mp x.2).choose_spec
            have hcx_eq := (Ideal.mem_span_singleton.mp (c • x).2).choose_spec
            rw [← hcx_eq]
            change c * x.1 = (p : ℤ_[p]) * (c * (Ideal.mem_span_singleton.mp x.2).choose)
            conv_lhs => rw [hx_eq]
            ring
          left_inv := fun x => Subtype.ext (Ideal.mem_span_singleton.mp x.2).choose_spec.symm
          right_inv := fun v => funext fun _ => by
            have hp0 : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
            apply mul_left_cancel₀ hp0
            exact (Ideal.mem_span_singleton.mp
              (Ideal.mem_span_singleton.mpr ⟨v (), rfl⟩ : (p : ℤ_[p]) * v () ∈ L)).choose_spec.symm }
    have hK_corr : ∀ ℓ : ℤ_[p], ℓ ∈ L ↔
        ∀ (d : Dcris (p := p) (dualRep ρ₀)) (hd : d ∈ K.preimage),
          (p : Acris (p := p)) ^ 1 ∣
            evalAt (p := p) (Acris (p := p)) ℓ
              ((rankOneAcrisIntegralLift (p := p) r hr).toAcrisTensor ⟨d, K.preimage_le hd⟩) := by
      intro ℓ
      constructor
      · intro hℓ d hd
        rcases Ideal.mem_span_singleton.mp hℓ with ⟨c, rfl⟩
        rw [pow_one]
        change (p : Acris (p := p)) ∣
          ((p : ℤ_[p]) * c) • (((mem_rankOneStronglyDivisibleSubmodule_iff r d).mp
            (K.preimage_le hd)).choose • Acris.tFontaine (p := p) ^ r)
        rw [Algebra.smul_def, map_mul, map_natCast, mul_assoc]
        exact dvd_mul_right _ _
      · intro h
        have hd_mem : rankOneDcrisGen (p := p) r ∈ K.preimage :=
          ⟨(mem_rankOneStronglyDivisibleSubmodule_iff r _).mpr ⟨1, one_smul _ _⟩, trivial⟩
        have hdvd := h (rankOneDcrisGen (p := p) r) hd_mem
        rw [pow_one] at hdvd
        have hcoord : ((mem_rankOneStronglyDivisibleSubmodule_iff r (rankOneDcrisGen (p := p) r)).mp
            (K.preimage_le hd_mem)).choose = 1 :=
          rankOneDcrisGen_smul_inj r
            ((((mem_rankOneStronglyDivisibleSubmodule_iff r (rankOneDcrisGen (p := p) r)).mp
              (K.preimage_le hd_mem)).choose_spec).trans (one_smul _ _).symm)
        change (p : Acris (p := p)) ∣
          ℓ • (((mem_rankOneStronglyDivisibleSubmodule_iff r (rankOneDcrisGen (p := p) r)).mp
            (K.preimage_le hd_mem)).choose • Acris.tFontaine (p := p) ^ r) at hdvd
        rw [hcoord, one_smul] at hdvd
        -- Evaluate via `rankOneAcrisIntegralLift_evalLMod_bijective` at `n = 1`.
        have hmod0 : (rankOneAcrisIntegralLift (p := p) r hr).evalLMod 1
            (Submodule.Quotient.mk ℓ) = 0 := by
          apply (TcrisHom.modPowEquiv (p := p) (Γ := Gp p) hM₀.toFLModule hM₀.sat_p_zp 1).injective
          rw [map_zero]
          ext m
          obtain ⟨c, hc⟩ := (mem_rankOneStronglyDivisibleSubmodule_iff r m.1).mp m.2
          have hcm : ((mem_rankOneStronglyDivisibleSubmodule_iff r m.1).mp m.2).choose = c :=
            rankOneDcrisGen_smul_inj r
              ((((mem_rankOneStronglyDivisibleSubmodule_iff r m.1).mp m.2).choose_spec).trans hc.symm)
          change AcrisMod.mk (p := p) 1
            (ℓ • (((mem_rankOneStronglyDivisibleSubmodule_iff r m.1).mp m.2).choose •
              Acris.tFontaine (p := p) ^ r)) = 0
          rw [hcm, smul_comm]
          rcases hdvd with ⟨w, hw⟩
          rw [hw, Algebra.smul_def, mul_left_comm]
          exact Ideal.Quotient.eq_zero_iff_mem.mpr
            (Ideal.mem_span_singleton.mpr ⟨algebraMap ℤ_[p] (Acris (p := p)) c * w, by rw [pow_one]⟩)
        have hq0 : (Submodule.Quotient.mk ℓ :
            ℤ_[p] ⧸ (Ideal.span {(p : ℤ_[p]) ^ 1} • (⊤ : Submodule ℤ_[p] ℤ_[p]))) = 0 :=
          (rankOneAcrisIntegralLift_evalLMod_bijective (p := p) r hr 1).1
            (hmod0.trans (map_zero _).symm)
        have hmem := (Submodule.Quotient.mk_eq_zero _).mp hq0
        simpa [pow_one, smul_eq_mul, Ideal.mul_top] using hmem
    -- 1. `M(L)` is strictly different from `eD(M₀)`: `p⁻¹ • eD(d_r) ∈ M(L) \ eD(M₀)`.
    -- 2. `pulledBackAcrisIntegralLift` on `M(L)` induces a bijection `eval_L : L ≃ T_cris^*(M(L))`.
    -- 3. `eval_L (p) ≠ 0`.
    (∃ y ∈ pulledBackLattice (p := p) ρ₀ L hL_gal hpn K,
      ∀ d ∈ M₀, Dcris.sublatticeDualEquiv (p := p) ρ₀ L hL_gal 1 hpn d ≠ y) ∧
    Function.Bijective
      (pulledBackAcrisIntegralLift (p := p) ρ₀ L hL_gal bL
        (rankOneAcrisIntegralLift (p := p) r hr) hpn K
        (fun ℓ d hd => (hK_corr ℓ.1).mp ℓ.2 d hd)).evalL ∧
    (pulledBackAcrisIntegralLift (p := p) ρ₀ L hL_gal bL
      (rankOneAcrisIntegralLift (p := p) r hr) hpn K
      (fun ℓ d hd => (hK_corr ℓ.1).mp ℓ.2 d hd)).evalL
      ⟨(p : ℤ_[p]), Ideal.subset_span rfl⟩ ≠ 0 := by
  intro ρ₀ L hL_gal hpn M₀ hM₀ K bL hK_corr
  refine ⟨?_, ?_, ?_⟩
  · -- `y = p⁻¹ • eD (d_r) ∈ M(L)` does not lie in `eD(M₀)`.
    refine ⟨(((p : ℚ_[p]) ^ 1)⁻¹) •
      Dcris.sublatticeDualEquiv (p := p) ρ₀ L hL_gal 1 hpn (rankOneDcrisGen (p := p) r),
      ⟨rankOneDcrisGen (p := p) r,
        ⟨(mem_rankOneStronglyDivisibleSubmodule_iff r _).mpr ⟨1, one_smul _ _⟩, trivial⟩, rfl⟩,
      fun d hd heq => ?_⟩
    rcases (mem_rankOneStronglyDivisibleSubmodule_iff r d).mp hd with ⟨c, rfl⟩
    have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
    have hmul := congrArg (((p : ℚ_[p]) ^ 1) • ·) heq
    rw [smul_smul, mul_inv_cancel₀ (pow_ne_zero 1 hp0), one_smul, ← map_smul] at hmul
    have hinj := (Dcris.sublatticeDualEquiv (p := p) ρ₀ L hL_gal 1 hpn).injective hmul
    have hsm : ((p : ℚ_[p]) ^ 1) • (c • rankOneDcrisGen (p := p) r) =
        ((p : ℤ_[p]) * c) • rankOneDcrisGen (p := p) r := by
      rw [pow_one, show (p : ℚ_[p]) = algebraMap ℤ_[p] ℚ_[p] (p : ℤ_[p]) by simp,
        algebraMap_smul, smul_smul]
    rw [hsm] at hinj
    conv_rhs at hinj => rw [← one_smul ℤ_[p] (rankOneDcrisGen (p := p) r)]
    have h1 : (p : ℤ_[p]) * c = 1 := rankOneDcrisGen_smul_inj r hinj
    exact p_not_dvd_one_zp (p := p) ⟨c, h1.symm⟩
  · exact pulledBackAcrisIntegralLift_evalL_bijective ρ₀ L hL_gal bL
      (rankOneAcrisIntegralLift (p := p) r hr) hpn K hK_corr
      (rankOneAcrisIntegralLift_evalL_bijective (p := p) r hr)
  · intro h0
    have hbij := pulledBackAcrisIntegralLift_evalL_bijective ρ₀ L hL_gal bL
      (rankOneAcrisIntegralLift (p := p) r hr) hpn K hK_corr
      (rankOneAcrisIntegralLift_evalL_bijective (p := p) r hr)
    have hp_eq : (⟨(p : ℤ_[p]), Ideal.subset_span rfl⟩ : L) = 0 :=
      hbij.1 (h0.trans (map_zero _).symm)
    have hp0 : (p : ℤ_[p]) = 0 := congrArg Subtype.val hp_eq
    exact (Nat.cast_ne_zero.mpr hp.out.ne_zero) hp0

end ConcreteRegressions

end New.Congruences.FontaineLaffaille
