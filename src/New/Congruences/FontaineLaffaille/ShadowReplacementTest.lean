/-
Copyright (c) 2026 Park Junhu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Park Junhu
-/
import New.Congruences.FontaineLaffaille.FontaineWeakAdmissibility
import New.Congruences.FontaineLaffaille.SimpleObjectClassification
import New.Congruences.FontaineLaffaille.Ext1AndSubquotientClosure
import New.Congruences.FontaineLaffaille.InitialIntegralRealization
import New.Congruences.FontaineLaffaille.LubinTateColemanPeriod
import New.Congruences.FontaineLaffaille.CoefficientDescentAndPairing
import New.Congruences.FontaineLaffaille.ExplicitCochainVerification
import New.Congruences.FontaineLaffaille.SemanticRepairs
import New.Congruences.FontaineLaffaille.YonedaVanishing
import Lib.ClassField.LocalDuality.CrystallineDuality
import Lib.General.NumberTheory.PadicLimitsValuation

/-!
# Prescribed-Lattice Realization and Vanishing of the Dual Defect by Fontaine–Laffaille Theory

This module imports the Fontaine–Laffaille modules together, without name collisions, and does
not import the modules of the Kummer-chart argument (`CupOrthogonalityBounds`, `CupProductBound`,
`KummerChartExistence`, `SidePoints`, or `CrystallineCocycles`). It contains:

1. **Section 1 — Size Conditions and the Weight Spread**:
   - `ShadowCrystallineSizes`, `ShadowFitsWindows`, `ShadowHasFewLowJumps`, `ShadowNoMultipleNear`:
     field-for-field copies of `New.Selmer.CrystallineSizes` and `New.Selmer.HasFewLowJumps`
     (`CrystallineCocycles.lean`) and of `New.Lift.FitsWindows` and `New.Lift.NoMultipleNear`
     (`SidePoints.lean`), stated here so that this module does not import those modules.
   - `shadow_weight_spread_le_sub_two` & `shadow_fitsWindows_abs_le`:
     `b + δ + W + 2 * η + 1 ≤ ℓ - 2` and `|u| ≤ b + δ + W` from `ShadowCrystallineSizes` and
     `2 * b < ℓ`.

2. **Section 2 — Composition of the Realization Theorems**:
   - `endToEnd_prescribedLattice_realization_of_isCrystalline`: composes
     `FontaineWeakAdmissibility.Dcris.exists_isStronglyDivisible_of_isCrystalline`,
     `InitialIntegralRealization.initialLattice_acrisIntegralLift_and_evalL_bijective`,
     `PrescribedLatticeRealization.exists_rescaled_lattice_sandwich`,
     `InitialIntegralRealization.rescaled_initialLattice_realization`, and
     `Ext1AndSubquotientClosure.exists_pulledBackAcrisIntegralLift_evalL_bijective_of_subquotientClosure`
     into a single theorem recovering a prescribed crystalline lattice `L ⊂ V` from
     `New.Period.IsCrystalline`; the hypotheses that this composition does not establish are
     explicit parameters.
   - `endToEnd_prescribedLattice_realization_of_surjective_toGp`: specialization to surjective
     `toGp`, deriving `IsUnramifiedBase Γ` and mod-`p^n` injectivity of `evalLMod`; the
     `B_cris`-comparison data `hComp` and the strict FL submodule `K` remain hypotheses.

3. **Section 3 — The Case `v = 0`, `2 * b < ℓ` of `New.Selmer.normLength_dualDefect_le_of_noMultipleNear`
   (`CrystallineCocycles.lean`)**:
   - `shadow_isCupCoboundary_of_fl`: proves `P.IsCupCoboundary y x` via
     `CoefficientDescentAndPairing`, `SemanticRepairs`, and `YonedaVanishing` (deriving
     `IsTopologicalGroup Γ` directly from `h_open : Topology.IsOpenEmbedding Γ.overGp.toGp`).
   - `shadow_dualDefect_eq_zero_of_two_mul_lt`: proves `dualDefect (InClass ⊤ ⊥ U) L = 0` under
     the `v = 0` hypotheses of `New.Selmer.normLength_dualDefect_le_of_noMultipleNear` in
     `CrystallineCocycles.lean` plus the Fontaine–Laffaille realization hypothesis `h_fl`.
   - `shadow_normLength_dualDefect_le_of_v_eq_zero`: proves
     `O.normLength (dualDefect (InClass ⊤ ⊥ U) L) ≤ Γ.overGp.toGp.range.index * y`.

4. **Section 4 — The Downstream Bound**:
   - `shadow_downstream_bound_zero_defect`: the downstream inequality
     `O.normLength (dualDefect (InClass ⊤ ⊥ U) L) ≤ Γ.overGp.toGp.range.index * y` for any
     `y ≥ 10^5 * (finrank O L * (K * m) + μ * 0)` follows from
     `shadow_dualDefect_eq_zero_of_two_mul_lt` without importing `CrystallineCocycles.lean` or
     the Kummer-chart modules, for rank `d = finrank O L` with `1 ≤ d ≤ 6 * 3^(e+1)` (a hypothesis
     of the theorem) and arbitrary unramified residue degree `f ≥ 1`.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 400000

namespace New.Congruences.FontaineLaffaille

open New New.Period New.Lift New.Variety Submodule TensorProduct

/-! ============================================================================================
## Section 1: Size Conditions and the Weight Spread
============================================================================================ -/

section ShadowDefinitions

/-- Field-for-field copy of `New.Selmer.CrystallineSizes` (`CrystallineCocycles.lean`), stated here
so that this module does not import `CrystallineCocycles.lean`. -/
structure ShadowCrystallineSizes (Q m h G b δ η W : ℕ) : Prop where
  /-- The bound `Q` for small primes is positive. -/
  bound_pos : 0 < Q
  /-- `Q² ≪ h`, with room for the width `W` of the far windows and for `m`. -/
  sq_le : 99 * (Q * Q + (W + 1) * Q + Q + W + m) ≤ h
  /-- `h³ ≪ G`. -/
  cube_le : 99 * h ^ 3 ≤ G
  /-- `h³ G ≪ b`. -/
  mul_cube_le : 99 * (G * h ^ 3 + G) ≤ b
  /-- `2 log (4 b) < m`. -/
  log_lt : 2 * Real.log (4 * b : ℝ) < m
  /-- The shift `δ` of the far windows is less than the radius `η` of the low window. -/
  shift_lt : δ < η
  /-- `Q η ≪ h³`, with room for `W Q` and `h`. -/
  low_le : 99 * ((η + W) * Q + η + h) ≤ h ^ 3

/-- Copy of `New.Lift.FitsWindows` (`SidePoints.lean`), stated here so that this module does not
import `SidePoints.lean`. -/
abbrev ShadowFitsWindows (η : ℕ) (ε : ℤˣ) (b W : ℕ) (U : Finset ℤ) : Prop :=
  ∀ u ∈ U,
    (-η ≤ u ∧ u ≤ η) ∨
    ((ε : ℤ) = 1 ∧ b ≤ u ∧ u ≤ b + W) ∨
    ((ε : ℤ) = -1 ∧ b ≤ -u ∧ -u ≤ b + W)

/-- Field-for-field copy of `New.Selmer.HasFewLowJumps` (`CrystallineCocycles.lean`), stated here
so that this module does not import `CrystallineCocycles.lean`. -/
structure ShadowHasFewLowJumps {ℓ : ℕ} [ThePrime ℓ] {Γ : Type} [Group Γ] [OverGp Γ ℓ]
    {O : CoeffRing ℓ} (L : GalLattice O Γ) (h μ η : ℕ) (U U' : (O →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) → Finset ℤ) :
    Prop where
  /-- The negative members of `U g` and `U' g` are at most `-h / 2`. -/
  two_mul_le (g : O →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) (u : ℤ) (hu : u < 0) (h_mem : u ∈ U g ∨ u ∈ U' g) :
    2 * u ≤ -h
  /-- At most `μ` jumps of `L` at `g`, counted with multiplicity, lie in `[-η, η]`. -/
  sum_jump_le (g : O →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) : ∑ u ∈ Finset.Icc (-η : ℤ) η, jump L.ρ g u ≤ μ

/-- Copy of `New.Lift.NoMultipleNear` (`SidePoints.lean`), stated here so that this module does not
import `SidePoints.lean`. -/
def ShadowNoMultipleNear (p n : ℕ) (b : ℤ) : Prop :=
  ∀ y : ℤ, y ≠ 0 → |y| ≤ n ∨ |y - b| ≤ n ∨ |y + b| ≤ n → ¬(p : ℤ) ∣ y

/-- Under `ShadowCrystallineSizes` and `2 * b < ℓ`, the joint Fontaine–Laffaille weight spread
satisfies `b + δ + W + 2 * η + 1 ≤ ℓ - 2`. -/
theorem shadow_weight_spread_le_sub_two {Q m h G b δ η W ℓ : ℕ}
    (h_sizes : ShadowCrystallineSizes Q m h G b δ η W)
    (h_loss : 2 * b < ℓ) :
    b + δ + W + 2 * η + 1 ≤ ℓ - 2 :=
  small_weight_spread_le_sub_two h_sizes.bound_pos h_sizes.low_le h_sizes.cube_le
    h_sizes.mul_cube_le h_sizes.shift_lt h_loss

/-- Under `ShadowCrystallineSizes` and `ShadowFitsWindows`, every jump in the low or far window
has absolute value at most `b + δ + W`. -/
lemma shadow_fitsWindows_abs_le {Q m h G b δ η W : ℕ}
    (h_sizes : ShadowCrystallineSizes Q m h G b δ η W)
    {ε : ℤˣ} {a : ℕ} (ha : a ≤ b + δ) {U : Finset ℤ}
    (hU : ShadowFitsWindows η ε a W U) {u : ℤ} (hu : u ∈ U) :
    |u| ≤ (b + δ + W : ℕ) := by
  have h1 : 99 * (η + W) ≤ h ^ 3 := by nlinarith [h_sizes.bound_pos, h_sizes.low_le]
  have h2 : 99 * (η + W) ≤ G := by nlinarith [h_sizes.cube_le]
  have h3 : 99 * G ≤ b := by nlinarith [h_sizes.mul_cube_le]
  have hη_le_b : η ≤ b := by omega
  rcases hU u hu with ⟨hlo, hhi⟩ | ⟨-, hlo, hhi⟩ | ⟨-, hlo, hhi⟩
  · rw [abs_le]; constructor <;> omega
  · rw [abs_le]; constructor <;> omega
  · rw [abs_le]; constructor <;> omega

end ShadowDefinitions

/-! ============================================================================================
## Section 2: Composition of the Realization Theorems
============================================================================================ -/

section EndToEndPrescribedLatticeBridge

variable {p : ℕ} [hp : ThePrime p] {Γ : Type} [Group Γ] [OverGp Γ p]

/-- Helper: `latticeEmbedV` (`x ↦ 1 ⊗ₜ x`) is injective for any finite free `ℤ_[p]`-lattice. -/
private lemma latticeEmbedV_injective {L : Type*} [AddCommGroup L] [Module ℤ_[p] L]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℤ_[p] L) :
    Function.Injective (latticeEmbedV (p := p) (L := L)) := by
  rw [injective_iff_map_eq_zero]
  intro ℓ hℓ
  let bQ := b.baseChange ℚ_[p]
  have hrepr : ∀ i : ι, b.repr ℓ i = 0 := fun i => by
    have h1 := congrArg (fun v => bQ.repr v i) hℓ
    rw [map_zero, Finsupp.zero_apply] at h1
    have h2 : bQ.repr (latticeEmbedV (p := p) ℓ) i = algebraMap ℤ_[p] ℚ_[p] (b.repr ℓ i) := by
      change bQ.repr ((1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] ℓ) i = _
      conv_lhs => rw [← b.sum_repr ℓ, tmul_sum, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
      have hterm : ∀ j : ι,
          bQ.repr ((1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] ((b.repr ℓ j) • b j)) i =
            if j = i then algebraMap ℤ_[p] ℚ_[p] (b.repr ℓ j) else 0 := fun j => by
        rw [TensorProduct.tmul_smul, ← algebraMap_smul ℚ_[p], ← Module.Basis.baseChange_apply,
          LinearEquiv.map_smul, Finsupp.smul_apply, smul_eq_mul, bQ.repr_self]
        by_cases hji : j = i
        · subst hji; simp
        · simp [Finsupp.single_eq_of_ne (Ne.symm hji), hji]
      simp_rw [hterm]
      simp
    rw [h2] at h1
    exact PadicInt.coe_inj.mp h1
  exact b.repr.injective (by rw [map_zero]; exact Finsupp.ext hrepr)

/-- Helper: `range (latticeEmbedV)` spans `ℚ_[p] ⊗[ℤ_[p]] L` over `ℚ_[p]`. -/
private lemma latticeEmbedV_full_span {L : Type*} [AddCommGroup L] [Module ℤ_[p] L]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℤ_[p] L)
    (v : ℚ_[p] ⊗[ℤ_[p]] L) :
    ∃ k : ℕ, ((p : ℚ_[p]) ^ k) • v ∈ LinearMap.range (latticeEmbedV (p := p) (L := L)) := by
  let bQ := b.baseChange ℚ_[p]
  choose k z hkz using fun i : ι => FilteredPhiModule.exists_pow_p_mul_mem_zp (p := p) (bQ.repr v i)
  let K_sup : ℕ := Finset.univ.sup k
  refine ⟨K_sup, ∑ i : ι, ((p : ℤ_[p]) ^ (K_sup - k i) * z i) • b i, ?_⟩
  change (1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] (∑ i : ι, ((p : ℤ_[p]) ^ (K_sup - k i) * z i) • b i) =
    ((p : ℚ_[p]) ^ K_sup) • v
  conv_rhs => rw [← bQ.sum_repr v, Finset.smul_sum]
  rw [tmul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hle : k i ≤ K_sup := Finset.le_sup (f := k) (Finset.mem_univ i)
  rw [TensorProduct.tmul_smul, ← algebraMap_smul ℚ_[p], Module.Basis.baseChange_apply,
    TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_eq_mul, smul_eq_mul, mul_one, mul_one]
  congr 1
  calc algebraMap ℤ_[p] ℚ_[p] ((p : ℤ_[p]) ^ (K_sup - k i) * z i)
      = (p : ℚ_[p]) ^ (K_sup - k i) * algebraMap ℤ_[p] ℚ_[p] (z i) := by
          rw [map_mul, map_pow, map_natCast]
    _ = (p : ℚ_[p]) ^ (K_sup - k i) * ((p : ℚ_[p]) ^ (k i) * bQ.repr v i) := by rw [← hkz i]
    _ = (p : ℚ_[p]) ^ K_sup * bQ.repr v i := by rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]

set_option maxHeartbeats 1600000 in
/-- **Prescribed-Lattice Recovery:**
Starts from a crystalline `ℤ_[p]`-lattice `(L, ρ)` (`IsCrystalline (dualRep ρ)`) of arbitrary
finite rank `d = Fintype.card ι` over an unramified base `Γ`, and composes:
1. `FontaineWeakAdmissibility.Dcris.exists_isStronglyDivisible_of_isCrystalline`
   (producing a strongly divisible lattice `M₀ ⊂ D_cris(L^∨)`),
2. `InitialIntegralRealization.initialLattice_acrisIntegralLift_and_evalL_bijective`
   (constructing the full-rank `Γ`-stable initial lattice `L₀ ⊂ V = ℚ_[p] ⊗ L` and its explicit
   `AcrisIntegralLift` `lift₀` with bijective `eval_{L₀}`),
3. `PrescribedLatticeRealization.exists_rescaled_lattice_sandwich` +
   `InitialIntegralRealization.rescaled_initialLattice_realization`
   (rescaling `L₀' = p^{-b_scale} • L₀` so `p^n • L₀' ≤ L_in_V ≤ L₀'` while preserving bijectivity
   of `eval_{L₀'}`), and
4. `Ext1AndSubquotientClosure.exists_pulledBackAcrisIntegralLift_evalL_bijective_of_subquotientClosure`
   (pulling back the strict FL submodule `K ⊆ M₀' / p^n` to recover an explicit `AcrisIntegralLift`
   on the prescribed lattice `L_sub ≃ L` with bijective `evalL`).

### Hypotheses Taken as Parameters
The following steps are not established in this theorem; each enters as an explicit parameter:
- `hunram : IsUnramifiedBase (p := p) Γ` (for surjective `toGp` via
  `isUnramifiedBase_of_surjective_toGp`; unramified bases of general residue degree `f > 1` are
  treated in `O4UnramifiedComparison`).
- `hComp` : `B_cris`-comparison isomorphism `eComp` on the strongly divisible lattice `M₀`
  together with Galois/Frobenius/`B_max` compatibility and `hfil0` (coordinates in `BdRPlus`).
- `hbT` : rank-`d` `ℤ_[p]`-basis of `T_cris^*(M₀, A_cris)` (follows from `TcrisHom.basisOfCardModOne`
  given finite-level surjectivity `hsurj` and `Nat.card T_1 = p^d`; see
  `TcrisHom.basisOfCardModOne_unconditional` in `O3FiniteLevelRealization`).
- `hSub` : mod-`p^n` injectivity of `lift₀'.evalLMod n` (follows from `hbij₀'` + `hsurj'` via
  `AcrisIntegralLift.evalLMod_bijective_of_evalL_bijective_and_proj_surj`) and the strict FL
  submodule `K` realizing `L_sub / p^n L₀'` (follows from
  `TcrisHom.subquotient_closure_of_torsionDevissage` under `HasTorsionRankOneDevissage`, or from
  `TcrisHom.subquotient_closure_of_cyclicSimpleDevissage` provided mixed-weight simple-to-simple
  `UnramExt1Injective` holds over `k̄`). -/
theorem endToEnd_prescribedLattice_realization_of_isCrystalline
    {L : Type*} [AddCommGroup L] [Module ℤ_[p] L]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℤ_[p] L)
    (ρ : Representation ℤ_[p] Γ L)
    (hcris : IsCrystalline (p := p) (dualRep ρ))
    (hfil_zero : Dcris.hodgeFil (p := p) (dualRep ρ) 0 = ⊤)
    (hfil_top : Dcris.hodgeFil (p := p) (dualRep ρ) ((p - 1 : ℕ) : ℤ) = ⊥)
    (hunram : IsUnramifiedBase (p := p) Γ)
    [FiniteDimensional ℚ_[p] (Dcris (p := p) (dualRep ρ))]
    {d : ℕ} (hd : d = Fintype.card ι)
    -- Explicit hypothesis 1: `B_cris`-comparison isomorphism & `BdRPlus` integrality on `M₀`.
    (hComp : ∀ (M : Submodule ℤ_[p] (Dcris (p := p) (dualRep ρ)))
      (hM : IsStronglyDivisible (p := p) (dualRep ρ) (Dcris.toCoeffSubmodule (p := p) (dualRep ρ) M)),
      ∃ (eComp : (Bcris (p := p) ⊗[ℤ_[p]] hM.toFLModule.Carrier) ≃ₗ[Bcris (p := p)]
          (Bcris (p := p) ⊗[ℤ_[p]] Module.Dual ℤ_[p] L))
        (_heComp_gal : ∀ (g : Γ) (m : Dcris.toCoeffSubmodule (p := p) (dualRep ρ) M),
          TensorProduct.map (Bcris.galActHom (p := p) (toGp g)).toLinearMap (dualRep ρ g)
              (eComp ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] m)) =
            eComp ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] m))
        (_heComp_frob : ∀ m : Dcris.toCoeffSubmodule (p := p) (dualRep ρ) M,
          eComp ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]]
              (hM.toFLModule.divFrob 0 ⟨m, hM.fil_zero m.1 m.2⟩)) =
            TensorProduct.map (Bcris.frob (p := p)).toLinearMap LinearMap.id
              (eComp ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] m)))
        (_heComp_toBmax : ∀ m : Dcris.toCoeffSubmodule (p := p) (dualRep ρ) M,
          TensorProduct.map (Bcris.toBmax (p := p)).toLinearMap
              (LinearMap.id : Module.Dual ℤ_[p] L →ₗ[ℤ_[p]] Module.Dual ℤ_[p] L)
              (eComp ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] m)) = m.1.1)
        (_hfil0 : ∀ (f : TcrisHom hM.toFLModule
            ((AcrisPeriodTarget (p := p)).compGroupHom (toGp (Γ := Γ)))) (i : ι),
          ∃ x : BdRPlus (p := p),
            algebraMap (BdRPlus (p := p)) (BdR (p := p)) x =
              algebraMap (Bmax (p := p)) (BdR (p := p))
                (Bcris.toBmax (p := p) (hM.compToBcrisDual eComp f (b.dualBasis i)))),
        Nonempty (Module.Basis (Fin d) ℤ_[p]
          (TcrisHom hM.toFLModule ((AcrisPeriodTarget (p := p)).compGroupHom (toGp (Γ := Γ))))))
    -- Explicit hypothesis 2: mod-`p^n` injectivity of `evalLMod` + subquotient closure `K` on `M₀' / p^n`.
    (hSub : ∀ (L₀' : Submodule ℤ_[p] (ℚ_[p] ⊗[ℤ_[p]] L))
      (hL₀'_gal : ∀ (g : Γ) (v : ℚ_[p] ⊗[ℤ_[p]] L), v ∈ L₀' → rationalRep (p := p) ρ g v ∈ L₀')
      (L_sub : Submodule ℤ_[p] L₀')
      (_hL_sub_gal : ∀ (g : Γ) (x : L₀'), x ∈ L_sub → sublatticeRep (rationalRep (p := p) ρ) L₀' hL₀'_gal g x ∈ L_sub)
      (M₀' : @Submodule ℤ_[p] (Dcris (p := p) (dualRep (sublatticeRep (rationalRep (p := p) ρ) L₀' hL₀'_gal))) _ _
        (Dcris.moduleCoeff (p := p) (dualRep (sublatticeRep (rationalRep (p := p) ρ) L₀' hL₀'_gal))))
      (hM₀' : IsStronglyDivisible (p := p) (dualRep (sublatticeRep (rationalRep (p := p) ρ) L₀' hL₀'_gal)) M₀')
      (lift₀' : AcrisIntegralLift (p := p) (sublatticeRep (rationalRep (p := p) ρ) L₀' hL₀'_gal) hM₀')
      (n : ℕ),
      Function.Bijective lift₀'.evalL →
      (∀ x : L₀', ((p : ℤ_[p]) ^ n) • x ∈ L_sub) →
      Function.Injective (lift₀'.evalLMod n) ∧
        ∃ K : FLModule.StrictSubmodule (hM₀'.toFLModule.modPow hM₀'.sat_p_zp n),
          (TcrisHom.map ((AcrisModPeriodTargetQuot (p := p) n).compGroupHom (toGp (Γ := Γ))) K.mkQHom).range =
            ((L_sub.map (Submodule.mkQ (Ideal.span {(p : ℤ_[p]) ^ n} • (⊤ : Submodule ℤ_[p] L₀')))).toAddSubgroup.map
              (lift₀'.evalLMod n).toAddMonoidHom)) :
    ∃ (L₀' : Submodule ℤ_[p] (ℚ_[p] ⊗[ℤ_[p]] L))
      (hL₀'_gal : ∀ (g : Γ) (v : ℚ_[p] ⊗[ℤ_[p]] L), v ∈ L₀' → rationalRep (p := p) ρ g v ∈ L₀')
      (L_sub : Submodule ℤ_[p] L₀')
      (hL_sub_gal : ∀ (g : Γ) (x : L₀'), x ∈ L_sub →
        sublatticeRep (rationalRep (p := p) ρ) L₀' hL₀'_gal g x ∈ L_sub)
      (eL : L ≃ₗ[ℤ_[p]] L_sub)
      (M₀' : @Submodule ℤ_[p] (Dcris (p := p) (dualRep (sublatticeRep (rationalRep (p := p) ρ) L₀' hL₀'_gal))) _ _
        (Dcris.moduleCoeff (p := p) (dualRep (sublatticeRep (rationalRep (p := p) ρ) L₀' hL₀'_gal))))
      (hM₀' : IsStronglyDivisible (p := p) (dualRep (sublatticeRep (rationalRep (p := p) ρ) L₀' hL₀'_gal)) M₀')
      (lift₀' : AcrisIntegralLift (p := p) (sublatticeRep (rationalRep (p := p) ρ) L₀' hL₀'_gal) hM₀')
      (n : ℕ)
      (hpn : ∀ x : L₀', ((p : ℤ_[p]) ^ n) • x ∈ L_sub)
      (K' : StrictFLSubmodule hM₀'.toFLModule hM₀'.sat_p_zp n)
      (hK_dvd : ∀ (ℓ : L_sub) (d : Dcris (p := p) (dualRep (sublatticeRep (rationalRep (p := p) ρ) L₀' hL₀'_gal)))
        (hd : d ∈ K'.preimage),
        (p : Acris (p := p)) ^ n ∣
          evalAt (p := p) (Acris (p := p)) ℓ.1 (lift₀'.toAcrisTensor ⟨d, K'.preimage_le hd⟩)),
      (∀ (g : Γ) (x : L), sublatticeRep (sublatticeRep (rationalRep (p := p) ρ) L₀' hL₀'_gal) L_sub hL_sub_gal g (eL x) =
        eL (ρ g x)) ∧
      Function.Bijective
        (pulledBackAcrisIntegralLift (p := p)
          (sublatticeRep (rationalRep (p := p) ρ) L₀' hL₀'_gal) L_sub hL_sub_gal
          (b.map eL) lift₀' hpn K' hK_dvd).evalL := by
  -- Step 1: Fontaine Weak Admissibility + Laffaille ⇒ strongly divisible lattice `M₀ ⊂ D_cris(L^∨)`.
  obtain ⟨M, hM_sd, _⟩ :=
    Dcris.exists_isStronglyDivisible_of_isCrystalline (p := p) (dualRep ρ)
      hcris hfil_zero hfil_top hunram
  -- Step 2: Initial Integral Realization ⇒ full-rank `Γ`-stable `L₀ ⊂ V` with bijective `lift₀.evalL`.
  obtain ⟨eComp, heComp_gal, heComp_frob, heComp_toBmax, hfil0, ⟨bT⟩⟩ := hComp M hM_sd
  let L₀ : Submodule ℤ_[p] (ℚ_[p] ⊗[ℤ_[p]] L) :=
    hM_sd.initialLattice b eComp heComp_frob hfil0
  have hL₀_gal : ∀ (g : Γ) (v : ℚ_[p] ⊗[ℤ_[p]] L), v ∈ L₀ → rationalRep (p := p) ρ g v ∈ L₀ :=
    hM_sd.initialLattice_gal_stable b eComp heComp_gal heComp_frob hfil0
  obtain ⟨M₀_L₀, hM₀_L₀, lift₀, hbij₀, _, hfull₀, _⟩ :=
    initialLattice_acrisIntegralLift_and_evalL_bijective (p := p) b hM_sd eComp
      heComp_gal heComp_frob heComp_toBmax hfil0 hd bT
  -- Step 3: Lattice comparability (`p^n • L₀' ≤ L_in_V ≤ L₀'`) and rescaled realization on `L₀'`.
  let L_in_V : Submodule ℤ_[p] (ℚ_[p] ⊗[ℤ_[p]] L) :=
    LinearMap.range (latticeEmbedV (p := p) (L := L))
  have hfg₀ : L₀.FG := by
    let eL₀ := hM_sd.initialLatticeEquiv b eComp heComp_frob hfil0
    have : Module.Finite ℤ_[p] L₀ := Module.Finite.of_basis (bT.map eL₀)
    simpa using (Module.Finite.fg_top (R := ℤ_[p]) (M := L₀)).map L₀.subtype
  have hfg_L : L_in_V.FG := by
    have : L_in_V = Submodule.map (latticeEmbedV (p := p) (L := L)) ⊤ := LinearMap.range_eq_map _
    rw [this]
    exact (Module.Finite.of_basis b).fg_top.map (latticeEmbedV (p := p) (L := L))
  have hspan_L : ∀ v : ℚ_[p] ⊗[ℤ_[p]] L, ∃ k : ℕ, ((p : ℚ_[p]) ^ k) • v ∈ L_in_V :=
    latticeEmbedV_full_span (p := p) b
  obtain ⟨b_scale, n, hpn_le, hL_le⟩ :=
    exists_rescaled_lattice_sandwich (p := p) L₀ L_in_V hfg₀ hfg_L hfull₀ hspan_L
  let L₀' : Submodule ℤ_[p] (ℚ_[p] ⊗[ℤ_[p]] L) :=
    L₀.map ((LinearMap.lsmul ℚ_[p] (ℚ_[p] ⊗[ℤ_[p]] L) (((p : ℚ_[p]) ^ b_scale)⁻¹)).restrictScalars ℤ_[p])
  have hρV_Qp : ∀ (g : Γ) (q : ℚ_[p]) (v : ℚ_[p] ⊗[ℤ_[p]] L),
      rationalRep (p := p) ρ g (q • v) = q • rationalRep (p := p) ρ g v := by
    intro g q v
    induction v using TensorProduct.inductionOn with
    | tmul c x =>
      change (q * c) ⊗ₜ[ℤ_[p]] (ρ g x) = q • (c ⊗ₜ[ℤ_[p]] (ρ g x))
      rw [TensorProduct.smul_tmul', smul_eq_mul]
    | add v₁ v₂ hv₁ hv₂ => rw [smul_add, map_add, hv₁, hv₂, map_add, smul_add]
  have hL₀'_gal : ∀ (g : Γ) (v : ℚ_[p] ⊗[ℤ_[p]] L), v ∈ L₀' → rationalRep (p := p) ρ g v ∈ L₀' := by
    rintro g _ ⟨x, hx, rfl⟩
    exact ⟨rationalRep (p := p) ρ g x, hL₀_gal g x hx, (hρV_Qp g _ x).symm⟩
  obtain ⟨M₀', hM₀', lift₀', hbij₀'⟩ :=
    rescaled_initialLattice_realization (p := p) (rationalRep (p := p) ρ) hρV_Qp L₀ hL₀_gal
      lift₀ hbij₀ b_scale
  -- Identify `L_in_V` as a `Γ`-stable submodule `L_sub ⊆ L₀'` isomorphic to `L`.
  let L_sub : Submodule ℤ_[p] L₀' := L_in_V.comap L₀'.subtype
  have hL_sub_gal : ∀ (g : Γ) (x : L₀'), x ∈ L_sub →
      sublatticeRep (rationalRep (p := p) ρ) L₀' hL₀'_gal g x ∈ L_sub := by
    rintro g x ⟨ℓ, hℓ⟩
    refine ⟨ρ g ℓ, ?_⟩
    change (1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] (ρ g ℓ) = rationalRep (p := p) ρ g x.1
    have hx : x.1 = (1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] ℓ := hℓ.symm
    rw [hx]
    rfl
  have hpn : ∀ x : L₀', ((p : ℤ_[p]) ^ n) • x ∈ L_sub := by
    intro x
    exact hpn_le (Submodule.smul_mem_smul (Ideal.subset_span rfl) x.2)
  have h_embed_inj : Function.Injective (latticeEmbedV (p := p) (L := L)) :=
    latticeEmbedV_injective (p := p) b
  let eL : L ≃ₗ[ℤ_[p]] L_sub :=
    { toFun := fun ℓ => ⟨⟨latticeEmbedV (p := p) ℓ, hL_le ⟨ℓ, rfl⟩⟩, ⟨ℓ, rfl⟩⟩
      invFun := fun y => y.2.choose
      map_add' := fun ℓ₁ ℓ₂ => by
        apply Subtype.ext; apply Subtype.ext
        exact map_add (latticeEmbedV (p := p) (L := L)) ℓ₁ ℓ₂
      map_smul' := fun c ℓ => by
        apply Subtype.ext; apply Subtype.ext
        exact map_smul (latticeEmbedV (p := p) (L := L)) c ℓ
      left_inv := fun ℓ => h_embed_inj (Exists.choose_spec (⟨ℓ, rfl⟩ : latticeEmbedV (p := p) ℓ ∈ L_in_V))
      right_inv := fun y => by
        apply Subtype.ext; apply Subtype.ext
        exact y.2.choose_spec }
  have heL_gal : ∀ (g : Γ) (x : L),
      sublatticeRep (sublatticeRep (rationalRep (p := p) ρ) L₀' hL₀'_gal) L_sub hL_sub_gal g (eL x) =
        eL (ρ g x) := by
    intro g x
    apply Subtype.ext; apply Subtype.ext
    rfl
  -- Step 4: Subquotient closure ⇒ pulled-back `AcrisIntegralLift` on `L_sub ≃ L` with bijective `evalL`.
  obtain ⟨hmod_inj, K, hK_realizes⟩ :=
    hSub L₀' hL₀'_gal L_sub hL_sub_gal M₀' hM₀' lift₀' n hbij₀' hpn
  obtain ⟨K', hK_dvd, hbij_L⟩ :=
    exists_pulledBackAcrisIntegralLift_evalL_bijective_of_subquotientClosure (p := p)
      (sublatticeRep (rationalRep (p := p) ρ) L₀' hL₀'_gal) L_sub hL_sub_gal
      (b.map eL) lift₀' hpn hbij₀' hmod_inj K hK_realizes
  exact ⟨L₀', hL₀'_gal, L_sub, hL_sub_gal, eL, M₀', hM₀', lift₀', n, hpn, K', hK_dvd,
    heL_gal, hbij_L⟩

/-- **Specialization (`Γ` with surjective `toGp` + finite-level projection surjectivity):**
Derives `IsUnramifiedBase Γ` (via `isUnramifiedBase_of_surjective_toGp`) and `hmod_inj` (via
`AcrisIntegralLift.evalLMod_bijective_of_evalL_bijective_and_proj_surj`); the remaining hypotheses are
the `B_cris`-comparison data `hComp` and the strict FL submodule `K` realizing `L_sub / p^n L₀'`. -/
theorem endToEnd_prescribedLattice_realization_of_surjective_toGp
    {L : Type*} [AddCommGroup L] [Module ℤ_[p] L]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℤ_[p] L)
    (ρ : Representation ℤ_[p] Γ L)
    (hcris : IsCrystalline (p := p) (dualRep ρ))
    (hfil_zero : Dcris.hodgeFil (p := p) (dualRep ρ) 0 = ⊤)
    (hfil_top : Dcris.hodgeFil (p := p) (dualRep ρ) ((p - 1 : ℕ) : ℤ) = ⊥)
    (hsurj_toGp : Function.Surjective (OverGp.toGp (Γ := Γ) (p := p)))
    [FiniteDimensional ℚ_[p] (Dcris (p := p) (dualRep ρ))]
    {d : ℕ} (hd : d = Fintype.card ι)
    (hComp : ∀ (M : Submodule ℤ_[p] (Dcris (p := p) (dualRep ρ)))
      (hM : IsStronglyDivisible (p := p) (dualRep ρ) (Dcris.toCoeffSubmodule (p := p) (dualRep ρ) M)),
      ∃ (eComp : (Bcris (p := p) ⊗[ℤ_[p]] hM.toFLModule.Carrier) ≃ₗ[Bcris (p := p)]
          (Bcris (p := p) ⊗[ℤ_[p]] Module.Dual ℤ_[p] L))
        (_heComp_gal : ∀ (g : Γ) (m : Dcris.toCoeffSubmodule (p := p) (dualRep ρ) M),
          TensorProduct.map (Bcris.galActHom (p := p) (toGp g)).toLinearMap (dualRep ρ g)
              (eComp ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] m)) =
            eComp ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] m))
        (_heComp_frob : ∀ m : Dcris.toCoeffSubmodule (p := p) (dualRep ρ) M,
          eComp ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]]
              (hM.toFLModule.divFrob 0 ⟨m, hM.fil_zero m.1 m.2⟩)) =
            TensorProduct.map (Bcris.frob (p := p)).toLinearMap LinearMap.id
              (eComp ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] m)))
        (_heComp_toBmax : ∀ m : Dcris.toCoeffSubmodule (p := p) (dualRep ρ) M,
          TensorProduct.map (Bcris.toBmax (p := p)).toLinearMap
              (LinearMap.id : Module.Dual ℤ_[p] L →ₗ[ℤ_[p]] Module.Dual ℤ_[p] L)
              (eComp ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] m)) = m.1.1)
        (_hfil0 : ∀ (f : TcrisHom hM.toFLModule
            ((AcrisPeriodTarget (p := p)).compGroupHom (toGp (Γ := Γ)))) (i : ι),
          ∃ x : BdRPlus (p := p),
            algebraMap (BdRPlus (p := p)) (BdR (p := p)) x =
              algebraMap (Bmax (p := p)) (BdR (p := p))
                (Bcris.toBmax (p := p) (hM.compToBcrisDual eComp f (b.dualBasis i)))),
        Nonempty (Module.Basis (Fin d) ℤ_[p]
          (TcrisHom hM.toFLModule ((AcrisPeriodTarget (p := p)).compGroupHom (toGp (Γ := Γ))))))
    -- Finite-level projection surjectivity + strict FL submodule `K` realizing `L_sub / p^n L₀'`.
    (hProjAndK : ∀ (L₀' : Submodule ℤ_[p] (ℚ_[p] ⊗[ℤ_[p]] L))
      (hL₀'_gal : ∀ (g : Γ) (v : ℚ_[p] ⊗[ℤ_[p]] L), v ∈ L₀' → rationalRep (p := p) ρ g v ∈ L₀')
      (L_sub : Submodule ℤ_[p] L₀')
      (_hL_sub_gal : ∀ (g : Γ) (x : L₀'), x ∈ L_sub →
        sublatticeRep (rationalRep (p := p) ρ) L₀' hL₀'_gal g x ∈ L_sub)
      (M₀' : @Submodule ℤ_[p] (Dcris (p := p) (dualRep (sublatticeRep (rationalRep (p := p) ρ) L₀' hL₀'_gal))) _ _
        (Dcris.moduleCoeff (p := p) (dualRep (sublatticeRep (rationalRep (p := p) ρ) L₀' hL₀'_gal))))
      (hM₀' : IsStronglyDivisible (p := p) (dualRep (sublatticeRep (rationalRep (p := p) ρ) L₀' hL₀'_gal)) M₀')
      (lift₀' : AcrisIntegralLift (p := p) (sublatticeRep (rationalRep (p := p) ρ) L₀' hL₀'_gal) hM₀')
      (n : ℕ),
      (∀ k : ℕ, Function.Surjective
        (TcrisHom.projAcrisMod (p := p) (Γ := Γ) hM₀'.toFLModule (Nat.le_succ k))) ∧
      ∃ K : FLModule.StrictSubmodule (hM₀'.toFLModule.modPow hM₀'.sat_p_zp n),
        (TcrisHom.map ((AcrisModPeriodTargetQuot (p := p) n).compGroupHom (toGp (Γ := Γ))) K.mkQHom).range =
          ((L_sub.map (Submodule.mkQ (Ideal.span {(p : ℤ_[p]) ^ n} • (⊤ : Submodule ℤ_[p] L₀')))).toAddSubgroup.map
            (lift₀'.evalLMod n).toAddMonoidHom)) :
    ∃ (L₀' : Submodule ℤ_[p] (ℚ_[p] ⊗[ℤ_[p]] L))
      (hL₀'_gal : ∀ (g : Γ) (v : ℚ_[p] ⊗[ℤ_[p]] L), v ∈ L₀' → rationalRep (p := p) ρ g v ∈ L₀')
      (L_sub : Submodule ℤ_[p] L₀')
      (hL_sub_gal : ∀ (g : Γ) (x : L₀'), x ∈ L_sub →
        sublatticeRep (rationalRep (p := p) ρ) L₀' hL₀'_gal g x ∈ L_sub)
      (eL : L ≃ₗ[ℤ_[p]] L_sub)
      (M₀' : @Submodule ℤ_[p] (Dcris (p := p) (dualRep (sublatticeRep (rationalRep (p := p) ρ) L₀' hL₀'_gal))) _ _
        (Dcris.moduleCoeff (p := p) (dualRep (sublatticeRep (rationalRep (p := p) ρ) L₀' hL₀'_gal))))
      (hM₀' : IsStronglyDivisible (p := p) (dualRep (sublatticeRep (rationalRep (p := p) ρ) L₀' hL₀'_gal)) M₀')
      (lift₀' : AcrisIntegralLift (p := p) (sublatticeRep (rationalRep (p := p) ρ) L₀' hL₀'_gal) hM₀')
      (n : ℕ)
      (hpn : ∀ x : L₀', ((p : ℤ_[p]) ^ n) • x ∈ L_sub)
      (K' : StrictFLSubmodule hM₀'.toFLModule hM₀'.sat_p_zp n)
      (hK_dvd : ∀ (ℓ : L_sub) (d : Dcris (p := p) (dualRep (sublatticeRep (rationalRep (p := p) ρ) L₀' hL₀'_gal)))
        (hd : d ∈ K'.preimage),
        (p : Acris (p := p)) ^ n ∣
          evalAt (p := p) (Acris (p := p)) ℓ.1 (lift₀'.toAcrisTensor ⟨d, K'.preimage_le hd⟩)),
      (∀ (g : Γ) (x : L), sublatticeRep (sublatticeRep (rationalRep (p := p) ρ) L₀' hL₀'_gal) L_sub hL_sub_gal g (eL x) =
        eL (ρ g x)) ∧
      Function.Bijective
        (pulledBackAcrisIntegralLift (p := p)
          (sublatticeRep (rationalRep (p := p) ρ) L₀' hL₀'_gal) L_sub hL_sub_gal
          (b.map eL) lift₀' hpn K' hK_dvd).evalL := by
  refine endToEnd_prescribedLattice_realization_of_isCrystalline (p := p) b ρ hcris hfil_zero
    hfil_top (isUnramifiedBase_of_surjective_toGp hsurj_toGp) hd hComp ?_
  intro L₀' hL₀'_gal L_sub hL_sub_gal M₀' hM₀' lift₀' n hbij₀' _
  obtain ⟨hproj_surj, K, hK_real⟩ :=
    hProjAndK L₀' hL₀'_gal L_sub hL_sub_gal M₀' hM₀' lift₀' n
  have hmod_bij := AcrisIntegralLift.evalLMod_bijective_of_evalL_bijective_and_proj_surj
    (p := p) lift₀' hbij₀' hproj_surj n
  exact ⟨hmod_bij.1, K, hK_real⟩

end EndToEndPrescribedLatticeBridge

/-! ============================================================================================
## Section 3: The Case `v = 0` of `New.Selmer.normLength_dualDefect_le_of_noMultipleNear`
============================================================================================ -/

section IsolatedShadowReplacement

attribute [local instance] padicIntZModPowAlgebra

/-- Helper: an open embedding `toGp : Γ →* Gp ℓ` into the topological group `Gp ℓ`
makes `Γ` a topological group (`IsTopologicalGroup Γ`). -/
private lemma isTopologicalGroup_of_isOpenEmbedding_toGp {ℓ : ℕ} [ThePrime ℓ]
    {Γ : Type} [Group Γ] [OverGp Γ ℓ] [TopologicalSpace Γ]
    (h_open : Topology.IsOpenEmbedding (toGp : Γ → Gp ℓ)) :
    IsTopologicalGroup Γ where
  continuous_mul := by
    rw [h_open.isInducing.continuous_iff]
    have hcomp : (⇑(toGp : Γ →* Gp ℓ) ∘ fun p : Γ × Γ => p.1 * p.2) =
        (fun p : Gp ℓ × Gp ℓ => p.1 * p.2) ∘ Prod.map toGp toGp := by
      funext p; simp [map_mul]
    rw [hcomp]
    exact continuous_mul.comp (h_open.continuous.prodMap h_open.continuous)
  continuous_inv := by
    rw [h_open.isInducing.continuous_iff]
    have hcomp : (⇑(toGp : Γ →* Gp ℓ) ∘ fun g : Γ => g⁻¹) = (fun x : Gp ℓ => x⁻¹) ∘ toGp := by
      funext g; simp [map_inv]
    rw [hcomp]
    exact continuous_inv.comp h_open.continuous

/-- **Fontaine–Laffaille Cup-Product Vanishing Witness over a Coefficient Extension `O ≤ O'`:**
Bundles the Fontaine–Laffaille realization data for a single crystalline pairing
`(Y, L, P, y, x)` (over an arbitrary finite coefficient extension `O' ≥ O`, allowing arbitrary
unramified residue degree `f ≥ 1` and Lubin–Tate twist characters from `LubinTateColemanPeriod`):
1. A finite coefficient ring extension `O' : CoeffRing ℓ` with `O ≤ O'`,
2. A `RepairedFLPullbackRealization` over `ZMod (ℓ ^ P.exponent)` for the base-changed pairing
   `P'` and cocycles `y', x'` along the canonical `O`-linear retraction `r : O' →ₗ[O] O`
   (`CoeffRing.exists_retraction_of_le`), and
3. Local constancy `hloc_W` scoped to the 3-step tower `T.W`. -/
def HasFLCupVanishingRealization {ℓ : ℕ} [ThePrime ℓ] {Γ : Type} [Group Γ] [OverGp Γ ℓ]
    [TopologicalSpace Γ] {O : CoeffRing ℓ} {Y L : GalLattice O Γ}
    (P : Pairing Y L) (y : Γ → Y.Carrier) (x : Γ → L.Carrier) : Prop :=
  ∃ (O' : CoeffRing ℓ) (hle : O ≤ O'),
    letI : Algebra O O' := (Subalgebra.inclusion hle).toAlgebra
    letI : IsScalarTower ℤ_[ℓ] O O' := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    ∀ (r : O' →ₗ[O] O) (_ : r 1 = 1),
      let P' := baseChangePairingOfRetraction (p := ℓ) O' r P
      let y' := baseChangeCocycle (p := ℓ) O' y
      let x' := baseChangeCocycle (p := ℓ) O' x
      ∃ (R_fl : RepairedFLPullbackRealization.{0, 0} (ZMod (ℓ ^ P'.exponent)) P' y' x'
          ((AcrisModPeriodTargetZMod (p := ℓ) P'.exponent).compGroupHom toGp)),
        ∀ (T : ThreeStepFLPullbackTower R_fl.S₁ R_fl.ψ R_fl.S₂)
          (w₀ : TcrisHom T.W ((AcrisModPeriodTargetZMod (p := ℓ) P'.exponent).compGroupHom toGp)),
          TcrisHom.map ((AcrisModPeriodTargetZMod (p := ℓ) P'.exponent).compGroupHom toGp)
              T.seqLeft.ι w₀ = R_fl.w₁ →
            IsLocallyConstant (fun g : Γ =>
              TcrisHom.rep T.W ((AcrisModPeriodTargetZMod (p := ℓ) P'.exponent).compGroupHom toGp) g w₀)

/-- **Cup-Product Vanishing via Fontaine–Laffaille Theory (`CoefficientDescentAndPairing` +
`SemanticRepairs` + `YonedaVanishing`):**
Given crystalline lattices `Y, L` (`IsPotentiallyCrystalline`), a pairing `P : Pairing Y L`,
crystalline cocycles `y ∈ crysCocycles Y.ρ` and `x ∈ crysCocycles L.ρ`, and a Fontaine–Laffaille
realization `HasFLCupVanishingRealization P y x`, proves `P.IsCupCoboundary y x`
with no Kummer charts. -/
theorem shadow_isCupCoboundary_of_fl {ℓ : ℕ} [ThePrime ℓ] {Γ : Type} [Group Γ] [OverGp Γ ℓ]
    [TopologicalSpace Γ] {O : CoeffRing ℓ}
    (h_open : Topology.IsOpenEmbedding (toGp : Γ → Gp ℓ))
    {Y L : GalLattice O Γ}
    (hY_pc : IsPotentiallyCrystalline Y.ρ) (hL_pc : IsPotentiallyCrystalline L.ρ)
    (P : Pairing Y L) {y : Γ → Y.Carrier} {x : Γ → L.Carrier}
    (hy : y ∈ crysCocycles Y.ρ) (hx : x ∈ crysCocycles L.ρ)
    (h_fl : HasFLCupVanishingRealization P y x) :
    P.IsCupCoboundary y x := by
  let _ : IsTopologicalGroup Γ := isTopologicalGroup_of_isOpenEmbedding_toGp h_open
  rcases h_fl with ⟨O', hle, hR⟩
  let _ : Algebra O O' := (Subalgebra.inclusion hle).toAlgebra
  let _ : IsScalarTower ℤ_[ℓ] O O' := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  obtain ⟨r, hr1⟩ := CoeffRing.exists_retraction_of_le (p := ℓ) hle
  obtain ⟨R_fl, hloc_W⟩ := hR r hr1
  have hy'_cocycle : ∀ g h : Γ,
      baseChangeCocycle (p := ℓ) O' y (g * h) =
        baseChangeCocycle (p := ℓ) O' y g +
          (baseChangeLattice (p := ℓ) O' Y).ρ g (baseChangeCocycle (p := ℓ) O' y h) := by
    intro g h
    change (1 : (O' : Type)) ⊗ₜ[O] y (g * h) =
      (1 : (O' : Type)) ⊗ₜ[O] y g + (baseChangeLattice (p := ℓ) O' Y).ρ g ((1 : (O' : Type)) ⊗ₜ[O] y h)
    rw [crysCocycles_isCocycle hy g h, TensorProduct.tmul_add, baseChangeLattice_rho_tmul]
  have hx'_cocycle : ∀ g h : Γ,
      baseChangeCocycle (p := ℓ) O' x (g * h) =
        baseChangeCocycle (p := ℓ) O' x g +
          (baseChangeLattice (p := ℓ) O' L).ρ g (baseChangeCocycle (p := ℓ) O' x h) := by
    intro g h
    change (1 : (O' : Type)) ⊗ₜ[O] x (g * h) =
      (1 : (O' : Type)) ⊗ₜ[O] x g + (baseChangeLattice (p := ℓ) O' L).ρ g ((1 : (O' : Type)) ⊗ₜ[O] x h)
    rw [crysCocycles_isCocycle hx g h, TensorProduct.tmul_add, baseChangeLattice_rho_tmul]
  have hdiag_cont : Continuous (fun g : Γ =>
      zmodPowToUnits (baseChangePairingOfRetraction (p := ℓ) O' r P).exponent
        ((baseChangePairingOfRetraction (p := ℓ) O' r P).modPairing
          (baseChangeCocycle (p := ℓ) O' y g)
          (baseChangeCocycle (p := ℓ) O' x g))) := by
    have hfun : (fun g : Γ =>
        zmodPowToUnits (baseChangePairingOfRetraction (p := ℓ) O' r P).exponent
          ((baseChangePairingOfRetraction (p := ℓ) O' r P).modPairing
            (baseChangeCocycle (p := ℓ) O' y g)
            (baseChangeCocycle (p := ℓ) O' x g))) =
        (fun g : Γ => zmodPowToUnits P.exponent (P.modPairing (y g) (x g))) := by
      funext g
      change zmodPowToUnits P.exponent
        ((baseChangePairingOfRetraction (p := ℓ) O' r P).modPairing
          ((1 : (O' : Type)) ⊗ₜ[O] y g) ((1 : (O' : Type)) ⊗ₜ[O] x g)) = _
      rw [baseChangePairingOfRetraction_modPairing (p := ℓ) r hr1 P]
    rw [hfun]
    exact crysCocycles_modPairing_diag_continuous (p := ℓ) h_open hY_pc hL_pc P hy hx
  have hcup' : (baseChangePairingOfRetraction (p := ℓ) O' r P).IsCupCoboundary
      (baseChangeCocycle (p := ℓ) O' y) (baseChangeCocycle (p := ℓ) O' x) :=
    isCupCoboundary_of_repairedAcrisModZMod (p := ℓ)
      (baseChangePairingOfRetraction (p := ℓ) O' r P)
      hy'_cocycle hx'_cocycle hdiag_cont R_fl hloc_W
  exact isCupCoboundary_descent_of_retraction (p := ℓ) r hr1 P y x hcup'

open scoped Classical in
/-- **Vanishing of the Dual Defect (`v = 0`, `2 * b < ℓ`), the Case of
`New.Selmer.normLength_dualDefect_le_of_noMultipleNear` in `CrystallineCocycles.lean`:**
Under the `v = 0` hypotheses of `New.Selmer.normLength_dualDefect_le_of_noMultipleNear`
(`ShadowCrystallineSizes`, `h_seven : 7 ≤ ℓ`, `h_open`, `hL : InClass ⊤ ⊥ U' L`, `ShadowFitsWindows`,
`ShadowHasFewLowJumps ∨ ...`, `h_loss : 2 * b < ℓ`) and the explicit Fontaine–Laffaille realization
hypothesis `h_fl` (whose premise is the Fontaine–Laffaille weight range
`b + δ + W + 2 * η + 1 ≤ ℓ - 2`, given by `shadow_weight_spread_le_sub_two`), proves:
  `dualDefect (InClass ⊤ ⊥ U) L = 0`
for arbitrary finite rank `d = Module.finrank O L` and arbitrary unramified residue degree `f ≥ 1`,
without using `CupOrthogonalityBounds`, `CupProductBound`, `KummerChartExistence`, or
`CrystallineCocycles`. -/
theorem shadow_dualDefect_eq_zero_of_two_mul_lt {ℓ : ℕ} [ThePrime ℓ] [Γ : GroupOverGp ℓ]
    [TopologicalSpace Γ] {O : CoeffRing ℓ} {L : GalLattice O Γ}
    {Q m h μ G b δ η W : ℕ}
    {th : (O →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) → Prop} {ε : (O →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) → ℤˣ}
    {U U' : (O →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) → Finset ℤ}
    (h_sizes : ShadowCrystallineSizes Q m h G b δ η W)
    (_h_seven : 7 ≤ ℓ)
    (h_open : Topology.IsOpenEmbedding Γ.overGp.toGp)
    (hL : InClass ⊤ ⊥ U' L)
    (_hU : ∀ g : O →ₐ[ℤ_[ℓ]] ℂ_[ℓ], ShadowFitsWindows η (-ε g) ((if th g then b else G) + δ) W (U g))
    (_hU' : ∀ g : O →ₐ[ℤ_[ℓ]] ℂ_[ℓ], ShadowFitsWindows η (ε g) ((if th g then b else G) + δ) W (U' g))
    (_h_jumps : ShadowHasFewLowJumps L h μ η U U' ∨ ∀ g : O →ₐ[ℤ_[ℓ]] ℂ_[ℓ], U' g ⊆ Finset.Icc (-η : ℤ) 0)
    (h_loss : 2 * b < ℓ)
    (h_fl : b + δ + W + 2 * η + 1 ≤ ℓ - 2 →
      ∀ (Y : GalLattice O Γ) (P : Pairing Y L),
        InClass ⊤ ⊥ U Y →
        ∀ y ∈ crysCocycles Y.ρ, ∀ x ∈ crysCocycles L.ρ,
          HasFLCupVanishingRealization P y x) :
    dualDefect (InClass ⊤ ⊥ U) L = 0 := by
  have hspread : b + δ + W + 2 * η + 1 ≤ ℓ - 2 :=
    shadow_weight_spread_le_sub_two h_sizes h_loss
  rw [dualDefect_eq_zero_iff]
  intro x hx Y P hY y hy
  exact shadow_isCupCoboundary_of_fl h_open hY.isPotentiallyCrystalline
    hL.isPotentiallyCrystalline P hy hx (h_fl hspread Y P hY y hy x hx)

open scoped Classical in
/-- **Normalized Defect Bound (`v = 0`, `2 * b < ℓ`), the Bound of
`New.Selmer.normLength_dualDefect_le_of_noMultipleNear` (`CrystallineCocycles.lean`):**
Deduces `O.normLength (dualDefect (InClass ⊤ ⊥ U) L) ≤ Γ.overGp.toGp.range.index * y` directly
from `shadow_dualDefect_eq_zero_of_two_mul_lt`. -/
theorem shadow_normLength_dualDefect_le_of_v_eq_zero {ℓ : ℕ} [ThePrime ℓ] [Γ : GroupOverGp ℓ]
    [TopologicalSpace Γ] {O : CoeffRing ℓ} {L : GalLattice O Γ}
    {Q m h μ G b δ η W K : ℕ}
    {th : (O →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) → Prop} {ε : (O →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) → ℤˣ}
    {U U' : (O →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) → Finset ℤ}
    (h_sizes : ShadowCrystallineSizes Q m h G b δ η W)
    (h_seven : 7 ≤ ℓ)
    (h_open : Topology.IsOpenEmbedding Γ.overGp.toGp)
    (hL : InClass ⊤ ⊥ U' L)
    (hU : ∀ g : O →ₐ[ℤ_[ℓ]] ℂ_[ℓ], ShadowFitsWindows η (-ε g) ((if th g then b else G) + δ) W (U g))
    (hU' : ∀ g : O →ₐ[ℤ_[ℓ]] ℂ_[ℓ], ShadowFitsWindows η (ε g) ((if th g then b else G) + δ) W (U' g))
    (h_jumps : ShadowHasFewLowJumps L h μ η U U' ∨ ∀ g : O →ₐ[ℤ_[ℓ]] ℂ_[ℓ], U' g ⊆ Finset.Icc (-η : ℤ) 0)
    (h_loss : 2 * b < ℓ)
    (h_fl : b + δ + W + 2 * η + 1 ≤ ℓ - 2 →
      ∀ (Y : GalLattice O Γ) (P : Pairing Y L),
        InClass ⊤ ⊥ U Y →
        ∀ y ∈ crysCocycles Y.ρ, ∀ x ∈ crysCocycles L.ρ,
          HasFLCupVanishingRealization P y x)
    {y : NNReal} (_hy : (10 ^ 5 * (Module.finrank O L * (K * m) + μ * 0) : ℕ) ≤ y) :
    O.normLength (dualDefect (InClass ⊤ ⊥ U) L) ≤ Γ.overGp.toGp.range.index * y := by
  have h_vanish : dualDefect (InClass ⊤ ⊥ U) L = 0 :=
    shadow_dualDefect_eq_zero_of_two_mul_lt h_sizes h_seven h_open hL hU hU' h_jumps h_loss h_fl
  simp [h_vanish]

end IsolatedShadowReplacement

/-! ============================================================================================
## Section 4: The Downstream Bound
============================================================================================ -/

section PrivateShadowIntegrationTest

open scoped Classical in
/-- **The Downstream Bound with Zero Defect (`shadow_downstream_bound_zero_defect`):**
The downstream inequality of `CrystallineCocycles.lean`
  `O.normLength (dualDefect (InClass ⊤ ⊥ U) L) ≤ Γ.overGp.toGp.range.index * y`
(for any `y ≥ 10^5 * (finrank O L * (K * m) + μ * 0)`) follows from
`shadow_dualDefect_eq_zero_of_two_mul_lt`, for rank `d = finrank O L` with `1 ≤ d ≤ 6 * 3^(e+1)`
(hypothesis `_h_rank_range`) and arbitrary unramified residue degree `f ≥ 1`. The statement
also contains the weight spread `b + δ + W + 2 * η + 1 ≤ ℓ - 2` and, for every `a : Fin f → ℤ`, a
crystalline character `ψ : Γ →* (WittFq f)ˣ` with jumps `a j` (the Lubin–Tate twist character from
`LubinTateColemanPeriod`). The proof does not use `CrystallineCocycles.lean` or any Kummer-chart
module. -/
theorem shadow_downstream_bound_zero_defect {ℓ : ℕ} [ThePrime ℓ] [Γ : GroupOverGp ℓ]
    [TopologicalSpace Γ] {O : CoeffRing ℓ} {L : GalLattice O Γ}
    {Q m h μ G b δ η W K e : ℕ} {f : ℕ+}
    (_h_rank_range : 1 ≤ Module.finrank O L ∧ Module.finrank O L ≤ 6 * 3 ^ (e + 1))
    (hfix : ∀ (g : Γ) (r : WittFq f), toGp g • wittFqEmb f r = wittFqEmb f r)
    {th : (O →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) → Prop} {ε : (O →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) → ℤˣ}
    {U U' : (O →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) → Finset ℤ}
    (h_sizes : ShadowCrystallineSizes Q m h G b δ η W)
    (h_seven : 7 ≤ ℓ)
    (h_open : Topology.IsOpenEmbedding Γ.overGp.toGp)
    (hL : InClass ⊤ ⊥ U' L)
    (hU : ∀ g : O →ₐ[ℤ_[ℓ]] ℂ_[ℓ], ShadowFitsWindows η (-ε g) ((if th g then b else G) + δ) W (U g))
    (hU' : ∀ g : O →ₐ[ℤ_[ℓ]] ℂ_[ℓ], ShadowFitsWindows η (ε g) ((if th g then b else G) + δ) W (U' g))
    (h_jumps : ShadowHasFewLowJumps L h μ η U U' ∨ ∀ g : O →ₐ[ℤ_[ℓ]] ℂ_[ℓ], U' g ⊆ Finset.Icc (-η : ℤ) 0)
    (h_loss : 2 * b < ℓ)
    (h_fl : b + δ + W + 2 * η + 1 ≤ ℓ - 2 →
      ∀ (Y : GalLattice O Γ) (P : Pairing Y L),
        InClass ⊤ ⊥ U Y →
        ∀ y ∈ crysCocycles Y.ρ, ∀ x ∈ crysCocycles L.ρ,
          HasFLCupVanishingRealization P y x)
    {y : NNReal} (hy : (10 ^ 5 * (Module.finrank O L * (K * m) + μ * 0) : ℕ) ≤ y) :
    O.normLength (dualDefect (InClass ⊤ ⊥ U) L) ≤ Γ.overGp.toGp.range.index * y ∧
      b + δ + W + 2 * η + 1 ≤ ℓ - 2 ∧
      (∀ a : Fin f.val → ℤ,
        ∃ ψ : Γ →* (WittFq f)ˣ,
          IsCrystalline (charRep ψ) ∧
          ∀ j : Fin f.val, HasJumps (charRep ψ) (wittFqEmbAt f j) {a j}) := by
  refine ⟨shadow_normLength_dualDefect_le_of_v_eq_zero h_sizes h_seven h_open hL hU hU' h_jumps
    h_loss h_fl hy, shadow_weight_spread_le_sub_two h_sizes h_loss, ?_⟩
  intro a
  exact exists_prescribed_weight_crystalline_char_wittFq f hfix a

end PrivateShadowIntegrationTest

end New.Congruences.FontaineLaffaille
