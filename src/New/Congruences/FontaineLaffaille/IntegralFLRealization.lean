/-
Copyright (c) 2026 Park Junhu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Park Junhu
-/
import New.Congruences.FontaineLaffaille.StronglyDivisibleLattice

/-!
# Integral Crystalline Realization of a Prescribed Lattice (Fontaine–Laffaille 1982, Theorem 8.4)

Formalizes the integral realization of a prescribed `Γ`-stable finite free `ℤ_[p]`-lattice `L`
with crystalline representation `ρ` in the Fontaine–Laffaille weight range `[0, p - 2]`:

1. **Contragredient (Dual) Representation & Canonical `A_cris`-Integral Submodule `M_int(L)`**:
   - `dualRep ρ`: contragredient representation `(dualRep ρ g φ) ℓ = φ (ρ g⁻¹ ℓ)` on `L^∨`,
     with contravariant functoriality `dualRep_dualMap_equivariant`.
   - `evalAt A ℓ : A ⊗[ℤ_[p]] L^∨ →ₗ[A] A`, commuting with base change, Galois action, and Frobenius.
   - `Dcris.acrisIntegralSubmodule ρ`: the canonical `A_cris`-integral submodule
     `M_int(L) = {x ∈ D_cris(L^∨) | x ∈ im(A_cris ⊗ L^∨ → B_max ⊗ L^∨)} ⊂ D_cris(L^∨)`.
   - `AcrisIntegralLift ρ hM`: an integral `A_cris`-comparison lift for a strongly divisible
     lattice `M ⊂ D_cris(L^∨)` (recording `M →ₗ[ℤ_[p]] A_cris ⊗ L^∨`, compatibility with `B_max`,
     `Γ`-invariance, and Frobenius compatibility; filtration preservation in `A_cris.pdFil i` is
     deduced from `Dcris.hodgeFil`, `BdRPlus.associated_xi_tPeriod`, and
     `Acris.pdFil_eq_fil`).

2. **Direct Integral Realization `eval_L` and Mod-`p^n` Reduction `eval_{L, n}`**:
   - `AcrisIntegralLift.evalL : L →ₗ[ℤ_[p]] T_cris^*(M, A_cris)` sending `ℓ ↦ (m ↦ ⟨lift m, ℓ⟩)`.
   - Proves well-definedness (filtration preservation and divided Frobenius compatibility),
     covariant `Γ`-equivariance (`evalL_galAct`), and compatibility with reduction modulo `p^n`
     (`evalLMod`, `evalLMod_galAct`, `evalLMod_comm_reduce`).
   - Constructs the torsion period target `AcrisModPeriodTargetQuot n` over `ℤ_[p] / p^n` and
     proves the `Γ`-equivariant invariance isomorphism
     `TcrisHom.modPowEquiv : T_cris^*(M / p^n, A_cris / p^n) ≃ₗ[ℤ_[p]] T_cris^*(M, A_cris / p^n)`.

3. **Compatibility with `IsStronglyDivisible.compToBcrisLattice` & Injectivity**:
   - Proves `AcrisIntegralLift.compToBcrisLattice_evalL`: the composite
     `L —eval_L→ T_cris^*(M, A_cris) —compToBcrisLattice→ B_cris ⊗ L` equals `ℓ ↦ 1 ⊗ₜ ℓ`.
   - Deduces `AcrisIntegralLift.evalL_injective`: `eval_L` is injective for every finite free
     lattice `L` with a compatible `B_cris`-comparison isomorphism `B_cris ⊗ M ≃ B_cris ⊗ L^∨`.
   - Proves exact saturation criteria (`evalL_bijective_iff_range_compToBcrisLattice`,
     `evalLMod_bijective_of_evalL_bijective`, `TcrisHom.reduceAcrisToMod_surjective_and_ker_of_devissage`)
     showing when `compToBcrisLattice` lands in `1 ⊗ L` and induces `L / p^n ≃ T_cris^*(M / p^n)`.

4. **Fontaine–Laffaille Theorem 8.4 — Integral & Mod-`p^n` Bijectivity and Extension Compatibility**:
   - **(a) Rank-1 crystalline lattices `ℤ_[p](r)` (`0 ≤ r < p - 1`)**: constructs the concrete
     strongly divisible lattice `rankOneStronglyDivisible r hr ⊂ D_cris(dualRep (cyclotomicRep r))`,
     its `AcrisIntegralLift`, and proves `eval_L` and `eval_{L, n}` are `Gp p`-equivariant
     isomorphisms.
   - **(b) Extensions `0 → L₁ → L → L₂ → 0` (`evalL_natural`, `evalLMod_natural`,
     `evalL_bijective_of_ext`, `evalLMod_bijective_of_ext`)**: proves compatibility of `eval_L`
     and `eval_{L, n}` with short exact sequences (respecting contravariance `M₂ ↪ M ↠ M₁`), and
     propagates bijectivity via the Short Five Lemma and exactness of `T_cris^*`.
   - **(c) General saturated strongly divisible lattices** with rank-1 dévissage.

5. **Concrete Nonzero Examples**:
   - Non-vacuity on rank-1 lattices `ℤ_[p](r)` (`rankOneStronglyDivisibleSubmodule_nontrivial`,
     `rankOneAcrisIntegralLift_evalLMod_one_ne_zero`, `rankOne_compToBcrisLattice_evalL_one`).
-/

noncomputable section

set_option synthInstance.maxHeartbeats 80000

namespace New.Congruences.FontaineLaffaille

open New New.Period New.Lift New.Variety Submodule TensorProduct

/-! ============================================================================================
## Section 1: Contragredient Representation, Evaluation Pairing, and `M_int(L)`
============================================================================================ -/

section DualRepAndPairing

variable {R : Type*} [CommRing R] {Γ : Type*} [Group Γ]

/-- **Contragredient (Dual) Representation** on `L^∨ = Module.Dual R L`:
`(dualRep ρ g φ) ℓ = φ (ρ g⁻¹ ℓ)`. -/
def dualRep {L : Type*} [AddCommGroup L] [Module R L]
    (ρ : Representation R Γ L) : Representation R Γ (Module.Dual R L) where
  toFun g := (ρ g⁻¹).dualMap
  map_one' := by
    ext φ ℓ
    change φ (ρ (1 : Γ)⁻¹ ℓ) = φ ℓ
    simp
  map_mul' g₁ g₂ := by
    ext φ ℓ
    change φ (ρ (g₁ * g₂)⁻¹ ℓ) = φ (ρ g₂⁻¹ (ρ g₁⁻¹ ℓ))
    rw [mul_inv_rev, map_mul]
    rfl

@[simp]
lemma dualRep_apply {L : Type*} [AddCommGroup L] [Module R L]
    (ρ : Representation R Γ L) (g : Γ) (φ : Module.Dual R L) (ℓ : L) :
    dualRep ρ g φ ℓ = φ (ρ g⁻¹ ℓ) := rfl

/-- Contravariant functoriality of `dualRep`: a `Γ`-equivariant map `u : L₁ →ₗ[R] L₂`
induces a `Γ`-equivariant map `u.dualMap : L₂^∨ →ₗ[R] L₁^∨`. -/
lemma dualRep_dualMap_equivariant {L₁ L₂ : Type*} [AddCommGroup L₁] [Module R L₁]
    [AddCommGroup L₂] [Module R L₂]
    {ρ₁ : Representation R Γ L₁} {ρ₂ : Representation R Γ L₂}
    (u : L₁ →ₗ[R] L₂) (hu : ∀ (g : Γ) (x : L₁), u (ρ₁ g x) = ρ₂ g (u x))
    (g : Γ) (φ : Module.Dual R L₂) :
    u.dualMap (dualRep ρ₂ g φ) = dualRep ρ₁ g (u.dualMap φ) := by
  ext x
  change φ (ρ₂ g⁻¹ (u x)) = φ (u (ρ₁ g⁻¹ x))
  rw [hu g⁻¹ x]

end DualRepAndPairing

section EvalPairing

variable {p : ℕ} [hp : ThePrime p]

/-- View an element of `((AcrisPeriodTarget).compGroupHom toGp).Carrier` directly as `Acris`. -/
private def asAcris' {Γ : Type*} [Group Γ] [OverGp Γ p]
    (x : ((AcrisPeriodTarget (p := p)).compGroupHom (toGp (Γ := Γ))).Carrier) : Acris (p := p) := x

/-- Canonical `A`-linear evaluation map `A ⊗[ℤ_[p]] L^∨ →ₗ[A] A` at an element `ℓ : L`,
sending `a ⊗ φ ↦ (φ ℓ) • a`. -/
def evalAt (A : Type*) [CommRing A] [Algebra ℤ_[p] A]
    {L : Type*} [AddCommGroup L] [Module ℤ_[p] L] (ℓ : L) :
    (A ⊗[ℤ_[p]] Module.Dual ℤ_[p] L) →ₗ[A] A :=
  AlgebraTensorModule.lift
    { toFun := fun a =>
        { toFun := fun φ => (φ ℓ) • a
          map_add' := fun φ₁ φ₂ => by simp [add_smul]
          map_smul' := fun c φ => by simp [mul_smul] }
      map_add' := fun a₁ a₂ => LinearMap.ext fun φ => smul_add (φ ℓ) a₁ a₂
      map_smul' := fun c a => LinearMap.ext fun φ => by
        change (φ ℓ) • (c * a) = c * ((φ ℓ) • a)
        rw [Algebra.smul_def, Algebra.smul_def]
        ring }

@[simp]
lemma evalAt_tmul (A : Type*) [CommRing A] [Algebra ℤ_[p] A]
    {L : Type*} [AddCommGroup L] [Module ℤ_[p] L]
    (ℓ : L) (a : A) (φ : Module.Dual ℤ_[p] L) :
    evalAt (p := p) A ℓ (a ⊗ₜ[ℤ_[p]] φ) = (φ ℓ) • a := rfl

lemma evalAt_add_right (A : Type*) [CommRing A] [Algebra ℤ_[p] A]
    {L : Type*} [AddCommGroup L] [Module ℤ_[p] L]
    (ℓ₁ ℓ₂ : L) (z : A ⊗[ℤ_[p]] Module.Dual ℤ_[p] L) :
    evalAt (p := p) A (ℓ₁ + ℓ₂) z = evalAt (p := p) A ℓ₁ z + evalAt (p := p) A ℓ₂ z := by
  induction z using TensorProduct.inductionOn with
  | tmul a φ =>
    simp only [evalAt_tmul, map_add, add_smul]
  | add z₁ z₂ hz₁ hz₂ =>
    simp only [map_add, hz₁, hz₂]
    abel

lemma evalAt_smul_right (A : Type*) [CommRing A] [Algebra ℤ_[p] A]
    {L : Type*} [AddCommGroup L] [Module ℤ_[p] L]
    (c : ℤ_[p]) (ℓ : L) (z : A ⊗[ℤ_[p]] Module.Dual ℤ_[p] L) :
    evalAt (p := p) A (c • ℓ) z = c • evalAt (p := p) A ℓ z := by
  induction z using TensorProduct.inductionOn with
  | tmul a φ =>
    simp only [evalAt_tmul, map_smul, smul_eq_mul, mul_smul]
  | add z₁ z₂ hz₁ hz₂ =>
    simp only [map_add, smul_add, hz₁, hz₂]

/-- Base-change compatibility of `evalAt`: for any `ℤ_[p]`-algebra map `f : A →ₐ[ℤ_[p]] B`,
`evalAt B ℓ ((f ⊗ id) z) = f (evalAt A ℓ z)`. -/
lemma evalAt_map_left {A B : Type*} [CommRing A] [Algebra ℤ_[p] A]
    [CommRing B] [Algebra ℤ_[p] B] (f : A →ₐ[ℤ_[p]] B)
    {L : Type*} [AddCommGroup L] [Module ℤ_[p] L]
    (ℓ : L) (z : A ⊗[ℤ_[p]] Module.Dual ℤ_[p] L) :
    evalAt (p := p) B ℓ (TensorProduct.map f.toLinearMap LinearMap.id z) =
      f (evalAt (p := p) A ℓ z) := by
  induction z using TensorProduct.inductionOn with
  | tmul a φ =>
    simp only [TensorProduct.map_tmul, AlgHom.toLinearMap_apply, LinearMap.id_coe, id_eq,
      evalAt_tmul, map_smul]
  | add z₁ z₂ hz₁ hz₂ =>
    simp only [map_add, hz₁, hz₂]

/-- Functoriality of `evalAt` in `L`: for `u : L₁ →ₗ[ℤ_[p]] L₂`,
`evalAt A ℓ₁ ((id ⊗ u.dualMap) z) = evalAt A (u ℓ₁) z`. -/
lemma evalAt_map_dual (A : Type*) [CommRing A] [Algebra ℤ_[p] A]
    {L₁ L₂ : Type*} [AddCommGroup L₁] [Module ℤ_[p] L₁]
    [AddCommGroup L₂] [Module ℤ_[p] L₂]
    (u : L₁ →ₗ[ℤ_[p]] L₂) (ℓ₁ : L₁) (z : A ⊗[ℤ_[p]] Module.Dual ℤ_[p] L₂) :
    evalAt (p := p) A ℓ₁ (TensorProduct.map (LinearMap.id : A →ₗ[ℤ_[p]] A) u.dualMap z) =
      evalAt (p := p) A (u ℓ₁) z := by
  induction z using TensorProduct.inductionOn with
  | tmul a φ =>
    simp only [TensorProduct.map_tmul, LinearMap.id_coe, id_eq, LinearMap.dualMap_apply,
      evalAt_tmul]
  | add z₁ z₂ hz₁ hz₂ =>
    simp only [map_add, hz₁, hz₂]

/-- Diagonal `Gp p`-action on `A_cris ⊗[ℤ_[p]] T` for a `ℤ_[p]`-representation `ρ`. -/
def tensorActionAcris {T : Type*} [AddCommGroup T] [Module ℤ_[p] T]
    (g : Gp p) (u : T →ₗ[ℤ_[p]] T) :
    (Acris (p := p) ⊗[ℤ_[p]] T) →ₗ[ℤ_[p]] (Acris (p := p) ⊗[ℤ_[p]] T) :=
  TensorProduct.map (Acris.galAct (p := p) g).toLinearMap u

/-- Frobenius endomorphism `Acris.frob ⊗ id` on `A_cris ⊗[ℤ_[p]] T`. -/
def frobTensorAcris {T : Type*} [AddCommGroup T] [Module ℤ_[p] T] :
    (Acris (p := p) ⊗[ℤ_[p]] T) →ₗ[ℤ_[p]] (Acris (p := p) ⊗[ℤ_[p]] T) :=
  TensorProduct.map (Acris.frob (p := p)).toLinearMap LinearMap.id

/-- `evalAt Acris` intertwines `tensorActionAcris g (dualRep ρ g)` with `Acris.galAct g`
(accounting for contravariance of `dualRep ρ`). -/
lemma evalAt_tensorActionAcris {Γ : Type*} [Group Γ] [OverGp Γ p]
    {L : Type*} [AddCommGroup L] [Module ℤ_[p] L]
    (ρ : Representation ℤ_[p] Γ L) (g : Γ) (ℓ : L)
    (z : Acris (p := p) ⊗[ℤ_[p]] Module.Dual ℤ_[p] L) :
    evalAt (p := p) (Acris (p := p)) (ρ g ℓ)
        (tensorActionAcris (p := p) (toGp g) (dualRep ρ g) z) =
      Acris.galAct (p := p) (toGp g) (evalAt (p := p) (Acris (p := p)) ℓ z) := by
  induction z using TensorProduct.inductionOn with
  | tmul a φ =>
    simp only [tensorActionAcris, TensorProduct.map_tmul, AlgHom.toLinearMap_apply,
      evalAt_tmul, dualRep_apply]
    have hinv : ρ g⁻¹ (ρ g ℓ) = ℓ := by
      change (ρ g⁻¹ * ρ g) ℓ = ℓ
      rw [← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
    rw [hinv, map_smul]
  | add z₁ z₂ hz₁ hz₂ =>
    simp only [map_add, hz₁, hz₂]

/-- `evalAt Acris` intertwines `frobTensorAcris` with `Acris.frob`. -/
lemma evalAt_frobTensorAcris {L : Type*} [AddCommGroup L] [Module ℤ_[p] L]
    (ℓ : L) (z : Acris (p := p) ⊗[ℤ_[p]] Module.Dual ℤ_[p] L) :
    evalAt (p := p) (Acris (p := p)) ℓ (frobTensorAcris (p := p) z) =
      Acris.frob (p := p) (evalAt (p := p) (Acris (p := p)) ℓ z) := by
  induction z using TensorProduct.inductionOn with
  | tmul a φ =>
    simp only [frobTensorAcris, TensorProduct.map_tmul, AlgHom.toLinearMap_apply,
      LinearMap.id_coe, id_eq, evalAt_tmul, map_smul]
  | add z₁ z₂ hz₁ hz₂ =>
    simp only [map_add, hz₁, hz₂]

end EvalPairing

section CanonicalIntegralSubmodule

variable {p : ℕ} [hp : ThePrime p] {Γ : Type*} [Group Γ] [OverGp Γ p]
variable {L : Type*} [AddCommGroup L] [Module ℤ_[p] L]

/-- Over `ℤ_[p]`, `Dcris.coeffAction` agrees with the standard `ℤ_[p]`-scalar multiplication
coming from `ℤ_[p] ↪ ℚ_[p] ↪ BmaxFixed Γ`. -/
lemma Dcris.coeffAction_zp_eq_smul {T : Type*} [AddCommGroup T] [Module ℤ_[p] T]
    (ρ : Representation ℤ_[p] Γ T) (c : ℤ_[p]) (d : Dcris (p := p) ρ) :
    Dcris.coeffAction (p := p) ρ c d = c • d := by
  rw [show c = algebraMap ℤ_[p] ℤ_[p] c from rfl, Dcris.coeffAction_algebraMap_zp]
  exact algebraMap_smul (ℚ_[p]) c d

/-- **Canonical `A_cris`-Integral Submodule `M_int(L) ⊂ D_cris(L^∨)`**:
the `ℤ_[p]`-submodule of `D_cris(dualRep ρ)` consisting of elements lying in the image of
`A_cris ⊗[ℤ_[p]] L^∨ → B_max ⊗[ℤ_[p]] L^∨`. -/
def Dcris.acrisIntegralSubmodule (ρ : Representation ℤ_[p] Γ L) :
    @Submodule ℤ_[p] (Dcris (p := p) (dualRep ρ)) _ _ (Dcris.moduleCoeff (p := p) (dualRep ρ)) :=
  let toBmaxT : (Acris (p := p) ⊗[ℤ_[p]] Module.Dual ℤ_[p] L) →ₗ[ℤ_[p]]
      (Bmax (p := p) ⊗[ℤ_[p]] Module.Dual ℤ_[p] L) :=
    TensorProduct.map (Acris.toBmax (p := p)).toLinearMap LinearMap.id
  @Submodule.mk ℤ_[p] (Dcris (p := p) (dualRep ρ)) _ _ (Dcris.moduleCoeff (p := p) (dualRep ρ))
    (toAddSubmonoid :=
      { carrier := {d : Dcris (p := p) (dualRep ρ) | d.1 ∈ LinearMap.range toBmaxT}
        add_mem' := fun {d₁ d₂} h₁ h₂ => Submodule.add_mem (LinearMap.range toBmaxT) h₁ h₂
        zero_mem' := Submodule.zero_mem (LinearMap.range toBmaxT) })
    (smul_mem' := fun c {d} hd => by
      rcases hd with ⟨z, hz⟩
      refine ⟨c • z, ?_⟩
      change toBmaxT (c • z) = (Dcris.coeffAction (p := p) (dualRep ρ) c d).1
      rw [map_smul, hz, Dcris.coeffAction_zp_eq_smul]
      rfl)

lemma Dcris.mem_acrisIntegralSubmodule_iff (ρ : Representation ℤ_[p] Γ L)
    (d : Dcris (p := p) (dualRep ρ)) :
    d ∈ Dcris.acrisIntegralSubmodule (p := p) ρ ↔
      ∃ z : Acris (p := p) ⊗[ℤ_[p]] Module.Dual ℤ_[p] L,
        TensorProduct.map (Acris.toBmax (p := p)).toLinearMap LinearMap.id z = d.1 :=
  Iff.rfl

/-- **Integral `A_cris`-Comparison Lift (`AcrisIntegralLift`)** for a strongly divisible lattice
`M ⊂ D_cris(L^∨)`:
records a `ℤ_[p]`-linear `Γ`-invariant, Frobenius-compatible lift `M →ₗ[ℤ_[p]] A_cris ⊗ L^∨`
whose image in `B_max ⊗ L^∨` agrees with `M ↪ D_cris(L^∨) ↪ B_max ⊗ L^∨`.

Note: filtration preservation into `A_cris.pdFil i` is not assumed here; it is proved
in `AcrisIntegralLift.evalAt_mem_pdFil` from `Dcris.hodgeFil`,
`BdRPlus.associated_xi_tPeriod`, and `Acris.pdFil_eq_fil`. -/
structure AcrisIntegralLift (ρ : Representation ℤ_[p] Γ L)
    {M : @Submodule ℤ_[p] (Dcris (p := p) (dualRep ρ)) _ _ (Dcris.moduleCoeff (p := p) (dualRep ρ))}
    (hM : IsStronglyDivisible (p := p) (dualRep ρ) M) where
  toAcrisTensor : M →ₗ[ℤ_[p]] (Acris (p := p) ⊗[ℤ_[p]] Module.Dual ℤ_[p] L)
  toBmax_eq : ∀ m : M,
    TensorProduct.map (Acris.toBmax (p := p)).toLinearMap LinearMap.id (toAcrisTensor m) = m.1.1
  gal_inv : ∀ (g : Γ) (m : M),
    tensorActionAcris (p := p) (toGp g) (dualRep ρ g) (toAcrisTensor m) = toAcrisTensor m
  frob_compat : ∀ (i : ℕ) (m : (hM.toFLModule).fil i),
    frobTensorAcris (p := p) (toAcrisTensor m.1) =
      ((p : ℤ_[p]) ^ i) • toAcrisTensor ((hM.toFLModule).divFrob i m)

/-- Every strongly divisible lattice equipped with an `AcrisIntegralLift` lies inside the canonical
`A_cris`-integral submodule `M_int(L) = Dcris.acrisIntegralSubmodule ρ`. -/
lemma AcrisIntegralLift.le_acrisIntegralSubmodule {ρ : Representation ℤ_[p] Γ L}
    {M : @Submodule ℤ_[p] (Dcris (p := p) (dualRep ρ)) _ _ (Dcris.moduleCoeff (p := p) (dualRep ρ))}
    {hM : IsStronglyDivisible (p := p) (dualRep ρ) M}
    (lift : AcrisIntegralLift (p := p) ρ hM) :
    M ≤ Dcris.acrisIntegralSubmodule (p := p) ρ :=
  fun d hd => (Dcris.mem_acrisIntegralSubmodule_iff (p := p) ρ d).mpr
    ⟨lift.toAcrisTensor ⟨d, hd⟩, lift.toBmax_eq ⟨d, hd⟩⟩

/-- Helper: `evalAt BdR ℓ` commutes with `periodTensorMap BdRPlus BdR LinearMap.id`. -/
private lemma evalAt_periodTensorMap_BdRPlus (ℓ : L)
    (y : BdRPlus (p := p) ⊗[ℤ_[p]] Module.Dual ℤ_[p] L) :
    evalAt (p := p) (BdR (p := p)) ℓ
        (periodTensorMap (BdRPlus (p := p)) (BdR (p := p)) LinearMap.id y) =
      algebraMap (BdRPlus (p := p)) (BdR (p := p))
        (evalAt (p := p) (BdRPlus (p := p)) ℓ y) := by
  induction y using TensorProduct.inductionOn with
  | tmul b φ =>
    simp only [periodTensorMap, AlgebraTensorModule.map_tmul, Algebra.linearMap_apply,
      LinearMap.id_coe, id_eq, evalAt_tmul]
    rw [Algebra.smul_def, Algebra.smul_def, map_mul,
      ← IsScalarTower.algebraMap_apply ℤ_[p] (BdRPlus (p := p)) (BdR (p := p))]
  | add y₁ y₂ hy₁ hy₂ =>
    simp only [map_add, hy₁, hy₂]

/-- **Filtration Preservation into `A_cris.pdFil i`**:
for `i ≤ p - 1` and `m ∈ Fil^i M = M ∩ Fil^i D_cris(L^∨)`, evaluating `lift.toAcrisTensor m`
at any `ℓ : L` lands in `Acris.pdFil i` (via `BdRPlus.associated_xi_tPeriod`
and `Acris.pdFil_eq_fil`). -/
theorem AcrisIntegralLift.evalAt_mem_pdFil {ρ : Representation ℤ_[p] Γ L}
    {M : @Submodule ℤ_[p] (Dcris (p := p) (dualRep ρ)) _ _ (Dcris.moduleCoeff (p := p) (dualRep ρ))}
    {hM : IsStronglyDivisible (p := p) (dualRep ρ) M}
    (lift : AcrisIntegralLift (p := p) ρ hM)
    {i : ℕ} (hi : i ≤ p - 1) (m : (hM.toFLModule).fil i) (ℓ : L) :
    evalAt (p := p) (Acris (p := p)) ℓ (lift.toAcrisTensor m.1) ∈ Acris.pdFil (p := p) i := by
  rw [Acris.pdFil_eq_fil (by omega : i ≤ p)]
  simp only [Acris.fil, Ideal.mem_comap, Ideal.mem_span_singleton]
  rcases m.2 with ⟨y, -, hy⟩
  have hcomm_alg :
      (IsScalarTower.toAlgHom ℤ_[p] (BdRPlus (p := p)) (BdR (p := p))).comp
        (Acris.toBdRPlus (p := p)) =
      (IsScalarTower.toAlgHom ℤ_[p] (Bmax (p := p)) (BdR (p := p))).comp
        (Acris.toBmax (p := p)) := by
    ext a
    change algebraMap (BdRPlus (p := p)) (BdR (p := p))
        (algebraMap (BPlus (p := p)) (BdRPlus (p := p)) (Acris.toBPlus a)) =
      algebraMap (Bmax (p := p)) (BdR (p := p))
        (algebraMap (BPlus (p := p)) (Bmax (p := p)) (Acris.toBPlus a))
    rw [← IsScalarTower.algebraMap_apply (BPlus (p := p)) (BdRPlus (p := p)) (BdR (p := p)),
      ← IsScalarTower.algebraMap_apply (BPlus (p := p)) (Bmax (p := p)) (BdR (p := p))]
  have hcomp_bdr :
      TensorProduct.map
        ((IsScalarTower.toAlgHom ℤ_[p] (Bmax (p := p)) (BdR (p := p))).comp
          (Acris.toBmax (p := p))).toLinearMap
        (LinearMap.id : Module.Dual ℤ_[p] L →ₗ[ℤ_[p]] Module.Dual ℤ_[p] L)
        (lift.toAcrisTensor m.1) =
      periodTensorMap (Bmax (p := p)) (BdR (p := p)) LinearMap.id m.1.1.1 := by
    rw [← lift.toBmax_eq m.1]
    generalize lift.toAcrisTensor m.1 = z
    induction z using TensorProduct.inductionOn with
    | tmul a φ => simp [periodTensorMap]
    | add z₁ z₂ hz₁ hz₂ => simp only [map_add, hz₁, hz₂]
  have heq_bdr :
      algebraMap (BdRPlus (p := p)) (BdR (p := p))
        (Acris.toBdRPlus (p := p) (evalAt (p := p) (Acris (p := p)) ℓ (lift.toAcrisTensor m.1))) =
      algebraMap (BdRPlus (p := p)) (BdR (p := p))
        ((tPeriod (p := p) : BdRPlus (p := p)) ^ i *
          evalAt (p := p) (BdRPlus (p := p)) ℓ y) := by
    have hlhs :
        algebraMap (BdRPlus (p := p)) (BdR (p := p))
          (Acris.toBdRPlus (p := p) (evalAt (p := p) (Acris (p := p)) ℓ (lift.toAcrisTensor m.1))) =
        evalAt (p := p) (BdR (p := p)) ℓ
          (periodTensorMap (Bmax (p := p)) (BdR (p := p)) LinearMap.id m.1.1.1) := by
      have h1 := evalAt_map_left (p := p)
        ((IsScalarTower.toAlgHom ℤ_[p] (BdRPlus (p := p)) (BdR (p := p))).comp
          (Acris.toBdRPlus (p := p))) ℓ (lift.toAcrisTensor m.1)
      conv_lhs at h1 => rw [hcomm_alg, hcomp_bdr]
      exact h1.symm
    have hrhs :
        evalAt (p := p) (BdR (p := p)) ℓ
          ((((tUnit (p := p) ^ (i : ℤ) : (BdR (p := p))ˣ) : BdR (p := p)) •
            periodTensorMap (BdRPlus (p := p)) (BdR (p := p)) LinearMap.id) y) =
        algebraMap (BdRPlus (p := p)) (BdR (p := p))
          ((tPeriod (p := p) : BdRPlus (p := p)) ^ i *
            evalAt (p := p) (BdRPlus (p := p)) ℓ y) := by
      rw [LinearMap.smul_apply, map_smul, smul_eq_mul, map_mul, map_pow,
        evalAt_periodTensorMap_BdRPlus]
      have ht : (((tUnit (p := p) ^ (i : ℤ) : (BdR (p := p))ˣ) : BdR (p := p))) =
          (algebraMap (BdRPlus (p := p)) (BdR (p := p)) (tPeriod (p := p))) ^ i := by
        simp [tUnit, zpow_natCast]
      rw [ht]
    rw [hlhs, ← hy, hrhs]
  have heq_bdrPlus :
      Acris.toBdRPlus (p := p) (evalAt (p := p) (Acris (p := p)) ℓ (lift.toAcrisTensor m.1)) =
      (tPeriod (p := p) : BdRPlus (p := p)) ^ i * evalAt (p := p) (BdRPlus (p := p)) ℓ y :=
    IsFractionRing.injective (BdRPlus (p := p)) (BdR (p := p)) heq_bdr
  rw [heq_bdrPlus]
  have hxi_dvd_t : algebraMap (Ainf (p := p)) (BdRPlus (p := p)) (xi (p := p)) ∣
      (tPeriod (p := p) : BdRPlus (p := p)) :=
    (BdRPlus.associated_xi_tPeriod (p := p)).dvd
  exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hxi_dvd_t i) _

/-- **Divided Frobenius Compatibility**:
for `i ≤ p - 1` and `m ∈ Fil^i M`, `Acris.divFrob i` of `evalAt Acris ℓ (lift m)` equals
`evalAt Acris ℓ (lift (M.divFrob i m))`. -/
theorem AcrisIntegralLift.evalAt_comm_divFrob {ρ : Representation ℤ_[p] Γ L}
    {M : @Submodule ℤ_[p] (Dcris (p := p) (dualRep ρ)) _ _ (Dcris.moduleCoeff (p := p) (dualRep ρ))}
    {hM : IsStronglyDivisible (p := p) (dualRep ρ) M}
    (lift : AcrisIntegralLift (p := p) ρ hM)
    {i : ℕ} (hi : i ≤ p - 1) (m : (hM.toFLModule).fil i) (ℓ : L) :
    evalAt (p := p) (Acris (p := p)) ℓ (lift.toAcrisTensor ((hM.toFLModule).divFrob i m)) =
      Acris.divFrob (p := p) i hi
        ⟨evalAt (p := p) (Acris (p := p)) ℓ (lift.toAcrisTensor m.1),
         lift.evalAt_mem_pdFil hi m ℓ⟩ := by
  apply Acris.p_pow_regular (p := p) i
  change (p : Acris (p := p)) ^ i *
      evalAt (p := p) (Acris (p := p)) ℓ (lift.toAcrisTensor ((hM.toFLModule).divFrob i m)) =
    (p : Acris (p := p)) ^ i *
      Acris.divFrob (p := p) i hi
        ⟨evalAt (p := p) (Acris (p := p)) ℓ (lift.toAcrisTensor m.1),
         lift.evalAt_mem_pdFil hi m ℓ⟩
  rw [Acris.p_pow_mul_divFrob, ← evalAt_frobTensorAcris, lift.frob_compat i m]
  have hsmul : evalAt (p := p) (Acris (p := p)) ℓ
      (((p : ℤ_[p]) ^ i) • lift.toAcrisTensor ((hM.toFLModule).divFrob i m)) =
      ((p : ℤ_[p]) ^ i) •
        evalAt (p := p) (Acris (p := p)) ℓ (lift.toAcrisTensor ((hM.toFLModule).divFrob i m)) :=
    ((evalAt (p := p) (Acris (p := p)) ℓ).restrictScalars ℤ_[p]).map_smul _ _
  rw [hsmul, Algebra.smul_def, map_pow, map_natCast]

end CanonicalIntegralSubmodule

/-! ============================================================================================
## Section 2: Direct Integral Realization `eval_L` and Mod-`p^n` Reduction `eval_{L, n}`
============================================================================================ -/

section EvalLAndModPow

variable {p : ℕ} [hp : ThePrime p] {Γ : Type*} [Group Γ] [OverGp Γ p]

/-- **Direct Integral Realization Map `eval_L : L →ₗ[ℤ_[p]] T_cris^*(M, A_cris)`**:
sends `ℓ ∈ L` to the Fontaine–Laffaille morphism `m ↦ ⟨lift m, ℓ⟩ ∈ A_cris`. -/
def AcrisIntegralLift.evalL {L : Type*} [AddCommGroup L] [Module ℤ_[p] L]
    {ρ : Representation ℤ_[p] Γ L}
    {M : @Submodule ℤ_[p] (Dcris (p := p) (dualRep ρ)) _ _ (Dcris.moduleCoeff (p := p) (dualRep ρ))}
    {hM : IsStronglyDivisible (p := p) (dualRep ρ) M}
    (lift : AcrisIntegralLift (p := p) ρ hM) :
    L →ₗ[ℤ_[p]]
      TcrisHom hM.toFLModule ((AcrisPeriodTarget (p := p)).compGroupHom (toGp (Γ := Γ))) where
  toFun ℓ :=
    { toLinearMap :=
        ((evalAt (p := p) (Acris (p := p)) ℓ).restrictScalars ℤ_[p]).comp lift.toAcrisTensor
      map_fil := fun i hi => by
        rintro _ ⟨m, hm, rfl⟩
        exact lift.evalAt_mem_pdFil hi ⟨m, hm⟩ ℓ
      comm_divFrob := fun i hi m =>
        lift.evalAt_comm_divFrob hi m ℓ }
  map_add' ℓ₁ ℓ₂ := TcrisHom.ext fun m =>
    evalAt_add_right (p := p) (Acris (p := p)) ℓ₁ ℓ₂ (lift.toAcrisTensor m)
  map_smul' c ℓ := TcrisHom.ext fun m =>
    evalAt_smul_right (p := p) (Acris (p := p)) c ℓ (lift.toAcrisTensor m)

@[simp]
lemma AcrisIntegralLift.evalL_apply {L : Type*} [AddCommGroup L] [Module ℤ_[p] L]
    {ρ : Representation ℤ_[p] Γ L}
    {M : @Submodule ℤ_[p] (Dcris (p := p) (dualRep ρ)) _ _ (Dcris.moduleCoeff (p := p) (dualRep ρ))}
    {hM : IsStronglyDivisible (p := p) (dualRep ρ) M}
    (lift : AcrisIntegralLift (p := p) ρ hM) (ℓ : L) (m : M) :
    (lift.evalL ℓ).toLinearMap m =
      evalAt (p := p) (Acris (p := p)) ℓ (lift.toAcrisTensor m) := rfl

/-- **Covariant `Γ`-Equivariance of `eval_L`**:
`eval_L (ρ g ℓ) = TcrisHom.galAction M P g (eval_L ℓ)`. -/
theorem AcrisIntegralLift.evalL_galAct {L : Type*} [AddCommGroup L] [Module ℤ_[p] L]
    {ρ : Representation ℤ_[p] Γ L}
    {M : @Submodule ℤ_[p] (Dcris (p := p) (dualRep ρ)) _ _ (Dcris.moduleCoeff (p := p) (dualRep ρ))}
    {hM : IsStronglyDivisible (p := p) (dualRep ρ) M}
    (lift : AcrisIntegralLift (p := p) ρ hM) (g : Γ) (ℓ : L) :
    lift.evalL (ρ g ℓ) =
      TcrisHom.galAction hM.toFLModule
        ((AcrisPeriodTarget (p := p)).compGroupHom (toGp (Γ := Γ))) g (lift.evalL ℓ) := by
  ext m
  change evalAt (p := p) (Acris (p := p)) (ρ g ℓ) (lift.toAcrisTensor m) =
    Acris.galAct (p := p) (toGp g) (evalAt (p := p) (Acris (p := p)) ℓ (lift.toAcrisTensor m))
  conv_lhs => rw [← lift.gal_inv g m]
  exact evalAt_tensorActionAcris (p := p) ρ g ℓ (lift.toAcrisTensor m)

/-! ### Mod-`p^n` Period Target over `ℤ_[p] / p^n` and Reduction Maps -/

/-- Canonical ring homomorphism `ℤ_[p] ⧸ (p^n) →+* AcrisMod n`. -/
def AcrisMod.quotRingHom (n : ℕ) :
    (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ n}) →+* AcrisMod (p := p) n :=
  Ideal.Quotient.lift (Ideal.span {(p : ℤ_[p]) ^ n})
    ((AcrisMod.mk (p := p) n).toRingHom.comp (algebraMap ℤ_[p] (Acris (p := p))))
    (fun a ha => by
      rcases Ideal.mem_span_singleton.mp ha with ⟨c, rfl⟩
      simp only [RingHom.comp_apply, map_mul, map_pow, map_natCast]
      have h0 : AcrisMod.mk (p := p) n ((p : Acris (p := p)) ^ n) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
      change AcrisMod.mk n ((p : Acris (p := p)) ^ n) * _ = 0
      rw [h0, zero_mul])

private lemma AcrisMod.quotRingHom_mk (n : ℕ) (c : ℤ_[p]) :
    AcrisMod.quotRingHom (p := p) n (Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ n}) c) =
      algebraMap ℤ_[p] (AcrisMod (p := p) n) c := rfl

attribute [irreducible] AcrisMod.quotRingHom

/-- `ℤ_[p] ⧸ (p^n)`-module structure on `AcrisMod n = A_cris ⧸ (p^n)`. -/
instance AcrisMod.instModuleQuot (n : ℕ) :
    Module (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ n}) (AcrisMod (p := p) n) :=
  Module.compHom (AcrisMod (p := p) n) (AcrisMod.quotRingHom (p := p) n)

private lemma AcrisMod.quot_smul_eq (n : ℕ) (c : ℤ_[p]) (x : AcrisMod (p := p) n) :
    (Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ n}) c) • x = c • x := by
  change AcrisMod.quotRingHom (p := p) n (Ideal.Quotient.mk _ c) * x = c • x
  rw [AcrisMod.quotRingHom_mk, Algebra.smul_def]

private lemma AcrisMod.quot_smul_mem_fil (n r : ℕ) (q : ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ n})
    {x : AcrisMod (p := p) n} (hx : x ∈ AcrisMod.fil (p := p) n r) :
    q • x ∈ AcrisMod.fil (p := p) n r := by
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective q
  rw [AcrisMod.quot_smul_eq]
  exact Submodule.smul_mem ((AcrisMod.fil (p := p) n r).restrictScalars ℤ_[p]) c hx

private lemma AcrisMod.divFrob_quot_smul_mk (n r : ℕ) (hr : r ≤ p - 1) (c : ℤ_[p])
    {x : AcrisMod (p := p) n} (hx : x ∈ AcrisMod.fil (p := p) n r) :
    AcrisMod.divFrob (p := p) n r hr
        ⟨(Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ n}) c) • x,
          AcrisMod.quot_smul_mem_fil n r _ hx⟩ =
      (Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ n}) c) •
        AcrisMod.divFrob (p := p) n r hr ⟨x, hx⟩ := by
  have hsub : (⟨(Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ n}) c) • x,
      AcrisMod.quot_smul_mem_fil n r _ hx⟩ :
      (AcrisMod.fil (p := p) n r).restrictScalars ℤ_[p]) = c • ⟨x, hx⟩ :=
    Subtype.ext (AcrisMod.quot_smul_eq n c x)
  exact (congrArg (AcrisMod.divFrob (p := p) n r hr) hsub).trans
    ((LinearMap.map_smul (AcrisMod.divFrob (p := p) n r hr) c ⟨x, hx⟩).trans
      (AcrisMod.quot_smul_eq n c _).symm)

private lemma AcrisMod.divFrob_quot_smul (n r : ℕ) (hr : r ≤ p - 1)
    (q : ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ n}) {x : AcrisMod (p := p) n}
    (hx : x ∈ AcrisMod.fil (p := p) n r) :
    AcrisMod.divFrob (p := p) n r hr ⟨q • x, AcrisMod.quot_smul_mem_fil n r q hx⟩ =
      q • AcrisMod.divFrob (p := p) n r hr ⟨x, hx⟩ :=
  Quotient.inductionOn' q fun c => AcrisMod.divFrob_quot_smul_mk n r hr c hx

private lemma AcrisMod.galAct_quot_smul_mk (n : ℕ) (g : Gp p) (c : ℤ_[p])
    (x : AcrisMod (p := p) n) :
    AcrisMod.galAct (p := p) n g ((Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ n}) c) • x) =
      (Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ n}) c) • AcrisMod.galAct (p := p) n g x := by
  rw [AcrisMod.quot_smul_eq, AcrisMod.quot_smul_eq]
  exact (AcrisMod.galAct (p := p) n g).toLinearMap.map_smul c x

private lemma AcrisMod.galAct_quot_smul (n : ℕ) (g : Gp p)
    (q : ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ n}) (x : AcrisMod (p := p) n) :
    AcrisMod.galAct (p := p) n g (q • x) = q • AcrisMod.galAct (p := p) n g x :=
  Quotient.inductionOn' q fun c => AcrisMod.galAct_quot_smul_mk n g c x

/-- Concrete `FLPeriodTarget` on `A_cris / p^n` over the torsion ring `ℤ_[p] / p^n`. -/
def AcrisModPeriodTargetQuot (n : ℕ) :
    FLPeriodTarget (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ n}) (RingHom.id _) p (Gp p) where
  Carrier := AcrisMod (p := p) n
  fil r :=
    { carrier := (AcrisMod.fil (p := p) n r : Set (AcrisMod (p := p) n))
      add_mem' := fun ha hb => Submodule.add_mem _ ha hb
      zero_mem' := Submodule.zero_mem _
      smul_mem' := fun q _ hx => AcrisMod.quot_smul_mem_fil n r q hx }
  fil_zero := by
    ext x
    change x ∈ AcrisMod.fil (p := p) n 0 ↔ True
    rw [AcrisMod.fil_zero]
    simp
  fil_antitone := fun _ _ h _ hx => AcrisMod.fil_antitone n h hx
  divFrob r hr :=
    { toFun := fun x => AcrisMod.divFrob n r hr ⟨x.1, x.2⟩
      map_add' := fun x y => LinearMap.map_add (AcrisMod.divFrob (p := p) n r hr) ⟨x.1, x.2⟩ ⟨y.1, y.2⟩
      map_smul' := fun q x => AcrisMod.divFrob_quot_smul n r hr q x.2 }
  divFrob_succ r hr x := AcrisMod.divFrob_succ n hr ⟨x.1, x.2⟩
  galAct :=
    { toFun := fun g =>
        { toFun := AcrisMod.galAct (p := p) n g
          map_add' := map_add (AcrisMod.galAct (p := p) n g)
          map_smul' := fun q x => AcrisMod.galAct_quot_smul n g q x }
      map_one' := LinearMap.ext fun a => by
        change AcrisMod.galAct n 1 a = a
        rw [AcrisMod.galAct_one]; rfl
      map_mul' := fun g₁ g₂ => LinearMap.ext fun a => by
        change AcrisMod.galAct n (g₁ * g₂) a = AcrisMod.galAct n g₁ (AcrisMod.galAct n g₂ a)
        rw [AcrisMod.galAct_mul]; rfl }
  galAct_fil g r _ hx := AcrisMod.galAct_mem_fil n g r hx
  galAct_divFrob g r hr x := AcrisMod.galAct_divFrob n g r hr ⟨x.1, x.2⟩

/-- `ℤ_[p]`-module structure on `TcrisHom M_n (AcrisModPeriodTargetQuot n)` via `ℤ_[p] → ℤ_[p] / p^n`. -/
instance TcrisHom.instModuleZpOfQuot {n : ℕ}
    (M_n : FLModule (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ n}) (RingHom.id _) p)
    (P_n : FLPeriodTarget (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ n}) (RingHom.id _) p Γ) :
    Module ℤ_[p] (TcrisHom M_n P_n) :=
  Module.compHom (TcrisHom M_n P_n) (Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ n}))

/-- Helper: `x ∈ (p^n) • ⊤` iff `∃ y, p^n • y = x`. -/
private lemma mem_p_pow_smul_top_iff {X : Type*} [AddCommGroup X] [Module ℤ_[p] X]
    (n : ℕ) (x : X) :
    x ∈ Ideal.span {(p : ℤ_[p]) ^ n} • (⊤ : Submodule ℤ_[p] X) ↔
      ∃ y : X, ((p : ℤ_[p]) ^ n) • y = x := by
  constructor
  · intro hx
    refine Submodule.smul_induction_on hx ?_ ?_
    · intro a ha y _
      rcases Ideal.mem_span_singleton.mp ha with ⟨c, rfl⟩
      exact ⟨c • y, by rw [mul_comm, mul_smul, smul_comm]⟩
    · rintro _ _ ⟨y₁, rfl⟩ ⟨y₂, rfl⟩
      exact ⟨y₁ + y₂, smul_add _ y₁ y₂⟩
  · rintro ⟨y, rfl⟩
    exact Submodule.smul_mem_smul (Ideal.subset_span rfl) trivial

/-- Helper: `(M.modPow hsat_p n).divFrob r` applied to a quotient element lifted from `m ∈ M.fil r`
equals `mkQ (M.divFrob r ⟨m, hm⟩)`. -/
private lemma FLModule.modPow_divFrob_mk (M : FLModule ℤ_[p] (RingHom.id ℤ_[p]) p)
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

/-- View an element of `((AcrisModPeriodTargetQuot n).compGroupHom toGp).Carrier` as `AcrisMod n`. -/
private def asAcrisModQuot {Γ : Type*} [Group Γ] [OverGp Γ p] (n : ℕ)
    (x : ((AcrisModPeriodTargetQuot (p := p) n).compGroupHom (toGp (Γ := Γ))).Carrier) :
    AcrisMod (p := p) n := x

/-- View an element of `((AcrisModPeriodTarget n).compGroupHom toGp).Carrier` as `AcrisMod n`. -/
private def asAcrisMod' {Γ : Type*} [Group Γ] [OverGp Γ p] (n : ℕ)
    (x : ((AcrisModPeriodTarget (p := p) n).compGroupHom (toGp (Γ := Γ))).Carrier) :
    AcrisMod (p := p) n := x

set_option maxHeartbeats 400000 in
/-- **Mod-`p^n` Invariance Isomorphism for `T_cris^*`**:
for any `p`-saturated `FLModule` `M` over `ℤ_[p]`,
`T_cris^*(M / p^n M, A_cris / p^n) ≃ₗ[ℤ_[p]] T_cris^*(M, A_cris / p^n)` `Γ`-equivariantly. -/
def TcrisHom.modPowEquiv (M : FLModule ℤ_[p] (RingHom.id ℤ_[p]) p)
    (hsat_p : ∀ (i : ℕ) (x : M.Carrier), (p : ℤ_[p]) • x ∈ M.fil i → x ∈ M.fil i)
    (n : ℕ) :
    TcrisHom (M.modPow hsat_p n)
        ((AcrisModPeriodTargetQuot (p := p) n).compGroupHom (toGp (Γ := Γ))) ≃ₗ[ℤ_[p]]
      TcrisHom M ((AcrisModPeriodTarget (p := p) n).compGroupHom (toGp (Γ := Γ))) := by
  let I : Ideal ℤ_[p] := Ideal.span {(p : ℤ_[p]) ^ n}
  let mkQ : M.Carrier →ₗ[ℤ_[p]] (M.Carrier ⧸ (I • (⊤ : Submodule ℤ_[p] M.Carrier))) :=
    Submodule.mkQ (I • (⊤ : Submodule ℤ_[p] M.Carrier))
  let toFun : TcrisHom (M.modPow hsat_p n)
        ((AcrisModPeriodTargetQuot (p := p) n).compGroupHom (toGp (Γ := Γ))) →
      TcrisHom M ((AcrisModPeriodTarget (p := p) n).compGroupHom (toGp (Γ := Γ))) := fun f =>
    { toLinearMap :=
        { toFun := fun m => asAcrisModQuot n (f.toLinearMap (mkQ m))
          map_add' := fun m₁ m₂ => by
            let q₁ : (M.modPow hsat_p n).Carrier := mkQ m₁
            let q₂ : (M.modPow hsat_p n).Carrier := mkQ m₂
            have hmk : (mkQ (m₁ + m₂) : (M.modPow hsat_p n).Carrier) = q₁ + q₂ :=
              Submodule.Quotient.mk_add (p := I • (⊤ : Submodule ℤ_[p] M.Carrier))
            exact (congrArg (fun z => asAcrisModQuot n (f.toLinearMap z)) hmk).trans
              (LinearMap.map_add f.toLinearMap q₁ q₂)
          map_smul' := fun c m => by
            let q : (M.modPow hsat_p n).Carrier := mkQ m
            have hmk : (mkQ (c • m) : (M.modPow hsat_p n).Carrier) =
                (Ideal.Quotient.mk I c) • q := rfl
            exact (congrArg (fun z => asAcrisModQuot n (f.toLinearMap z)) hmk).trans
              ((LinearMap.map_smul f.toLinearMap (Ideal.Quotient.mk I c) q).trans
                (AcrisMod.quot_smul_eq n c (asAcrisModQuot n (f.toLinearMap q)))) }
      map_fil := fun r hr => by
        rintro _ ⟨m, hm, rfl⟩
        exact f.map_fil r hr ⟨mkQ m, ⟨m, hm, rfl⟩, rfl⟩
      comm_divFrob := fun r hr m => by
        have hdiv : (M.modPow hsat_p n).divFrob r ⟨mkQ m.1, ⟨m.1, m.2, rfl⟩⟩ =
            mkQ (M.divFrob r m) :=
          FLModule.modPow_divFrob_mk M hsat_p n r m.1 m.2 ⟨mkQ m.1, ⟨m.1, m.2, rfl⟩⟩ rfl
        exact (congrArg (fun z => asAcrisModQuot n (f.toLinearMap z)) hdiv.symm).trans
          (f.comm_divFrob r hr ⟨mkQ m.1, ⟨m.1, m.2, rfl⟩⟩) }
  let invFun : TcrisHom M ((AcrisModPeriodTarget (p := p) n).compGroupHom (toGp (Γ := Γ))) →
      TcrisHom (M.modPow hsat_p n)
        ((AcrisModPeriodTargetQuot (p := p) n).compGroupHom (toGp (Γ := Γ))) := fun g =>
    have hker : I • (⊤ : Submodule ℤ_[p] M.Carrier) ≤ LinearMap.ker g.toLinearMap := by
      rw [Submodule.smul_le]
      intro a ha m _
      rcases Ideal.mem_span_singleton.mp ha with ⟨c, rfl⟩
      rw [LinearMap.mem_ker, map_smul]
      change ((p : ℤ_[p]) ^ n * c) • asAcrisMod' n (g.toLinearMap m) = 0
      rw [mul_smul, Algebra.smul_def, map_pow, map_natCast]
      have h0 : (p : AcrisMod (p := p) n) ^ n = 0 := by
        change AcrisMod.mk n ((p : Acris (p := p)) ^ n) = 0
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
      rw [h0, zero_mul]
    let gBar : (M.modPow hsat_p n).Carrier →ₗ[ℤ_[p] ⧸ I] AcrisMod (p := p) n :=
      { toFun := Submodule.liftQ (I • (⊤ : Submodule ℤ_[p] M.Carrier)) g.toLinearMap hker
        map_add' := (Submodule.liftQ _ g.toLinearMap hker).map_add'
        map_smul' := fun q x => by
          obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective q
          obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ x
          change asAcrisMod' n (g.toLinearMap (c • m)) =
            (Ideal.Quotient.mk I c) • asAcrisMod' n (g.toLinearMap m)
          rw [map_smul]
          exact (AcrisMod.quot_smul_eq n c (asAcrisMod' n (g.toLinearMap m))).symm }
    { toLinearMap := gBar
      map_fil := fun r hr => by
        rintro _ ⟨_, ⟨m, hm, rfl⟩, rfl⟩
        exact g.map_fil r hr ⟨m, hm, rfl⟩
      comm_divFrob := fun r hr q => by
        rcases q.2 with ⟨m, hm, hqm⟩
        have hdiv := FLModule.modPow_divFrob_mk M hsat_p n r m hm q hqm
        have hq_eq : gBar q.1 = g.toLinearMap m := by rw [← hqm]; rfl
        have hsub_eq : (⟨gBar q.1, g.map_fil r hr ⟨m, hm, hq_eq.symm⟩⟩ :
            (AcrisMod.fil (p := p) n r).restrictScalars ℤ_[p]) =
            ⟨g.toLinearMap m, g.map_fil r hr ⟨m, hm, rfl⟩⟩ := Subtype.ext hq_eq
        exact (congrArg gBar hdiv).trans
          ((g.comm_divFrob r hr ⟨m, hm⟩).trans
            (congrArg (AcrisMod.divFrob (p := p) n r hr) hsub_eq.symm)) }
  exact
    { toFun := toFun
      invFun := invFun
      map_add' := fun _ _ => TcrisHom.ext fun _ => rfl
      map_smul' := fun c f => TcrisHom.ext fun m =>
        AcrisMod.quot_smul_eq n c (asAcrisModQuot n (f.toLinearMap (mkQ m)))
      left_inv := fun f => TcrisHom.ext fun q => by
        obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        rfl
      right_inv := fun g => TcrisHom.ext fun m => rfl }

lemma TcrisHom.modPowEquiv_galAct (M : FLModule ℤ_[p] (RingHom.id ℤ_[p]) p)
    (hsat_p : ∀ (i : ℕ) (x : M.Carrier), (p : ℤ_[p]) • x ∈ M.fil i → x ∈ M.fil i)
    (n : ℕ) (g : Γ)
    (f : TcrisHom (M.modPow hsat_p n)
      ((AcrisModPeriodTargetQuot (p := p) n).compGroupHom (toGp (Γ := Γ)))) :
    TcrisHom.modPowEquiv (p := p) (Γ := Γ) M hsat_p n
        (TcrisHom.galAction _ _ g f) =
      TcrisHom.galAction _ _ g
        (TcrisHom.modPowEquiv (p := p) (Γ := Γ) M hsat_p n f) :=
  TcrisHom.ext fun _ => rfl

/-- Reduction map `T_cris^*(M, A_cris) →ₗ[ℤ_[p]] T_cris^*(M, A_cris / p^n)` induced by
`AcrisMod.mk n : A_cris → A_cris / p^n`. -/
def TcrisHom.reduceAcrisToMod (M : FLModule ℤ_[p] (RingHom.id ℤ_[p]) p) (n : ℕ) :
    TcrisHom M ((AcrisPeriodTarget (p := p)).compGroupHom (toGp (Γ := Γ))) →ₗ[ℤ_[p]]
      TcrisHom M ((AcrisModPeriodTarget (p := p) n).compGroupHom (toGp (Γ := Γ))) where
  toFun f :=
    { toLinearMap :=
        { toFun := fun m => AcrisMod.mk (p := p) n (asAcris' (f.toLinearMap m))
          map_add' := fun m₁ m₂ => by
            change AcrisMod.mk n (asAcris' (f.toLinearMap (m₁ + m₂))) = _
            rw [map_add]
            exact RingHom.map_add (AcrisMod.mk (p := p) n).toRingHom _ _
          map_smul' := fun c m => by
            change AcrisMod.mk n (asAcris' (f.toLinearMap (c • m))) = _
            rw [map_smul]
            exact (AcrisMod.mk (p := p) n).toLinearMap.map_smul c (asAcris' (f.toLinearMap m)) }
      map_fil := fun r hr => by
        rintro _ ⟨m, hm, rfl⟩
        change AcrisMod.mk (p := p) n (asAcris' (f.toLinearMap m)) ∈ AcrisMod.fil (p := p) n r
        exact Ideal.mem_map_of_mem _ (f.map_fil r hr ⟨m, hm, rfl⟩)
      comm_divFrob := fun r hr m => by
        change AcrisMod.mk (p := p) n (asAcris' (f.toLinearMap (M.divFrob r m))) =
          AcrisMod.divFrob n r hr ⟨AcrisMod.mk n (asAcris' (f.toLinearMap m.1)), _⟩
        have hcomm : asAcris' (f.toLinearMap (M.divFrob r m)) =
            Acris.divFrob r hr ⟨asAcris' (f.toLinearMap m.1), f.map_fil r hr ⟨m.1, m.2, rfl⟩⟩ :=
          f.comm_divFrob r hr m
        exact (congrArg (AcrisMod.mk (p := p) n) hcomm).trans
          (AcrisMod.divFrob_mk n r hr
            ⟨asAcris' (f.toLinearMap m.1), f.map_fil r hr ⟨m.1, m.2, rfl⟩⟩).symm }
  map_add' _ _ := TcrisHom.ext fun _ => RingHom.map_add (AcrisMod.mk (p := p) n).toRingHom _ _
  map_smul' c _ := TcrisHom.ext fun _ =>
    (AcrisMod.mk (p := p) n).toLinearMap.map_smul c _

/-- Reduction map `T_cris^*(M, A_cris) →ₗ[ℤ_[p]] T_cris^*(M / p^n M, A_cris / p^n)`. -/
def TcrisHom.reduceModPow (M : FLModule ℤ_[p] (RingHom.id ℤ_[p]) p)
    (hsat_p : ∀ (i : ℕ) (x : M.Carrier), (p : ℤ_[p]) • x ∈ M.fil i → x ∈ M.fil i)
    (n : ℕ) :
    TcrisHom M ((AcrisPeriodTarget (p := p)).compGroupHom (toGp (Γ := Γ))) →ₗ[ℤ_[p]]
      TcrisHom (M.modPow hsat_p n)
        ((AcrisModPeriodTargetQuot (p := p) n).compGroupHom (toGp (Γ := Γ))) :=
  (TcrisHom.modPowEquiv (p := p) (Γ := Γ) M hsat_p n).symm.toLinearMap.comp
    (TcrisHom.reduceAcrisToMod (p := p) (Γ := Γ) M n)

/-- Quotient representation `L / p^n L` associated to a `ℤ_[p][Γ]`-lattice `ρ`. -/
def modPowRep {L : Type*} [AddCommGroup L] [Module ℤ_[p] L]
    (ρ : Representation ℤ_[p] Γ L) (n : ℕ) :
    Representation ℤ_[p] Γ (L ⧸ (Ideal.span {(p : ℤ_[p]) ^ n} • (⊤ : Submodule ℤ_[p] L))) where
  toFun g :=
    Submodule.mapQ _ _ (ρ g) (by
      rw [Submodule.smul_le]
      intro a ha x _
      rw [Submodule.mem_comap, map_smul]
      exact Submodule.smul_mem_smul ha trivial)
  map_one' := by
    ext x
    change Submodule.Quotient.mk (ρ 1 x) = Submodule.Quotient.mk x
    simp
  map_mul' g₁ g₂ := by
    ext x
    change Submodule.Quotient.mk (ρ (g₁ * g₂) x) = Submodule.Quotient.mk (ρ g₁ (ρ g₂ x))
    rw [map_mul]
    rfl

/-- `p`-saturation helper for a strongly divisible `ℤ_[p]`-lattice. -/
lemma IsStronglyDivisible.sat_p_zp {L : Type*} [AddCommGroup L] [Module ℤ_[p] L]
    {ρ : Representation ℤ_[p] Γ L}
    {M : @Submodule ℤ_[p] (Dcris (p := p) (dualRep ρ)) _ _ (Dcris.moduleCoeff (p := p) (dualRep ρ))}
    (hM : IsStronglyDivisible (p := p) (dualRep ρ) M) :
    ∀ (i : ℕ) (x : (hM.toFLModule).Carrier),
      (p : ℤ_[p]) • x ∈ (hM.toFLModule).fil i → x ∈ (hM.toFLModule).fil i :=
  fun i x hx => hM.isSaturated_of_isIntegral i (p : ℤ_[p]) x (Nat.cast_ne_zero.mpr hp.out.ne_zero) hx

/-- **Mod-`p^n` Realization Map `eval_{L, n} : L / p^n L →ₗ[ℤ_[p]] T_cris^*(M / p^n M, A_cris / p^n)`**:
descends `TcrisHom.reduceModPow ∘ lift.evalL` to `L / p^n L`. -/
def AcrisIntegralLift.evalLMod {L : Type*} [AddCommGroup L] [Module ℤ_[p] L]
    {ρ : Representation ℤ_[p] Γ L}
    {M : @Submodule ℤ_[p] (Dcris (p := p) (dualRep ρ)) _ _ (Dcris.moduleCoeff (p := p) (dualRep ρ))}
    {hM : IsStronglyDivisible (p := p) (dualRep ρ) M}
    (lift : AcrisIntegralLift (p := p) ρ hM) (n : ℕ) :
    (L ⧸ (Ideal.span {(p : ℤ_[p]) ^ n} • (⊤ : Submodule ℤ_[p] L))) →ₗ[ℤ_[p]]
      TcrisHom ((hM.toFLModule).modPow hM.sat_p_zp n)
        ((AcrisModPeriodTargetQuot (p := p) n).compGroupHom (toGp (Γ := Γ))) :=
  Submodule.liftQ (Ideal.span {(p : ℤ_[p]) ^ n} • (⊤ : Submodule ℤ_[p] L))
    ((TcrisHom.reduceModPow (p := p) (Γ := Γ) hM.toFLModule hM.sat_p_zp n).comp lift.evalL)
    (by
      rw [Submodule.smul_le]
      intro a ha ℓ _
      rcases Ideal.mem_span_singleton.mp ha with ⟨c, rfl⟩
      rw [LinearMap.mem_ker, LinearMap.comp_apply]
      apply (TcrisHom.modPowEquiv (p := p) (Γ := Γ) hM.toFLModule hM.sat_p_zp n).injective
      rw [map_zero]
      ext m
      change AcrisMod.mk n (evalAt (p := p) (Acris (p := p)) (((p : ℤ_[p]) ^ n * c) • ℓ)
        (lift.toAcrisTensor m)) = 0
      rw [evalAt_smul_right, mul_smul, Algebra.smul_def, map_pow, map_natCast, map_mul]
      have h0 : AcrisMod.mk (p := p) n ((p : Acris (p := p)) ^ n) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
      rw [h0, zero_mul])

/-- Compatibility of `eval_L` and `eval_{L, n}` with reduction modulo `p^n`. -/
theorem AcrisIntegralLift.evalLMod_comm_reduce {L : Type*} [AddCommGroup L] [Module ℤ_[p] L]
    {ρ : Representation ℤ_[p] Γ L}
    {M : @Submodule ℤ_[p] (Dcris (p := p) (dualRep ρ)) _ _ (Dcris.moduleCoeff (p := p) (dualRep ρ))}
    {hM : IsStronglyDivisible (p := p) (dualRep ρ) M}
    (lift : AcrisIntegralLift (p := p) ρ hM) (n : ℕ) (ℓ : L) :
    lift.evalLMod n (Submodule.Quotient.mk ℓ) =
      TcrisHom.reduceModPow (p := p) (Γ := Γ) hM.toFLModule hM.sat_p_zp n (lift.evalL ℓ) := rfl

/-- `Γ`-Equivariance of `eval_{L, n}`. -/
theorem AcrisIntegralLift.evalLMod_galAct {L : Type*} [AddCommGroup L] [Module ℤ_[p] L]
    {ρ : Representation ℤ_[p] Γ L}
    {M : @Submodule ℤ_[p] (Dcris (p := p) (dualRep ρ)) _ _ (Dcris.moduleCoeff (p := p) (dualRep ρ))}
    {hM : IsStronglyDivisible (p := p) (dualRep ρ) M}
    (lift : AcrisIntegralLift (p := p) ρ hM) (n : ℕ) (g : Γ)
    (q : L ⧸ (Ideal.span {(p : ℤ_[p]) ^ n} • (⊤ : Submodule ℤ_[p] L))) :
    lift.evalLMod n (modPowRep ρ n g q) =
      TcrisHom.galAction ((hM.toFLModule).modPow hM.sat_p_zp n)
        ((AcrisModPeriodTargetQuot (p := p) n).compGroupHom (toGp (Γ := Γ))) g
        (lift.evalLMod n q) := by
  obtain ⟨ℓ, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  apply (TcrisHom.modPowEquiv (p := p) (Γ := Γ) hM.toFLModule hM.sat_p_zp n).injective
  rw [TcrisHom.modPowEquiv_galAct]
  change TcrisHom.reduceAcrisToMod (p := p) (Γ := Γ) hM.toFLModule n (lift.evalL (ρ g ℓ)) =
    TcrisHom.galAction _ _ g
      (TcrisHom.reduceAcrisToMod (p := p) (Γ := Γ) hM.toFLModule n (lift.evalL ℓ))
  rw [lift.evalL_galAct g ℓ]
  ext m
  exact (AcrisMod.galAct_mk n (toGp g) _).symm

end EvalLAndModPow

/-! ============================================================================================
## Section 3: Compatibility with `compToBcrisLattice` & Integral Injectivity
============================================================================================ -/

section ComparisonCompatibility

variable {p : ℕ} [hp : ThePrime p] {Γ : Type*} [Group Γ] [OverGp Γ p]

/-- `algebraMap ℤ_[p] (Bcris (p := p))` is injective (factoring through `Bcris.toBmax : B_cris → B_max`
where `ℚ_[p] ↪ B_max` is injective). -/
lemma algebraMap_zp_Bcris_injective :
    Function.Injective (algebraMap ℤ_[p] (Bcris (p := p))) := by
  have hcomp : ((Bcris.toBmax (p := p)).toRingHom ∘ algebraMap ℤ_[p] (Bcris (p := p))) =
      algebraMap ℤ_[p] (Bmax (p := p)) :=
    funext fun c => (Bcris.toBmax (p := p)).commutes c
  have hBmax_inj : Function.Injective (algebraMap ℤ_[p] (Bmax (p := p))) := by
    have hq : algebraMap ℤ_[p] (Bmax (p := p)) =
        (algebraMap ℚ_[p] (Bmax (p := p))).comp (algebraMap ℤ_[p] ℚ_[p]) :=
      IsScalarTower.algebraMap_eq ℤ_[p] ℚ_[p] (Bmax (p := p))
    rw [hq]
    exact (RingHom.injective (algebraMap ℚ_[p] (Bmax (p := p)))).comp
      (FaithfulSMul.algebraMap_injective ℤ_[p] ℚ_[p])
  exact Function.Injective.of_comp (f := (Bcris.toBmax (p := p)).toRingHom) (hcomp.symm ▸ hBmax_inj)

/-- For any finite free `ℤ_[p]`-lattice `L`, the canonical inclusion `ℓ ↦ (1 : B_cris) ⊗ₜ ℓ`
into `B_cris ⊗[ℤ_[p]] L` is injective. -/
lemma one_tmul_Bcris_injective {L : Type*} [AddCommGroup L] [Module ℤ_[p] L]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℤ_[p] L) :
    Function.Injective (fun ℓ : L => (1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] ℓ) := by
  intro ℓ₁ ℓ₂ h
  dsimp only at h
  let bB := b.baseChange (Bcris (p := p))
  apply b.ext_elem
  intro i
  apply algebraMap_zp_Bcris_injective (p := p)
  have hcoord : ∀ ℓ : L, bB.repr ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] ℓ) i =
      algebraMap ℤ_[p] (Bcris (p := p)) (b.repr ℓ i) := by
    intro ℓ
    conv_lhs => rw [← b.sum_repr ℓ, tmul_sum, map_sum]
    rw [Finsupp.finsetSum_apply]
    have hterm : ∀ j : ι,
        bB.repr ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] (b.repr ℓ j • b j)) i =
        if j = i then algebraMap ℤ_[p] (Bcris (p := p)) (b.repr ℓ j) else 0 := by
      intro j
      rw [TensorProduct.tmul_smul, ← algebraMap_smul (Bcris (p := p)) (b.repr ℓ j), map_smul,
        Finsupp.smul_apply, smul_eq_mul]
      have hbj : (1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] b j = bB j := by
        simp [bB, Module.Basis.baseChange_apply]
      rw [hbj, bB.repr_self, Finsupp.single_apply]
      split_ifs <;> simp
    simp_rw [hterm]
    simp
  rw [← hcoord ℓ₁, ← hcoord ℓ₂, h]

set_option maxHeartbeats 400000 in
/-- **Compatibility of `eval_L` with `IsStronglyDivisible.compToBcrisLattice`**:
Whenever `eComp : B_cris ⊗ M ≃ B_cris ⊗ L^∨` extends `lift.toAcrisTensor` (i.e.
`eComp (1 ⊗ m) = (algebraMap Acris Bcris ⊗ id) (lift.toAcrisTensor m)`), the composite
`L —eval_L→ T_cris^*(M, A_cris) —compToBcrisLattice→ B_cris ⊗ L` is the canonical
inclusion `ℓ ↦ (1 : B_cris) ⊗ₜ ℓ`. -/
theorem AcrisIntegralLift.compToBcrisLattice_evalL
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
    (ℓ : L) :
    hM.compToBcrisLattice b eComp (lift.evalL ℓ) = (1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] ℓ := by
  have hdual : ∀ φ : Module.Dual ℤ_[p] L,
      hM.compToBcrisDual eComp (lift.evalL ℓ) φ =
        algebraMap ℤ_[p] (Bcris (p := p)) (φ ℓ) := by
    intro φ
    dsimp only [IsStronglyDivisible.compToBcrisDual, LinearMap.coe_mk, AddHom.coe_mk]
    have htarget : algebraMap ℤ_[p] (Bcris (p := p)) (φ ℓ) =
        evalAt (p := p) (Bcris (p := p)) ℓ
          (eComp (eComp.symm ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] φ))) := by
      rw [LinearEquiv.apply_symm_apply, evalAt_tmul, Algebra.smul_def, mul_one]
    rw [htarget]
    generalize eComp.symm ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] φ) = z
    induction z using TensorProduct.inductionOn with
    | tmul c m =>
      have hcm : c ⊗ₜ[ℤ_[p]] m = c • ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] m) := by
        rw [smul_tmul', smul_eq_mul, mul_one]
      rw [hcm, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, heComp m, evalAt_map_left]
      congr 1
      change (1 : Bcris (p := p)) *
          algebraMap (Acris (p := p)) (Bcris (p := p))
            (evalAt (p := p) (Acris (p := p)) ℓ (lift.toAcrisTensor m)) = _
      rw [one_mul]
      rfl
    | add z₁ z₂ hz₁ hz₂ =>
      simp only [map_add, hz₁, hz₂]
  change ∑ i : ι, (hM.compToBcrisDual eComp (lift.evalL ℓ) (b.dualBasis i)) ⊗ₜ[ℤ_[p]] b i =
    (1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] ℓ
  simp_rw [hdual]
  have hsum : ∑ i : ι, (algebraMap ℤ_[p] (Bcris (p := p)) (b.dualBasis i ℓ)) ⊗ₜ[ℤ_[p]] b i =
      ∑ i : ι, (1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] ((b.dualBasis i ℓ) • b i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [TensorProduct.tmul_smul, ← algebraMap_smul (Bcris (p := p)), smul_tmul', smul_eq_mul,
      mul_one]
  rw [hsum, ← tmul_sum]
  congr 1
  have hrepr : ∀ i : ι, b.dualBasis i ℓ = b.repr ℓ i := fun i => by
    conv_lhs => rw [← b.sum_repr ℓ, map_sum]
    have hterm : ∀ j : ι, b.dualBasis i (b.repr ℓ j • b j) = if j = i then b.repr ℓ j else 0 := by
      intro j
      rw [map_smul, b.dualBasis_apply_self, smul_eq_mul]
      split_ifs with hji
      · rw [hji, mul_one]
      · rw [mul_zero]
    simp_rw [hterm]
    simp
  simp_rw [hrepr]
  exact b.sum_repr ℓ

/-- **Integral Injectivity of `eval_L`** (Fontaine–Laffaille Theorem 8.4, injectivity):
whenever `M ⊂ D_cris(L^∨)` admits a compatible `B_cris`-comparison isomorphism
`B_cris ⊗ M ≃ B_cris ⊗ L^∨`, the integral realization map `eval_L : L → T_cris^*(M, A_cris)`
is injective. -/
theorem AcrisIntegralLift.evalL_injective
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
          LinearMap.id (lift.toAcrisTensor m)) :
    Function.Injective lift.evalL := by
  intro ℓ₁ ℓ₂ h
  apply one_tmul_Bcris_injective (p := p) b
  dsimp only
  rw [← lift.compToBcrisLattice_evalL b eComp heComp ℓ₁,
    ← lift.compToBcrisLattice_evalL b eComp heComp ℓ₂, h]

/-- **Exact Saturation Criterion for Integral Bijectivity**:
given a compatible `B_cris`-comparison isomorphism `eComp : B_cris ⊗ M ≃ B_cris ⊗ L^∨` such that
`compToBcrisLattice b eComp` is injective on `T_cris^*(M)`, `eval_L` is bijective if and only
if the image of `compToBcrisLattice b eComp` lies inside `1 ⊗ L ⊂ B_cris ⊗ L`. -/
theorem AcrisIntegralLift.evalL_bijective_iff_range_compToBcrisLattice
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
    (hcomp_inj : Function.Injective (hM.compToBcrisLattice b eComp)) :
    Function.Bijective lift.evalL ↔
      ∀ f : TcrisHom hM.toFLModule ((AcrisPeriodTarget (p := p)).compGroupHom (toGp (Γ := Γ))),
        ∃ ℓ : L, hM.compToBcrisLattice b eComp f = (1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] ℓ := by
  constructor
  · intro hbij f
    obtain ⟨ℓ, rfl⟩ := hbij.2 f
    exact ⟨ℓ, lift.compToBcrisLattice_evalL b eComp heComp ℓ⟩
  · intro hrange
    refine ⟨lift.evalL_injective b eComp heComp, fun f => ?_⟩
    obtain ⟨ℓ, hℓ⟩ := hrange f
    refine ⟨ℓ, hcomp_inj ?_⟩
    rw [lift.compToBcrisLattice_evalL b eComp heComp ℓ, hℓ]

end ComparisonCompatibility

/-! ============================================================================================
## Section 4: Surjectivity of Reduction `T_cris^*(M, A_cris) ↠ T_cris^*(M, A_cris / p^n)`
   and General Mod-`p^n` Bijectivity Criterion
============================================================================================ -/

section ReductionSurjectivity

variable {p : ℕ} [hp : ThePrime p] {Γ : Type*} [Group Γ] [OverGp Γ p]

/-- Surjectivity half of the Five Lemma for `AddCommGroup`s. -/
private lemma short_five_lemma_surjective {A₁ B₁ C₁ A₂ B₂ C₂ : Type*}
    [AddCommGroup A₁] [AddCommGroup B₁] [AddCommGroup C₁]
    [AddCommGroup A₂] [AddCommGroup B₂] [AddCommGroup C₂]
    (i₁ : A₁ →+ B₁) (p₁ : B₁ →+ C₁)
    (i₂ : A₂ →+ B₂) (p₂ : B₂ →+ C₂)
    (fA : A₁ →+ A₂) (fB : B₁ →+ B₂) (fC : C₁ →+ C₂)
    (hp₁ : Function.Surjective p₁)
    (hex₂ : Set.range i₂ = {b | p₂ b = 0})
    (hcomm₁ : ∀ a, fB (i₁ a) = i₂ (fA a))
    (hcomm₂ : ∀ b, p₂ (fB b) = fC (p₁ b))
    (hfA : Function.Surjective fA) (hfC : Function.Surjective fC) :
    Function.Surjective fB := by
  intro b₂
  obtain ⟨c₁, hc₁⟩ := hfC (p₂ b₂)
  obtain ⟨b₁, hb₁⟩ := hp₁ c₁
  have hp2_diff : p₂ (b₂ - fB b₁) = 0 := by
    rw [map_sub, hcomm₂, hb₁, hc₁, sub_self]
  have hmem : b₂ - fB b₁ ∈ Set.range i₂ := by rw [hex₂]; exact hp2_diff
  rcases hmem with ⟨a₂, ha₂⟩
  obtain ⟨a₁, ha₁⟩ := hfA a₂
  refine ⟨b₁ + i₁ a₁, ?_⟩
  rw [map_add, hcomm₁, ha₁, ha₂, add_sub_cancel]

/-- Naturality of `TcrisHom.reduceAcrisToMod` with respect to `FLModule.Hom`. -/
lemma TcrisHom.reduceAcrisToMod_natural {A B : FLModule ℤ_[p] (RingHom.id ℤ_[p]) p}
    (u : FLModule.Hom A B) (n : ℕ)
    (f : TcrisHom B ((AcrisPeriodTarget (p := p)).compGroupHom (toGp (Γ := Γ)))) :
    TcrisHom.map ((AcrisModPeriodTarget (p := p) n).compGroupHom (toGp (Γ := Γ))) u
        (TcrisHom.reduceAcrisToMod (p := p) (Γ := Γ) B n f) =
      TcrisHom.reduceAcrisToMod (p := p) (Γ := Γ) A n
        (TcrisHom.map ((AcrisPeriodTarget (p := p)).compGroupHom (toGp (Γ := Γ))) u f) :=
  TcrisHom.ext fun _ => rfl

/-- Helper: `AcrisMod.mk n ((p^n * c) • x) = 0`. -/
private lemma AcrisMod.mk_p_pow_mul_smul_zero (n : ℕ) (c : ℤ_[p]) (x : Acris (p := p)) :
    AcrisMod.mk (p := p) n (((p : ℤ_[p]) ^ n * c) • x) = 0 := by
  rw [mul_smul, Algebra.smul_def, map_pow, map_natCast, map_mul]
  have h0 : AcrisMod.mk (p := p) n ((p : Acris (p := p)) ^ n) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  rw [h0, zero_mul]

/-- **Surjectivity of Mod-`p^n` Reduction on `T_cris^*` for Modules with Rank-1 Dévissage**:
for every `M : FLModule ℤ_[p] id p` admitting a rank-1 dévissage, the reduction map
`T_cris^*(M, A_cris) → T_cris^*(M, A_cris / p^n)` is surjective, and its kernel is
precisely `p^n • T_cris^*(M, A_cris)`. -/
theorem TcrisHom.reduceAcrisToMod_surjective_and_ker_of_devissage
    {M : FLModule ℤ_[p] (RingHom.id ℤ_[p]) p} (hM : FLModule.HasRankOneDevissage M) (n : ℕ) :
    Function.Surjective (TcrisHom.reduceAcrisToMod (p := p) (Γ := Γ) M n) ∧
      LinearMap.ker (TcrisHom.reduceAcrisToMod (p := p) (Γ := Γ) M n) =
        Ideal.span {(p : ℤ_[p]) ^ n} •
          (⊤ : Submodule ℤ_[p]
            (TcrisHom M ((AcrisPeriodTarget (p := p)).compGroupHom (toGp (Γ := Γ))))) := by
  have hfundAcris : ((AcrisPeriodTarget (p := p)).compGroupHom (toGp (Γ := Γ))).FundExactSurj :=
    AcrisPeriodTarget.fundExactSurj (p := p)
  have hfundMod : ((AcrisModPeriodTarget (p := p) n).compGroupHom (toGp (Γ := Γ))).FundExactSurj :=
    AcrisModPeriodTarget.fundExactSurj (p := p) n
  induction hM with
  | zero B hsub =>
    constructor
    · intro g
      refine ⟨0, TcrisHom.ext fun b => ?_⟩
      have hb0 : b = 0 := hsub.elim b 0
      rw [hb0, map_zero, map_zero]
    · apply le_antisymm
      · intro f _
        have hf0 : f = 0 := TcrisHom.ext fun b => by
          have hb0 : b = 0 := hsub.elim b 0
          rw [hb0, map_zero, map_zero]
        rw [hf0]
        exact Submodule.zero_mem _
      · rw [Submodule.smul_le]
        intro a ha f _
        rcases Ideal.mem_span_singleton.mp ha with ⟨c, rfl⟩
        rw [LinearMap.mem_ker]
        ext b
        have hb0 : b = 0 := hsub.elim b 0
        rw [hb0, map_zero, map_zero]
  | rankOne s hs B isoF isoG hfg hgf =>
    have hrankOne :
        Function.Surjective
          (TcrisHom.reduceAcrisToMod (p := p) (Γ := Γ)
            (FLModule.rankOne ℤ_[p] (RingHom.id ℤ_[p]) p s hs) n) ∧
        LinearMap.ker
          (TcrisHom.reduceAcrisToMod (p := p) (Γ := Γ)
            (FLModule.rankOne ℤ_[p] (RingHom.id ℤ_[p]) p s hs) n) =
          Ideal.span {(p : ℤ_[p]) ^ n} • (⊤ : Submodule ℤ_[p] _) := by
      let e1 := TcrisHom.equivCyclotomicAcris (p := p) s hs
      let e2 := TcrisHom.equivCyclotomicAcrisMod (p := p) n s hs
      let idAcris :
          TcrisHom (FLModule.rankOne ℤ_[p] (RingHom.id ℤ_[p]) p s hs)
            ((AcrisPeriodTarget (p := p)).compGroupHom (toGp (Γ := Γ))) ≃ₗ[ℤ_[p]]
          TcrisHom (FLModule.rankOne ℤ_[p] (RingHom.id ℤ_[p]) p s hs)
            (AcrisPeriodTarget (p := p)) :=
        { toFun := fun f => ⟨f.toLinearMap, f.map_fil, f.comm_divFrob⟩
          invFun := fun f => ⟨f.toLinearMap, f.map_fil, f.comm_divFrob⟩
          map_add' := fun _ _ => TcrisHom.ext fun _ => rfl
          map_smul' := fun _ _ => TcrisHom.ext fun _ => rfl
          left_inv := fun _ => TcrisHom.ext fun _ => rfl
          right_inv := fun _ => TcrisHom.ext fun _ => rfl }
      let idMod :
          TcrisHom (FLModule.rankOne ℤ_[p] (RingHom.id ℤ_[p]) p s hs)
            ((AcrisModPeriodTarget (p := p) n).compGroupHom (toGp (Γ := Γ))) ≃ₗ[ℤ_[p]]
          TcrisHom (FLModule.rankOne ℤ_[p] (RingHom.id ℤ_[p]) p s hs)
            (AcrisModPeriodTarget (p := p) n) :=
        { toFun := fun f => ⟨f.toLinearMap, f.map_fil, f.comm_divFrob⟩
          invFun := fun f => ⟨f.toLinearMap, f.map_fil, f.comm_divFrob⟩
          map_add' := fun _ _ => TcrisHom.ext fun _ => rfl
          map_smul' := fun _ _ => TcrisHom.ext fun _ => rfl
          left_inv := fun _ => TcrisHom.ext fun _ => rfl
          right_inv := fun _ => TcrisHom.ext fun _ => rfl }
      have hcomm : ∀ b : ℤ_[p],
          idMod (TcrisHom.reduceAcrisToMod (p := p) (Γ := Γ) _ n (idAcris.symm (e1.symm b))) =
            e2.symm (Submodule.Quotient.mk b) := by
        intro b
        ext a
        change AcrisMod.mk n ((e1.symm b).toLinearMap a) =
          (e2.symm (Submodule.Quotient.mk b)).toLinearMap a
        rw [TcrisHom.equivCyclotomicAcris_symm_apply, TcrisHom.equivCyclotomicAcrisMod_symm_mk_apply]
        have h1 := (AcrisMod.mk (p := p) n).toLinearMap.map_smul a (b • Acris.tFontaine (p := p) ^ s)
        have h2 := (AcrisMod.mk (p := p) n).toLinearMap.map_smul b (Acris.tFontaine (p := p) ^ s)
        exact h1.trans (congrArg (a • ·) h2)
      constructor
      · intro g
        obtain ⟨b, hb⟩ := Submodule.Quotient.mk_surjective _ (e2 (idMod g))
        refine ⟨idAcris.symm (e1.symm b), idMod.injective ?_⟩
        rw [hcomm b, hb, LinearEquiv.symm_apply_apply]
      · apply le_antisymm
        · intro f hf
          rw [LinearMap.mem_ker] at hf
          set b : ℤ_[p] := e1 (idAcris f)
          have hf_eq : f = idAcris.symm (e1.symm b) := by simp [b]
          have h0 : e2.symm (Submodule.Quotient.mk b) = 0 := by
            rw [← hcomm b, ← hf_eq, hf, map_zero]
          have hq0 : (Submodule.Quotient.mk b : QuotSpan ((p : ℤ_[p]) ^ n)) = 0 :=
            e2.symm.injective (h0.trans (map_zero e2.symm).symm)
          have hdvd : (p : ℤ_[p]) ^ n ∣ b :=
            Ideal.mem_span_singleton.mp ((Submodule.Quotient.mk_eq_zero _).mp hq0)
          rcases hdvd with ⟨c, hc⟩
          have hf_smul : f = ((p : ℤ_[p]) ^ n) • idAcris.symm (e1.symm c) := by
            rw [hf_eq, hc, ← smul_eq_mul, map_smul, map_smul]
          rw [hf_smul]
          exact Submodule.smul_mem_smul (Ideal.subset_span rfl) trivial
        · rw [Submodule.smul_le]
          intro a ha f _
          rcases Ideal.mem_span_singleton.mp ha with ⟨c, rfl⟩
          rw [LinearMap.mem_ker]
          ext m
          exact AcrisMod.mk_p_pow_mul_smul_zero n c (asAcris' (f.toLinearMap m))
    let eA : TcrisHom (FLModule.rankOne ℤ_[p] (RingHom.id ℤ_[p]) p s hs)
        ((AcrisPeriodTarget (p := p)).compGroupHom (toGp (Γ := Γ))) ≃ₗ[ℤ_[p]]
      TcrisHom B ((AcrisPeriodTarget (p := p)).compGroupHom (toGp (Γ := Γ))) :=
      { toFun := TcrisHom.map _ isoF
        invFun := TcrisHom.map _ isoG
        map_add' := map_add _
        map_smul' := fun _ _ => TcrisHom.ext fun _ => rfl
        left_inv := fun f => TcrisHom.ext fun x => congrArg f.toLinearMap (hfg x)
        right_inv := fun f => TcrisHom.ext fun y => congrArg f.toLinearMap (hgf y) }
    let eM : TcrisHom (FLModule.rankOne ℤ_[p] (RingHom.id ℤ_[p]) p s hs)
        ((AcrisModPeriodTarget (p := p) n).compGroupHom (toGp (Γ := Γ))) ≃ₗ[ℤ_[p]]
      TcrisHom B ((AcrisModPeriodTarget (p := p) n).compGroupHom (toGp (Γ := Γ))) :=
      { toFun := TcrisHom.map _ isoF
        invFun := TcrisHom.map _ isoG
        map_add' := map_add _
        map_smul' := fun _ _ => TcrisHom.ext fun _ => rfl
        left_inv := fun f => TcrisHom.ext fun x => congrArg f.toLinearMap (hfg x)
        right_inv := fun f => TcrisHom.ext fun y => congrArg f.toLinearMap (hgf y) }
    constructor
    · intro g
      obtain ⟨f₀, hf₀⟩ := hrankOne.1 (eM.symm g)
      refine ⟨eA f₀, ?_⟩
      change TcrisHom.reduceAcrisToMod (p := p) (Γ := Γ) B n (TcrisHom.map _ isoF f₀) = g
      rw [← TcrisHom.reduceAcrisToMod_natural isoF n f₀, hf₀]
      exact eM.apply_symm_apply g
    · apply le_antisymm
      · intro f hf
        rw [LinearMap.mem_ker] at hf
        have h0 : TcrisHom.reduceAcrisToMod (p := p) (Γ := Γ) _ n (eA.symm f) = 0 := by
          change TcrisHom.reduceAcrisToMod (p := p) (Γ := Γ) _ n (TcrisHom.map _ isoG f) = 0
          rw [← TcrisHom.reduceAcrisToMod_natural isoG n f, hf, map_zero]
        have hmem : eA.symm f ∈ Ideal.span {(p : ℤ_[p]) ^ n} • (⊤ : Submodule ℤ_[p] _) :=
          hrankOne.2 ▸ LinearMap.mem_ker.mpr h0
        have hmap := Submodule.mem_map_of_mem (f := eA.toLinearMap) hmem
        rw [LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply] at hmap
        rw [Submodule.map_smul'', Submodule.map_top, LinearEquiv.range] at hmap
        exact hmap
      · rw [Submodule.smul_le]
        intro a ha f _
        rcases Ideal.mem_span_singleton.mp ha with ⟨c, rfl⟩
        rw [LinearMap.mem_ker]
        ext m
        exact AcrisMod.mk_p_pow_mul_smul_zero n c (asAcris' (f.toLinearMap m))
  | ext SB h₁ h₂ ih₁ ih₂ =>
    have hEX₁ := TcrisHom.shortExact_of_devissage
      ((AcrisPeriodTarget (p := p)).compGroupHom (toGp (Γ := Γ))) hfundAcris SB h₂
    have hEX₂ := TcrisHom.shortExact_of_devissage
      ((AcrisModPeriodTarget (p := p) n).compGroupHom (toGp (Γ := Γ))) hfundMod SB h₂
    have hsurj : Function.Surjective (TcrisHom.reduceAcrisToMod (p := p) (Γ := Γ) _ n) :=
      short_five_lemma_surjective
        (TcrisHom.map _ SB.π) (TcrisHom.map _ SB.ι)
        (TcrisHom.map _ SB.π) (TcrisHom.map _ SB.ι)
        (TcrisHom.reduceAcrisToMod (p := p) (Γ := Γ) _ n).toAddMonoidHom
        (TcrisHom.reduceAcrisToMod (p := p) (Γ := Γ) _ n).toAddMonoidHom
        (TcrisHom.reduceAcrisToMod (p := p) (Γ := Γ) _ n).toAddMonoidHom
        hEX₁.2.2 hEX₂.2.1
        (fun f => (TcrisHom.reduceAcrisToMod_natural SB.π n f).symm)
        (fun f => TcrisHom.reduceAcrisToMod_natural SB.ι n f)
        ih₂.1 ih₁.1
    refine ⟨hsurj, le_antisymm ?_ ?_⟩
    · intro f hf
      rw [LinearMap.mem_ker] at hf
      have hι0 : TcrisHom.reduceAcrisToMod (p := p) (Γ := Γ) _ n (TcrisHom.map _ SB.ι f) = 0 := by
        rw [← TcrisHom.reduceAcrisToMod_natural SB.ι n f, hf, map_zero]
      have hι_mem : TcrisHom.map ((AcrisPeriodTarget (p := p)).compGroupHom (toGp (Γ := Γ))) SB.ι f ∈
          Ideal.span {(p : ℤ_[p]) ^ n} • (⊤ : Submodule ℤ_[p] _) :=
        ih₁.2 ▸ LinearMap.mem_ker.mpr hι0
      rcases (mem_p_pow_smul_top_iff (p := p) n _).mp hι_mem with ⟨g₁, hg₁⟩
      obtain ⟨g, hg⟩ := hEX₁.2.2 g₁
      have hmap_smul_ι : ∀ (c : ℤ_[p]) (x : TcrisHom _ _),
          TcrisHom.map ((AcrisPeriodTarget (p := p)).compGroupHom (toGp (Γ := Γ))) SB.ι (c • x) =
            c • TcrisHom.map ((AcrisPeriodTarget (p := p)).compGroupHom (toGp (Γ := Γ))) SB.ι x :=
        fun _ _ => TcrisHom.ext fun _ => rfl
      have hdiff_ker : TcrisHom.map _ SB.ι (f - ((p : ℤ_[p]) ^ n) • g) = 0 := by
        rw [map_sub, hmap_smul_ι, hg, hg₁, sub_self]
      have hdiff_range : f - ((p : ℤ_[p]) ^ n) • g ∈ Set.range (TcrisHom.map _ SB.π) := by
        rw [hEX₁.2.1]; exact hdiff_ker
      rcases hdiff_range with ⟨h, hh⟩
      have hred_h : TcrisHom.map _ SB.π (TcrisHom.reduceAcrisToMod (p := p) (Γ := Γ) _ n h) = 0 := by
        rw [TcrisHom.reduceAcrisToMod_natural SB.π n h, hh, map_sub, hf, zero_sub, neg_eq_zero]
        ext m
        have h0 := AcrisMod.mk_p_pow_mul_smul_zero n (1 : ℤ_[p]) (asAcris' (g.toLinearMap m))
        rw [mul_one] at h0
        exact h0
      have hh0 : TcrisHom.reduceAcrisToMod (p := p) (Γ := Γ) _ n h = 0 :=
        hEX₂.1 (hred_h.trans (map_zero _).symm)
      have hh_mem : h ∈ Ideal.span {(p : ℤ_[p]) ^ n} • (⊤ : Submodule ℤ_[p] _) :=
        ih₂.2 ▸ LinearMap.mem_ker.mpr hh0
      rcases (mem_p_pow_smul_top_iff (p := p) n _).mp hh_mem with ⟨h', hh'⟩
      have hmap_smul_π : ∀ (c : ℤ_[p]) (x : TcrisHom _ _),
          TcrisHom.map ((AcrisPeriodTarget (p := p)).compGroupHom (toGp (Γ := Γ))) SB.π (c • x) =
            c • TcrisHom.map ((AcrisPeriodTarget (p := p)).compGroupHom (toGp (Γ := Γ))) SB.π x :=
        fun _ _ => TcrisHom.ext fun _ => rfl
      have hf_eq : f = ((p : ℤ_[p]) ^ n) • (g + TcrisHom.map _ SB.π h') := by
        rw [smul_add, ← hmap_smul_π, hh', hh]
        abel
      rw [hf_eq]
      exact Submodule.smul_mem_smul (Ideal.subset_span rfl) trivial
    · rw [Submodule.smul_le]
      intro a ha f _
      rcases Ideal.mem_span_singleton.mp ha with ⟨c, rfl⟩
      rw [LinearMap.mem_ker]
      ext m
      exact AcrisMod.mk_p_pow_mul_smul_zero n c (asAcris' (f.toLinearMap m))

/-- **General Mod-`p^n` Realization Isomorphism (Fontaine–Laffaille Theorem 8.4, Part 3(c))**:
if `M ⊂ D_cris(L^∨)` is a strongly divisible lattice admitting a rank-1 dévissage and an
`AcrisIntegralLift` whose integral realization `eval_L` is bijective (equivalently,
`compToBcrisLattice` is injective and lands in `1 ⊗ L`), then `eval_{L, n}` is a
`Γ`-equivariant bijection `L / p^n L ≃ₗ[ℤ_[p]] T_cris^*(M / p^n M, A_cris / p^n)`
for every `n : ℕ`. -/
theorem AcrisIntegralLift.evalLMod_bijective_of_evalL_bijective
    {L : Type*} [AddCommGroup L] [Module ℤ_[p] L]
    {ρ : Representation ℤ_[p] Γ L}
    {M : @Submodule ℤ_[p] (Dcris (p := p) (dualRep ρ)) _ _ (Dcris.moduleCoeff (p := p) (dualRep ρ))}
    {hM : IsStronglyDivisible (p := p) (dualRep ρ) M}
    (lift : AcrisIntegralLift (p := p) ρ hM)
    (hdev : FLModule.HasRankOneDevissage hM.toFLModule)
    (hbij : Function.Bijective lift.evalL) (n : ℕ) :
    Function.Bijective (lift.evalLMod n) := by
  obtain ⟨hsurj_red, hker_red⟩ :=
    TcrisHom.reduceAcrisToMod_surjective_and_ker_of_devissage (p := p) (Γ := Γ) hdev n
  let eMod := TcrisHom.modPowEquiv (p := p) (Γ := Γ) hM.toFLModule hM.sat_p_zp n
  constructor
  · intro q₁ q₂ hq
    obtain ⟨ℓ₁, rfl⟩ := Submodule.Quotient.mk_surjective _ q₁
    obtain ⟨ℓ₂, rfl⟩ := Submodule.Quotient.mk_surjective _ q₂
    have hdiff0 : TcrisHom.reduceAcrisToMod (p := p) (Γ := Γ) hM.toFLModule n
        (lift.evalL (ℓ₁ - ℓ₂)) = 0 := by
      have h1 := congrArg eMod hq
      change TcrisHom.reduceAcrisToMod (p := p) (Γ := Γ) hM.toFLModule n (lift.evalL ℓ₁) =
        TcrisHom.reduceAcrisToMod (p := p) (Γ := Γ) hM.toFLModule n (lift.evalL ℓ₂) at h1
      rw [map_sub, map_sub, h1, sub_self]
    have hmem : lift.evalL (ℓ₁ - ℓ₂) ∈ Ideal.span {(p : ℤ_[p]) ^ n} • (⊤ : Submodule ℤ_[p] _) :=
      hker_red ▸ LinearMap.mem_ker.mpr hdiff0
    rcases (mem_p_pow_smul_top_iff (p := p) n _).mp hmem with ⟨f, hf⟩
    obtain ⟨ℓ, rfl⟩ := hbij.2 f
    have hsub : ℓ₁ - ℓ₂ = ((p : ℤ_[p]) ^ n) • ℓ :=
      hbij.1 (by rw [map_smul, hf])
    rw [Submodule.Quotient.eq, hsub]
    exact Submodule.smul_mem_smul (Ideal.subset_span rfl) trivial
  · intro g
    obtain ⟨f, hf⟩ := hsurj_red (eMod g)
    obtain ⟨ℓ, rfl⟩ := hbij.2 f
    refine ⟨Submodule.Quotient.mk ℓ, eMod.injective ?_⟩
    exact hf

end ReductionSurjectivity

/-! ============================================================================================
## Section 5: Compatibility with Extensions & Five-Lemma Bijectivity (Theorem 8.4, Parts 3(b) & 4)
============================================================================================ -/

section ExtensionCompatibility

variable {p : ℕ} [hp : ThePrime p] {Γ : Type*} [Group Γ] [OverGp Γ p]

/-- **Compatibility of `eval_L` with a Morphism of Prescribed Lattices (Contravariant)**:
given a `Γ`-equivariant map `u : L₁ →ₗ[ℤ_[p]] L₂` and an `FLModule.Hom` `v : M₂ → M₁`
intertwining `lift₁` and `lift₂` via `u.dualMap` (i.e.
`lift₁.toAcrisTensor (v m₂) = (id ⊗ u.dualMap) (lift₂.toAcrisTensor m₂)`),
the realization square commutes:
`TcrisHom.map _ v (lift₁.evalL ℓ₁) = lift₂.evalL (u ℓ₁)`. -/
theorem AcrisIntegralLift.evalL_natural
    {L₁ L₂ : Type*} [AddCommGroup L₁] [Module ℤ_[p] L₁] [AddCommGroup L₂] [Module ℤ_[p] L₂]
    {ρ₁ : Representation ℤ_[p] Γ L₁} {ρ₂ : Representation ℤ_[p] Γ L₂}
    {M₁ : @Submodule ℤ_[p] (Dcris (p := p) (dualRep ρ₁)) _ _ (Dcris.moduleCoeff (p := p) (dualRep ρ₁))}
    {M₂ : @Submodule ℤ_[p] (Dcris (p := p) (dualRep ρ₂)) _ _ (Dcris.moduleCoeff (p := p) (dualRep ρ₂))}
    {hM₁ : IsStronglyDivisible (p := p) (dualRep ρ₁) M₁}
    {hM₂ : IsStronglyDivisible (p := p) (dualRep ρ₂) M₂}
    (lift₁ : AcrisIntegralLift (p := p) ρ₁ hM₁)
    (lift₂ : AcrisIntegralLift (p := p) ρ₂ hM₂)
    (u : L₁ →ₗ[ℤ_[p]] L₂)
    (v : FLModule.Hom hM₂.toFLModule hM₁.toFLModule)
    (hcompat : ∀ m₂ : M₂,
      lift₁.toAcrisTensor (v.toLinearMap m₂) =
        TensorProduct.map (LinearMap.id : Acris (p := p) →ₗ[ℤ_[p]] Acris (p := p)) u.dualMap
          (lift₂.toAcrisTensor m₂))
    (ℓ₁ : L₁) :
    TcrisHom.map ((AcrisPeriodTarget (p := p)).compGroupHom (toGp (Γ := Γ))) v (lift₁.evalL ℓ₁) =
      lift₂.evalL (u ℓ₁) := by
  ext m₂
  change evalAt (p := p) (Acris (p := p)) ℓ₁ (lift₁.toAcrisTensor (v.toLinearMap m₂)) =
    evalAt (p := p) (Acris (p := p)) (u ℓ₁) (lift₂.toAcrisTensor m₂)
  rw [hcompat m₂, evalAt_map_dual]

/-- Mod-`p^n` reduction of a linear map `u : L₁ →ₗ[ℤ_[p]] L₂`. -/
def modPowLinearMap {L₁ L₂ : Type*} [AddCommGroup L₁] [Module ℤ_[p] L₁]
    [AddCommGroup L₂] [Module ℤ_[p] L₂] (u : L₁ →ₗ[ℤ_[p]] L₂) (n : ℕ) :
    (L₁ ⧸ (Ideal.span {(p : ℤ_[p]) ^ n} • (⊤ : Submodule ℤ_[p] L₁))) →ₗ[ℤ_[p]]
      (L₂ ⧸ (Ideal.span {(p : ℤ_[p]) ^ n} • (⊤ : Submodule ℤ_[p] L₂))) :=
  Submodule.mapQ _ _ u (by
    rw [Submodule.smul_le]
    intro a ha x _
    rw [Submodule.mem_comap, map_smul]
    exact Submodule.smul_mem_smul ha trivial)

/-- Linear map underlying `FLModule.Hom.modPow`. -/
private def FLModule.Hom.modPowLinear {M₂ M₁ : FLModule ℤ_[p] (RingHom.id ℤ_[p]) p}
    (hsat₂ : ∀ (i : ℕ) (x : M₂.Carrier), (p : ℤ_[p]) • x ∈ M₂.fil i → x ∈ M₂.fil i)
    (hsat₁ : ∀ (i : ℕ) (x : M₁.Carrier), (p : ℤ_[p]) • x ∈ M₁.fil i → x ∈ M₁.fil i)
    (v : FLModule.Hom M₂ M₁) (n : ℕ) :
    (M₂.modPow hsat₂ n).Carrier →ₗ[ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ n}]
      (M₁.modPow hsat₁ n).Carrier where
  toFun := modPowLinearMap v.toLinearMap n
  map_add' := (modPowLinearMap v.toLinearMap n).map_add'
  map_smul' := fun q x => by
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective q
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    change Submodule.Quotient.mk (v.toLinearMap (c • m)) =
      (Ideal.Quotient.mk _ c) • Submodule.Quotient.mk (v.toLinearMap m)
    rw [map_smul]
    rfl

private lemma FLModule.Hom.modPow_map_fil {M₂ M₁ : FLModule ℤ_[p] (RingHom.id ℤ_[p]) p}
    (hsat₂ : ∀ (i : ℕ) (x : M₂.Carrier), (p : ℤ_[p]) • x ∈ M₂.fil i → x ∈ M₂.fil i)
    (hsat₁ : ∀ (i : ℕ) (x : M₁.Carrier), (p : ℤ_[p]) • x ∈ M₁.fil i → x ∈ M₁.fil i)
    (v : FLModule.Hom M₂ M₁) (n j : ℕ) :
    Submodule.map (FLModule.Hom.modPowLinear hsat₂ hsat₁ v n) ((M₂.modPow hsat₂ n).fil j) ≤
      (M₁.modPow hsat₁ n).fil j := by
  rintro _ ⟨_, ⟨m, hm, rfl⟩, rfl⟩
  exact ⟨v.toLinearMap m, v.map_fil j ⟨m, hm, rfl⟩, rfl⟩

/-- Mod-`p^n` reduction of an `FLModule.Hom v : M₂ → M₁` between `p`-saturated FL modules. -/
def FLModule.Hom.modPow {M₂ M₁ : FLModule ℤ_[p] (RingHom.id ℤ_[p]) p}
    (hsat₂ : ∀ (i : ℕ) (x : M₂.Carrier), (p : ℤ_[p]) • x ∈ M₂.fil i → x ∈ M₂.fil i)
    (hsat₁ : ∀ (i : ℕ) (x : M₁.Carrier), (p : ℤ_[p]) • x ∈ M₁.fil i → x ∈ M₁.fil i)
    (v : FLModule.Hom M₂ M₁) (n : ℕ) :
    FLModule.Hom (M₂.modPow hsat₂ n) (M₁.modPow hsat₁ n) where
  toLinearMap := FLModule.Hom.modPowLinear hsat₂ hsat₁ v n
  map_fil := FLModule.Hom.modPow_map_fil hsat₂ hsat₁ v n
  comm_divFrob j q := by
    let I : Ideal ℤ_[p] := Ideal.span {(p : ℤ_[p]) ^ n}
    obtain ⟨m, hm, hqm⟩ : ∃ m : M₂.Carrier, m ∈ M₂.fil j ∧
        Submodule.mkQ (I • (⊤ : Submodule ℤ_[p] M₂.Carrier)) m = q.1 := q.2
    have h1 := FLModule.modPow_divFrob_mk M₂ hsat₂ n j m hm q hqm
    have hqm' : Submodule.mkQ (I • (⊤ : Submodule ℤ_[p] M₁.Carrier)) (v.toLinearMap m) =
        FLModule.Hom.modPowLinear hsat₂ hsat₁ v n q.1 := by
      rw [← hqm]; rfl
    have h2 := FLModule.modPow_divFrob_mk M₁ hsat₁ n j (v.toLinearMap m)
      (v.map_fil j ⟨m, hm, rfl⟩)
      ⟨FLModule.Hom.modPowLinear hsat₂ hsat₁ v n q.1,
        FLModule.Hom.modPow_map_fil hsat₂ hsat₁ v n j ⟨q.1, q.2, rfl⟩⟩
      hqm'
    exact (congrArg (FLModule.Hom.modPowLinear hsat₂ hsat₁ v n) h1).trans
      ((congrArg (Submodule.mkQ (I • (⊤ : Submodule ℤ_[p] M₁.Carrier)))
        (v.comm_divFrob j ⟨m, hm⟩)).trans h2.symm)

/-- **Mod-`p^n` Compatibility of `eval_{L, n}` with Morphisms (Contravariant)**:
`TcrisHom.map _ (v.modPow n) (lift₁.evalLMod n q₁) = lift₂.evalLMod n (modPowLinearMap u n q₁)`. -/
theorem AcrisIntegralLift.evalLMod_natural
    {L₁ L₂ : Type*} [AddCommGroup L₁] [Module ℤ_[p] L₁] [AddCommGroup L₂] [Module ℤ_[p] L₂]
    {ρ₁ : Representation ℤ_[p] Γ L₁} {ρ₂ : Representation ℤ_[p] Γ L₂}
    {M₁ : @Submodule ℤ_[p] (Dcris (p := p) (dualRep ρ₁)) _ _ (Dcris.moduleCoeff (p := p) (dualRep ρ₁))}
    {M₂ : @Submodule ℤ_[p] (Dcris (p := p) (dualRep ρ₂)) _ _ (Dcris.moduleCoeff (p := p) (dualRep ρ₂))}
    {hM₁ : IsStronglyDivisible (p := p) (dualRep ρ₁) M₁}
    {hM₂ : IsStronglyDivisible (p := p) (dualRep ρ₂) M₂}
    (lift₁ : AcrisIntegralLift (p := p) ρ₁ hM₁)
    (lift₂ : AcrisIntegralLift (p := p) ρ₂ hM₂)
    (u : L₁ →ₗ[ℤ_[p]] L₂)
    (v : FLModule.Hom hM₂.toFLModule hM₁.toFLModule)
    (hcompat : ∀ m₂ : M₂,
      lift₁.toAcrisTensor (v.toLinearMap m₂) =
        TensorProduct.map (LinearMap.id : Acris (p := p) →ₗ[ℤ_[p]] Acris (p := p)) u.dualMap
          (lift₂.toAcrisTensor m₂))
    (n : ℕ) (q₁ : L₁ ⧸ (Ideal.span {(p : ℤ_[p]) ^ n} • (⊤ : Submodule ℤ_[p] L₁))) :
    TcrisHom.map ((AcrisModPeriodTargetQuot (p := p) n).compGroupHom (toGp (Γ := Γ)))
        (v.modPow hM₂.sat_p_zp hM₁.sat_p_zp n) (lift₁.evalLMod n q₁) =
      lift₂.evalLMod n (modPowLinearMap u n q₁) := by
  obtain ⟨ℓ₁, rfl⟩ := Submodule.Quotient.mk_surjective _ q₁
  apply (TcrisHom.modPowEquiv (p := p) (Γ := Γ) hM₂.toFLModule hM₂.sat_p_zp n).injective
  ext m₂
  change AcrisMod.mk n ((lift₁.evalL ℓ₁).toLinearMap (v.toLinearMap m₂)) =
    AcrisMod.mk n ((lift₂.evalL (u ℓ₁)).toLinearMap m₂)
  have h := congrArg (fun f : TcrisHom _ _ => f.toLinearMap m₂)
    (AcrisIntegralLift.evalL_natural lift₁ lift₂ u v hcompat ℓ₁)
  exact congrArg (AcrisMod.mk (p := p) n) h

/-- **Short Exactness of Mod-`p^n` Reduction for a Short Exact Sequence of Lattices**:
if `0 → L₁ —ι→ L —π→ L₂ → 0` is exact and `L₂` is `p`-torsion-free, then
`0 → L₁/p^n —ι_n→ L/p^n —π_n→ L₂/p^n → 0` is exact. -/
lemma modPowLinearMap_shortExact
    {L₁ L L₂ : Type*} [AddCommGroup L₁] [Module ℤ_[p] L₁]
    [AddCommGroup L] [Module ℤ_[p] L] [AddCommGroup L₂] [Module ℤ_[p] L₂]
    (ι : L₁ →ₗ[ℤ_[p]] L) (π : L →ₗ[ℤ_[p]] L₂)
    (hι : Function.Injective ι) (hπ : Function.Surjective π)
    (hex : LinearMap.range ι = LinearMap.ker π)
    (htf : ∀ x : L₂, (p : ℤ_[p]) • x = 0 → x = 0) (n : ℕ) :
    Function.Injective (modPowLinearMap ι n) ∧
      Set.range (modPowLinearMap ι n) = {q | modPowLinearMap π n q = 0} ∧
      Function.Surjective (modPowLinearMap π n) := by
  have htf_pow : ∀ (m : ℕ) (x : L₂), ((p : ℤ_[p]) ^ m) • x = 0 → x = 0 := by
    intro m
    induction m with
    | zero => intro x hx; simpa using hx
    | succ m ih =>
      intro x hx
      apply ih
      apply htf
      simpa [_root_.pow_succ', mul_smul] using hx
  refine ⟨?_, ?_, ?_⟩
  · intro q₁ q₂ hq
    obtain ⟨x₁, rfl⟩ := Submodule.Quotient.mk_surjective _ q₁
    obtain ⟨x₂, rfl⟩ := Submodule.Quotient.mk_surjective _ q₂
    rw [Submodule.Quotient.eq]
    have hdiff : ι (x₁ - x₂) ∈ Ideal.span {(p : ℤ_[p]) ^ n} • (⊤ : Submodule ℤ_[p] L) := by
      rw [map_sub]
      exact (Submodule.Quotient.eq _).mp hq
    rcases (mem_p_pow_smul_top_iff (p := p) n (ι (x₁ - x₂))).mp hdiff with ⟨y, hy⟩
    have hπy : ((p : ℤ_[p]) ^ n) • π y = 0 := by
      rw [← map_smul, hy]
      exact LinearMap.mem_ker.mp (hex ▸ ⟨x₁ - x₂, rfl⟩)
    have hy0 : π y = 0 := htf_pow n (π y) hπy
    have hy_range : y ∈ LinearMap.range ι := hex.symm ▸ LinearMap.mem_ker.mpr hy0
    rcases hy_range with ⟨z, rfl⟩
    have hz : x₁ - x₂ = ((p : ℤ_[p]) ^ n) • z := hι (by rw [map_smul, hy])
    rw [hz]
    exact Submodule.smul_mem_smul (Ideal.subset_span rfl) trivial
  · ext q
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    simp only [Set.mem_range, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨q₁, hq₁⟩
      obtain ⟨x₁, rfl⟩ := Submodule.Quotient.mk_surjective _ q₁
      rw [← hq₁]
      change Submodule.Quotient.mk (π (ι x₁)) = 0
      rw [LinearMap.mem_ker.mp (hex ▸ ⟨x₁, rfl⟩)]
      exact Submodule.Quotient.mk_zero _
    · intro h0
      have hπy : π y ∈ Ideal.span {(p : ℤ_[p]) ^ n} • (⊤ : Submodule ℤ_[p] L₂) :=
        (Submodule.Quotient.mk_eq_zero _).mp h0
      rcases (mem_p_pow_smul_top_iff (p := p) n (π y)).mp hπy with ⟨z₂, hz₂⟩
      obtain ⟨z, rfl⟩ := hπ z₂
      have hker : π (y - ((p : ℤ_[p]) ^ n) • z) = 0 := by
        rw [map_sub, map_smul, hz₂, sub_self]
      rcases hex.symm ▸ LinearMap.mem_ker.mpr hker with ⟨x₁, hx₁⟩
      refine ⟨Submodule.Quotient.mk x₁, ?_⟩
      change Submodule.Quotient.mk (ι x₁) = Submodule.Quotient.mk y
      rw [Submodule.Quotient.eq, hx₁]
      have hneg : y - ((p : ℤ_[p]) ^ n) • z - y = ((p : ℤ_[p]) ^ n) • (-z) := by
        rw [smul_neg]; abel
      rw [hneg]
      exact Submodule.smul_mem_smul (Ideal.subset_span rfl) trivial
  · intro q₂
    obtain ⟨y₂, rfl⟩ := Submodule.Quotient.mk_surjective _ q₂
    obtain ⟨y, rfl⟩ := hπ y₂
    exact ⟨Submodule.Quotient.mk y, rfl⟩

/-- **Integral Realization Bijectivity for Extensions (Fontaine–Laffaille Theorem 8.4, Part 3(b))**:
given a short exact sequence `0 → L₁ —ι→ L —π→ L₂ → 0` of prescribed crystalline lattices and a
compatible strict short exact sequence `0 → M₂ —u→ M —v→ M₁ → 0` of strongly divisible lattices
with `AcrisIntegralLift`s, if `M₁` admits a rank-1 dévissage and `lift₁.evalL`, `lift₂.evalL`
are bijective, then `lift.evalL : L → T_cris^*(M, A_cris)` is bijective. -/
theorem AcrisIntegralLift.evalL_bijective_of_ext.{u}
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
    Function.Bijective lift.evalL := by
  have hEX := TcrisHom.shortExact_of_devissage
    ((AcrisPeriodTarget (p := p)).compGroupHom (toGp (Γ := Γ)))
    (AcrisPeriodTarget.fundExactSurj (p := p)) S hdev₁
  have hexL : Set.range ι.toAddMonoidHom = {b | π.toAddMonoidHom b = 0} := by
    ext b
    change b ∈ LinearMap.range ι ↔ b ∈ LinearMap.ker π
    rw [hex]
  exact short_five_lemma_bijective
    ι.toAddMonoidHom π.toAddMonoidHom
    (TcrisHom.map ((AcrisPeriodTarget (p := p)).compGroupHom (toGp (Γ := Γ))) S.π)
    (TcrisHom.map ((AcrisPeriodTarget (p := p)).compGroupHom (toGp (Γ := Γ))) S.ι)
    lift₁.evalL.toAddMonoidHom lift.evalL.toAddMonoidHom lift₂.evalL.toAddMonoidHom
    hι hπ hexL
    hEX.1 hEX.2.2 hEX.2.1
    (fun ℓ₁ => (AcrisIntegralLift.evalL_natural lift₁ lift ι S.π hcompat_ι ℓ₁).symm)
    (fun ℓ => AcrisIntegralLift.evalL_natural lift lift₂ π S.ι hcompat_π ℓ)
    hbij₁ hbij₂

/-- **Mod-`p^n` Realization Bijectivity for Extensions (Fontaine–Laffaille Theorem 8.4, Part 3(b))**:
under the same extension setup with `L₂` `p`-torsion-free, if `lift₁.evalLMod n` and
`lift₂.evalLMod n` are bijective, then
`lift.evalLMod n : L / p^n L → T_cris^*(M / p^n M, A_cris / p^n)` is bijective. -/
theorem AcrisIntegralLift.evalLMod_bijective_of_ext.{u}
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
    Function.Bijective (lift.evalLMod n) := by
  have hEX_L := modPowLinearMap_shortExact (p := p) ι π hι hπ hex htf₂ n
  have hEX_M := TcrisHom.shortExact_of_devissage
    ((AcrisModPeriodTarget (p := p) n).compGroupHom (toGp (Γ := Γ)))
    (AcrisModPeriodTarget.fundExactSurj (p := p) n) S hdev₁
  let e₁ := TcrisHom.modPowEquiv (p := p) (Γ := Γ) hM₁.toFLModule hM₁.sat_p_zp n
  let e := TcrisHom.modPowEquiv (p := p) (Γ := Γ) hM.toFLModule hM.sat_p_zp n
  let e₂ := TcrisHom.modPowEquiv (p := p) (Γ := Γ) hM₂.toFLModule hM₂.sat_p_zp n
  have hbij_comp : Function.Bijective (e.toLinearMap.comp (lift.evalLMod n)) := by
    refine short_five_lemma_bijective
      (modPowLinearMap ι n).toAddMonoidHom (modPowLinearMap π n).toAddMonoidHom
      (TcrisHom.map ((AcrisModPeriodTarget (p := p) n).compGroupHom (toGp (Γ := Γ))) S.π)
      (TcrisHom.map ((AcrisModPeriodTarget (p := p) n).compGroupHom (toGp (Γ := Γ))) S.ι)
      (e₁.toLinearMap.comp (lift₁.evalLMod n)).toAddMonoidHom
      (e.toLinearMap.comp (lift.evalLMod n)).toAddMonoidHom
      (e₂.toLinearMap.comp (lift₂.evalLMod n)).toAddMonoidHom
      hEX_L.1 hEX_L.2.2 hEX_L.2.1
      hEX_M.1 hEX_M.2.2 hEX_M.2.1
      (fun q₁ => by
        have hnat := congrArg e (AcrisIntegralLift.evalLMod_natural lift₁ lift ι S.π hcompat_ι n q₁)
        exact hnat.symm)
      (fun q => by
        exact congrArg e₂ (AcrisIntegralLift.evalLMod_natural lift lift₂ π S.ι hcompat_π n q))
      (e₁.bijective.comp hbij₁) (e₂.bijective.comp hbij₂)
  exact (Function.Bijective.of_comp_iff' e.bijective _).mp hbij_comp

end ExtensionCompatibility

/-! ============================================================================================
## Section 6: Rank-1 Crystalline Lattices & Concrete Nonzero Examples
============================================================================================ -/

section RankOneRealization

variable {p : ℕ} [hp : ThePrime p]

/-- Canonical `OverGp (Gp p) p` instance via the identity homomorphism on `Gp p`. -/
local instance instOverGpSelfRealization : OverGp (Gp p) p where
  toGp := MonoidHom.id (Gp p)
  isOpen_range := ⟨by simp⟩

/-- `Acris.toBdRPlus Acris.tFontaine` is associated to `New.Period.tPeriod` in `BdRPlus`. -/
private lemma Acris.associated_toBdRPlus_tFontaine_tPeriod :
    Associated (New.Period.tPeriod (p := p) : BdRPlus (p := p))
      (Acris.toBdRPlus (p := p) (Acris.tFontaine (p := p))) := by
  have h1 : Associated (Acris.toBdRPlus (p := p) (Acris.ofAinf (mu (p := p))))
      (Acris.toBdRPlus (p := p) (Acris.tFontaine (p := p))) :=
    (Acris.associated_mu_tFontaine (p := p)).map (Acris.toBdRPlus (p := p))
  rw [Acris.toBdRPlus_ofAinf, ← xi_mul_tau, map_mul] at h1
  have htau : IsUnit (algebraMap (Ainf (p := p)) (BdRPlus (p := p)) (tau (p := p))) := by simp
  have h2 : Associated (algebraMap (Ainf (p := p)) (BdRPlus (p := p)) (xi (p := p)))
      (algebraMap (Ainf (p := p)) (BdRPlus (p := p)) (xi (p := p)) *
        algebraMap (Ainf (p := p)) (BdRPlus (p := p)) (tau (p := p))) :=
    associated_mul_unit_right _ _ htau
  exact (BdRPlus.associated_xi_tPeriod (p := p)).symm.trans (h2.trans h1)

/-- Canonical `Γ`-fixed element `d_r = Acris.toBmax (t₀^r) ⊗ₜ id ∈ D_cris(dualRep (cyclotomicRep r))`. -/
def rankOneDcrisGen (r : ℕ) : Dcris (p := p) (dualRep (cyclotomicRep (p := p) r)) :=
  ⟨Acris.toBmax (p := p) (Acris.tFontaine (p := p) ^ r) ⊗ₜ[ℤ_[p]]
      (LinearMap.id : ℤ_[p] →ₗ[ℤ_[p]] ℤ_[p]), by
    rw [Dcris.mem_iff]
    intro g
    change (g • Acris.toBmax (p := p) (Acris.tFontaine (p := p) ^ r)) ⊗ₜ[ℤ_[p]]
        dualRep (cyclotomicRep (p := p) r) g (LinearMap.id : ℤ_[p] →ₗ[ℤ_[p]] ℤ_[p]) =
      Acris.toBmax (p := p) (Acris.tFontaine (p := p) ^ r) ⊗ₜ[ℤ_[p]]
        (LinearMap.id : ℤ_[p] →ₗ[ℤ_[p]] ℤ_[p])
    have hgal : g • Acris.toBmax (p := p) (Acris.tFontaine (p := p) ^ r) =
        ((cyclotomicGp g : ℤ_[p]) ^ r) • Acris.toBmax (p := p) (Acris.tFontaine (p := p) ^ r) := by
      rw [← Acris.toBmax_galAct g, Acris.galAct_tFontaine_pow, map_smul]
    have hdual : dualRep (cyclotomicRep (p := p) r) g (LinearMap.id : ℤ_[p] →ₗ[ℤ_[p]] ℤ_[p]) =
        (((cyclotomicGp g⁻¹ : ℤ_[p]) ^ r)) • (LinearMap.id : ℤ_[p] →ₗ[ℤ_[p]] ℤ_[p]) :=
      LinearMap.ext fun _ => rfl
    rw [hgal, hdual, TensorProduct.smul_tmul, smul_smul]
    have hcancel : (cyclotomicGp g : ℤ_[p]) ^ r * (cyclotomicGp g⁻¹ : ℤ_[p]) ^ r = 1 := by
      rw [← mul_pow, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one, one_pow]
    rw [hcancel, one_smul]⟩

lemma rankOneDcrisGen_frob (r : ℕ) :
    Dcris.frobQp (p := p) (dualRep (cyclotomicRep (p := p) r)) (rankOneDcrisGen (p := p) r) =
      ((p : ℚ_[p]) ^ r) • rankOneDcrisGen (p := p) r := by
  apply Subtype.ext
  change tensorAction (Bmax (p := p)) ((Multiplicative.ofAdd 1, 1) : FrobGal (p := p)) 1
      (Acris.toBmax (p := p) (Acris.tFontaine (p := p) ^ r) ⊗ₜ[ℤ_[p]]
        (LinearMap.id : ℤ_[p] →ₗ[ℤ_[p]] ℤ_[p])) =
    ((p : ℚ_[p]) ^ r) •
      (Acris.toBmax (p := p) (Acris.tFontaine (p := p) ^ r) ⊗ₜ[ℤ_[p]]
        (LinearMap.id : ℤ_[p] →ₗ[ℤ_[p]] ℤ_[p]))
  simp only [tensorAction, TensorProduct.map_tmul, DistribSMul.toLinearMap_apply,
    LinearMap.restrictScalars_apply, Module.End.one_apply]
  have hfrob : ((Multiplicative.ofAdd 1, 1) : FrobGal (p := p)) •
      Acris.toBmax (p := p) (Acris.tFontaine (p := p) ^ r) =
      ((p : ℚ_[p]) ^ r) • Acris.toBmax (p := p) (Acris.tFontaine (p := p) ^ r) := by
    change frobEnd (Acris.toBmax (p := p) (Acris.tFontaine (p := p) ^ r)) = _
    have htoBmax_frob : ∀ a : Acris (p := p),
        frobEnd (Acris.toBmax (p := p) a) = Acris.toBmax (p := p) (Acris.frob a) := by
      intro a
      change frobEnd (algebraMap (BPlus (p := p)) (Bmax (p := p))
          (algebraMap (Amax (p := p)) (BPlus (p := p)) (Acris.toAmax a))) =
        algebraMap (BPlus (p := p)) (Bmax (p := p))
          (algebraMap (Amax (p := p)) (BPlus (p := p)) (Acris.toAmax (Acris.frob a)))
      rw [Acris.toAmax_frob, frobEnd_algebraMap, frobEnd_algebraMap]
    rw [htoBmax_frob, map_pow, Acris.frob_tFontaine, mul_pow, map_mul, map_pow, map_natCast,
      Algebra.smul_def]
    conv_rhs => rw [map_pow, map_natCast]
  rw [hfrob, smul_tmul']

lemma rankOneDcrisGen_mem_hodgeFil (r : ℕ) :
    rankOneDcrisGen (p := p) r ∈ Dcris.hodgeFil (p := p) (dualRep (cyclotomicRep (p := p) r)) (r : ℤ) := by
  obtain ⟨u, hu⟩ := Acris.associated_toBdRPlus_tFontaine_tPeriod (p := p)
  refine ⟨((u : BdRPlus (p := p)) ^ r) ⊗ₜ[ℤ_[p]] (LinearMap.id : ℤ_[p] →ₗ[ℤ_[p]] ℤ_[p]), trivial, ?_⟩
  change ((tUnit (p := p) ^ (r : ℤ) : (BdR (p := p))ˣ) : BdR (p := p)) •
      (algebraMap (BdRPlus (p := p)) (BdR (p := p)) ((u : BdRPlus (p := p)) ^ r) ⊗ₜ[ℤ_[p]]
        (LinearMap.id : ℤ_[p] →ₗ[ℤ_[p]] ℤ_[p])) =
    algebraMap (Bmax (p := p)) (BdR (p := p))
      (Acris.toBmax (p := p) (Acris.tFontaine (p := p) ^ r)) ⊗ₜ[ℤ_[p]]
      (LinearMap.id : ℤ_[p] →ₗ[ℤ_[p]] ℤ_[p])
  rw [smul_tmul']
  congr 1
  have ht_eq : algebraMap (Bmax (p := p)) (BdR (p := p))
      (Acris.toBmax (p := p) (Acris.tFontaine (p := p) ^ r)) =
      algebraMap (BdRPlus (p := p)) (BdR (p := p))
        (Acris.toBdRPlus (p := p) (Acris.tFontaine (p := p) ^ r)) := by
    change algebraMap (Bmax (p := p)) (BdR (p := p))
        (algebraMap (BPlus (p := p)) (Bmax (p := p)) (Acris.toBPlus _)) =
      algebraMap (BdRPlus (p := p)) (BdR (p := p))
        (algebraMap (BPlus (p := p)) (BdRPlus (p := p)) (Acris.toBPlus _))
    rw [← IsScalarTower.algebraMap_apply (BPlus (p := p)) (Bmax (p := p)) (BdR (p := p)),
      ← IsScalarTower.algebraMap_apply (BPlus (p := p)) (BdRPlus (p := p)) (BdR (p := p))]
  rw [ht_eq, map_pow (Acris.toBdRPlus (p := p)), ← hu, mul_pow, map_mul, map_pow, map_pow,
    smul_eq_mul]
  rfl

lemma rankOneDcrisGen_not_mem_hodgeFil_succ (r : ℕ) {c : ℤ_[p]} (hc : c ≠ 0) :
    c • rankOneDcrisGen (p := p) r ∉
      Dcris.hodgeFil (p := p) (dualRep (cyclotomicRep (p := p) r)) ((r + 1 : ℕ) : ℤ) := by
  intro hmem
  rcases hmem with ⟨y, -, hy⟩
  have hev := congrArg (evalAt (p := p) (BdR (p := p)) (1 : ℤ_[p])) hy
  rw [LinearMap.smul_apply, map_smul, smul_eq_mul, evalAt_periodTensorMap_BdRPlus] at hev
  have hrhs : evalAt (p := p) (BdR (p := p)) (1 : ℤ_[p])
      (periodTensorMap (Bmax (p := p)) (BdR (p := p)) LinearMap.id
        (c • rankOneDcrisGen (p := p) r).1) =
      algebraMap (BdRPlus (p := p)) (BdR (p := p))
        (c • Acris.toBdRPlus (p := p) (Acris.tFontaine (p := p) ^ r)) := by
    rw [← Dcris.coeffAction_zp_eq_smul]
    change evalAt (p := p) (BdR (p := p)) (1 : ℤ_[p])
        (algebraMap (Bmax (p := p)) (BdR (p := p))
          (Acris.toBmax (p := p) (Acris.tFontaine (p := p) ^ r)) ⊗ₜ[ℤ_[p]]
            (c • (LinearMap.id : ℤ_[p] →ₗ[ℤ_[p]] ℤ_[p]))) = _
    rw [evalAt_tmul]
    change (c * 1) • algebraMap (Bmax (p := p)) (BdR (p := p))
        (Acris.toBmax (p := p) (Acris.tFontaine (p := p) ^ r)) = _
    rw [mul_one, Algebra.smul_def, Algebra.smul_def, map_mul,
      ← IsScalarTower.algebraMap_apply ℤ_[p] (BdRPlus (p := p)) (BdR (p := p))]
    congr 1
    change algebraMap (Bmax (p := p)) (BdR (p := p))
        (algebraMap (BPlus (p := p)) (Bmax (p := p)) (Acris.toBPlus _)) =
      algebraMap (BdRPlus (p := p)) (BdR (p := p))
        (algebraMap (BPlus (p := p)) (BdRPlus (p := p)) (Acris.toBPlus _))
    rw [← IsScalarTower.algebraMap_apply (BPlus (p := p)) (Bmax (p := p)) (BdR (p := p)),
      ← IsScalarTower.algebraMap_apply (BPlus (p := p)) (BdRPlus (p := p)) (BdR (p := p))]
  rw [hrhs] at hev
  have ht_pow : (((tUnit (p := p) ^ ((r + 1 : ℕ) : ℤ) : (BdR (p := p))ˣ) : BdR (p := p))) =
      algebraMap (BdRPlus (p := p)) (BdR (p := p))
        ((New.Period.tPeriod (p := p) : BdRPlus (p := p)) ^ (r + 1)) := by
    rw [Units.val_zpow_eq_zpow_val, zpow_natCast, map_pow]
    rfl
  rw [ht_pow, ← map_mul] at hev
  have hplus := IsFractionRing.injective (BdRPlus (p := p)) (BdR (p := p)) hev
  obtain ⟨u, hu⟩ := Acris.associated_toBdRPlus_tFontaine_tPeriod (p := p)
  rw [Algebra.smul_def, map_pow, ← hu, mul_pow] at hplus
  have hdvd : (New.Period.tPeriod (p := p) : BdRPlus (p := p)) ∣
      algebraMap ℤ_[p] (BdRPlus (p := p)) c * (u : BdRPlus (p := p)) ^ r := by
    have htr_ne : (New.Period.tPeriod (p := p) : BdRPlus (p := p)) ^ r ≠ 0 :=
      pow_ne_zero r (prime_tPeriod (p := p)).ne_zero
    refine ⟨evalAt (p := p) (BdRPlus (p := p)) (1 : ℤ_[p]) y, ?_⟩
    apply mul_right_cancel₀ htr_ne
    calc algebraMap ℤ_[p] (BdRPlus (p := p)) c * (u : BdRPlus (p := p)) ^ r *
            (New.Period.tPeriod (p := p) : BdRPlus (p := p)) ^ r
        = algebraMap ℤ_[p] (BdRPlus (p := p)) c *
            ((New.Period.tPeriod (p := p) : BdRPlus (p := p)) ^ r * (u : BdRPlus (p := p)) ^ r) := by ring
      _ = (New.Period.tPeriod (p := p) : BdRPlus (p := p)) ^ (r + 1) *
            evalAt (p := p) (BdRPlus (p := p)) (1 : ℤ_[p]) y := hplus.symm
      _ = (New.Period.tPeriod (p := p) : BdRPlus (p := p)) * evalAt (p := p) (BdRPlus (p := p)) (1 : ℤ_[p]) y *
            (New.Period.tPeriod (p := p) : BdRPlus (p := p)) ^ r := by
            rw [pow_succ]; ring
  have hc_unit : IsUnit (algebraMap ℤ_[p] (BdRPlus (p := p)) c * (u : BdRPlus (p := p)) ^ r) := by
    have hq : IsUnit (algebraMap ℤ_[p] ℚ_[p] c) :=
      IsUnit.mk0 _ (fun h0 => hc (FaithfulSMul.algebraMap_injective ℤ_[p] ℚ_[p] (h0.trans (map_zero _).symm)))
    have hc1 : IsUnit (algebraMap ℤ_[p] (BdRPlus (p := p)) c) := by
      simpa [← IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (BdRPlus (p := p))] using
        hq.map (algebraMap ℚ_[p] (BdRPlus (p := p)))
    exact hc1.mul (u.isUnit.pow r)
  exact (prime_tPeriod (p := p)).not_isUnit (isUnit_of_dvd_unit hdvd hc_unit)

lemma rankOneDcrisGen_smul_inj (r : ℕ) {c₁ c₂ : ℤ_[p]}
    (h : c₁ • rankOneDcrisGen (p := p) r = c₂ • rankOneDcrisGen (p := p) r) :
    c₁ = c₂ := by
  by_contra hne
  have hsub0 : (c₁ - c₂) • rankOneDcrisGen (p := p) r = 0 := by
    apply Subtype.ext
    change (c₁ - c₂) • (rankOneDcrisGen (p := p) r).1 = 0
    rw [← algebraMap_smul (Bmax (p := p)) (c₁ - c₂), map_sub, sub_smul,
      algebraMap_smul (Bmax (p := p)), algebraMap_smul (Bmax (p := p)), sub_eq_zero]
    exact congrArg Subtype.val h
  have hmem : (c₁ - c₂) • rankOneDcrisGen (p := p) r ∈
      Dcris.hodgeFil (p := p) (dualRep (cyclotomicRep (p := p) r)) ((r + 1 : ℕ) : ℤ) := by
    rw [hsub0]; exact Submodule.zero_mem _
  exact rankOneDcrisGen_not_mem_hodgeFil_succ r (sub_ne_zero.mpr hne) hmem

/-- Helper: `p^{-i} • frobQp (c • d_r) = (p^{r - i} * c) • d_r` for `i ≤ r`. -/
private lemma rankOneDcrisGen_divFrob_eq (r i : ℕ) (hir : i ≤ r) (c : ℤ_[p]) :
    ((p : ℚ_[p]) ^ i)⁻¹ •
        Dcris.frobQp (p := p) (dualRep (cyclotomicRep (p := p) r))
          (c • rankOneDcrisGen (p := p) r) =
      ((p : ℤ_[p]) ^ (r - i) * c) • rankOneDcrisGen (p := p) r := by
  rw [← Dcris.coeffAction_zp_eq_smul]
  have hcomm : Dcris.frobQp (p := p) (dualRep (cyclotomicRep (p := p) r))
      (Dcris.coeffAction (p := p) (dualRep (cyclotomicRep (p := p) r)) c (rankOneDcrisGen (p := p) r)) =
      Dcris.coeffAction (p := p) (dualRep (cyclotomicRep (p := p) r)) c
        (Dcris.frobQp (p := p) (dualRep (cyclotomicRep (p := p) r)) (rankOneDcrisGen (p := p) r)) :=
    (Dcris.coeffAction_comm_frob (p := p) (dualRep (cyclotomicRep (p := p) r)) c _).symm
  rw [hcomm, ← Dcris.coeffAction_comm_smul_Qp, rankOneDcrisGen_frob, smul_smul]
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hexp : ((p : ℚ_[p]) ^ i)⁻¹ * (p : ℚ_[p]) ^ r = (p : ℚ_[p]) ^ (r - i) := by
    have hpr : (p : ℚ_[p]) ^ r = (p : ℚ_[p]) ^ i * (p : ℚ_[p]) ^ (r - i) := by
      rw [← pow_add, Nat.add_sub_of_le hir]
    rw [hpr, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero i hp0), one_mul]
  rw [hexp, Dcris.coeffAction_zp_eq_smul,
    show (p : ℚ_[p]) ^ (r - i) = algebraMap ℤ_[p] ℚ_[p] ((p : ℤ_[p]) ^ (r - i)) by simp,
    algebraMap_smul, smul_smul, mul_comm]

/-- **Canonical Rank-1 Strongly Divisible Lattice `M_r = ℤ_[p] • d_r ⊂ D_cris(ℤ_[p](r)^∨)`**. -/
def rankOneStronglyDivisibleSubmodule (r : ℕ) :
    @Submodule ℤ_[p] (Dcris (p := p) (dualRep (cyclotomicRep (p := p) r))) _ _
      (Dcris.moduleCoeff (p := p) (dualRep (cyclotomicRep (p := p) r))) :=
  @Submodule.mk ℤ_[p] (Dcris (p := p) (dualRep (cyclotomicRep (p := p) r))) _ _
    (Dcris.moduleCoeff (p := p) (dualRep (cyclotomicRep (p := p) r)))
    (toAddSubmonoid :=
      { carrier := {d | ∃ c : ℤ_[p], c • rankOneDcrisGen (p := p) r = d}
        add_mem' := by
          rintro _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
          exact ⟨c₁ + c₂, add_smul c₁ c₂ _⟩
        zero_mem' := ⟨0, zero_smul _ _⟩ })
    (smul_mem' := by
      rintro a _ ⟨c, rfl⟩
      refine ⟨a * c, ?_⟩
      change (a * c) • rankOneDcrisGen (p := p) r =
        Dcris.coeffAction (p := p) (dualRep (cyclotomicRep (p := p) r)) a
          (c • rankOneDcrisGen (p := p) r)
      rw [Dcris.coeffAction_zp_eq_smul, mul_smul])

lemma mem_rankOneStronglyDivisibleSubmodule_iff (r : ℕ)
    (d : Dcris (p := p) (dualRep (cyclotomicRep (p := p) r))) :
    d ∈ rankOneStronglyDivisibleSubmodule (p := p) r ↔
      ∃ c : ℤ_[p], c • rankOneDcrisGen (p := p) r = d := Iff.rfl

/-- Proof that `M_r = ℤ_[p] • d_r ⊂ D_cris(ℤ_[p](r)^∨)` is strongly divisible for `0 ≤ r < p - 1`. -/
theorem rankOneStronglyDivisible (r : ℕ) (hr : r < p - 1) :
    IsStronglyDivisible (p := p) (dualRep (cyclotomicRep (p := p) r))
      (rankOneStronglyDivisibleSubmodule (p := p) r) := by
  refine
    { fil_zero := fun d hd => by
        rcases (mem_rankOneStronglyDivisibleSubmodule_iff r d).mp hd with ⟨c, rfl⟩
        rw [← Dcris.coeffAction_zp_eq_smul]
        exact Dcris.coeffAction_mem_hodgeFil _ c 0
          (Dcris.hodgeFil_antitone _ (Int.natCast_nonneg r) (rankOneDcrisGen_mem_hodgeFil r))
      fil_top := fun d hd hfil => by
        rcases (mem_rankOneStronglyDivisibleSubmodule_iff r d).mp hd with ⟨c, rfl⟩
        by_cases hc : c = 0
        · rw [hc, zero_smul]
        · exfalso
          exact rankOneDcrisGen_not_mem_hodgeFil_succ r hc
            (Dcris.hodgeFil_antitone _ (Int.ofNat_le.mpr (by omega)) hfil)
      divFrob_mem := fun i d hd hfil => by
        rcases (mem_rankOneStronglyDivisibleSubmodule_iff r d).mp hd with ⟨c, rfl⟩
        by_cases hir : i ≤ r
        · exact (mem_rankOneStronglyDivisibleSubmodule_iff r _).mpr
            ⟨(p : ℤ_[p]) ^ (r - i) * c, (rankOneDcrisGen_divFrob_eq r i hir c).symm⟩
        · have hc0 : c = 0 := by
            by_contra hc
            exact rankOneDcrisGen_not_mem_hodgeFil_succ r hc
              (Dcris.hodgeFil_antitone _ (Int.ofNat_le.mpr (by omega)) hfil)
          rw [hc0, zero_smul, map_zero, smul_zero]
          exact (mem_rankOneStronglyDivisibleSubmodule_iff r 0).mpr ⟨0, zero_smul _ _⟩
      span_divFrob := by
        let _ : Module ℤ_[p] (Dcris (p := p) (dualRep (cyclotomicRep (p := p) r))) :=
          Dcris.moduleCoeff (p := p) (dualRep (cyclotomicRep (p := p) r))
        apply le_antisymm
        · rw [Submodule.span_le]
          rintro _ ⟨_, ⟨i, rfl⟩, ⟨d, hdM, hdFil, rfl⟩⟩
          rcases (mem_rankOneStronglyDivisibleSubmodule_iff r d).mp hdM with ⟨c, rfl⟩
          by_cases hir : i.1 ≤ r
          · exact (mem_rankOneStronglyDivisibleSubmodule_iff r _).mpr
              ⟨(p : ℤ_[p]) ^ (r - i.1) * c, (rankOneDcrisGen_divFrob_eq r i.1 hir c).symm⟩
          · have hc0 : c = 0 := by
              by_contra hc
              exact rankOneDcrisGen_not_mem_hodgeFil_succ r hc
                (Dcris.hodgeFil_antitone _ (Int.ofNat_le.mpr (by omega)) hdFil)
            have h0 : c • rankOneDcrisGen (p := p) r = 0 := by
              rw [hc0]; exact Subtype.ext (zero_smul ℤ_[p] _)
            rw [h0, map_zero, smul_zero]
            exact (mem_rankOneStronglyDivisibleSubmodule_iff r 0).mpr ⟨0, Subtype.ext (zero_smul ℤ_[p] _)⟩
        · intro d hd
          rcases (mem_rankOneStronglyDivisibleSubmodule_iff r d).mp hd with ⟨c, rfl⟩
          have hmem_gen : rankOneDcrisGen (p := p) r ∈ Submodule.span ℤ_[p]
              (⋃ i : Fin (p - 1),
                { y : Dcris (p := p) (dualRep (cyclotomicRep (p := p) r)) |
                  ∃ x ∈ rankOneStronglyDivisibleSubmodule (p := p) r,
                    x ∈ Dcris.hodgeFil (p := p) (dualRep (cyclotomicRep (p := p) r)) (i.1 : ℤ) ∧
                    y = ((p : ℚ_[p]) ^ i.1)⁻¹ •
                      Dcris.frobQp (p := p) (dualRep (cyclotomicRep (p := p) r)) x }) := by
            refine Submodule.subset_span ?_
            refine Set.mem_iUnion.mpr ⟨⟨r, hr⟩, ?_⟩
            refine ⟨rankOneDcrisGen (p := p) r,
              (mem_rankOneStronglyDivisibleSubmodule_iff r _).mpr ⟨1, Subtype.ext (one_smul ℤ_[p] _)⟩,
              rankOneDcrisGen_mem_hodgeFil r, ?_⟩
            rw [rankOneDcrisGen_frob, smul_smul]
            have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
            rw [inv_mul_cancel₀ (pow_ne_zero r hp0), one_smul]
          have hsm := Submodule.smul_mem _ c hmem_gen
          have hsm_eq : Dcris.coeffAction (p := p) (dualRep (cyclotomicRep (p := p) r)) c
              (rankOneDcrisGen (p := p) r) = c • rankOneDcrisGen (p := p) r :=
            Dcris.coeffAction_zp_eq_smul _ c _
          exact hsm_eq ▸ hsm }

/-- Nonzero example: `rankOneStronglyDivisibleSubmodule r` is nontrivial. -/
theorem rankOneStronglyDivisibleSubmodule_nontrivial (r : ℕ) :
    Nontrivial (rankOneStronglyDivisibleSubmodule (p := p) r) := by
  refine ⟨⟨⟨rankOneDcrisGen (p := p) r,
    (mem_rankOneStronglyDivisibleSubmodule_iff r _).mpr ⟨1, one_smul _ _⟩⟩, 0, fun h => ?_⟩⟩
  have h1 : (1 : ℤ_[p]) • rankOneDcrisGen (p := p) r = (0 : ℤ_[p]) • rankOneDcrisGen (p := p) r := by
    rw [one_smul, zero_smul]
    exact congrArg Subtype.val h
  exact one_ne_zero (rankOneDcrisGen_smul_inj r h1)

/-- Coordinate extractor for `M_r = ℤ_[p] • d_r`. -/
private def rankOneCoord (r : ℕ) (m : rankOneStronglyDivisibleSubmodule (p := p) r) : ℤ_[p] :=
  ((mem_rankOneStronglyDivisibleSubmodule_iff r m.1).mp m.2).choose

private lemma rankOneCoord_spec (r : ℕ) (m : rankOneStronglyDivisibleSubmodule (p := p) r) :
    rankOneCoord r m • rankOneDcrisGen (p := p) r = m.1 :=
  ((mem_rankOneStronglyDivisibleSubmodule_iff r m.1).mp m.2).choose_spec

private lemma rankOneCoord_eq (r : ℕ) (m : rankOneStronglyDivisibleSubmodule (p := p) r)
    (c : ℤ_[p]) (hc : c • rankOneDcrisGen (p := p) r = m.1) :
    rankOneCoord r m = c :=
  rankOneDcrisGen_smul_inj r ((rankOneCoord_spec r m).trans hc.symm)

set_option maxHeartbeats 400000 in
/-- Canonical `AcrisIntegralLift` for `M_r = ℤ_[p] • d_r ⊂ D_cris(ℤ_[p](r)^∨)`. -/
def rankOneAcrisIntegralLift (r : ℕ) (hr : r < p - 1) :
    AcrisIntegralLift (p := p) (cyclotomicRep (p := p) r)
      (rankOneStronglyDivisible (p := p) r hr) where
  toAcrisTensor :=
    { toFun := fun m =>
        (rankOneCoord r m • Acris.tFontaine (p := p) ^ r) ⊗ₜ[ℤ_[p]]
          (LinearMap.id : ℤ_[p] →ₗ[ℤ_[p]] ℤ_[p])
      map_add' := fun m₁ m₂ => by
        have hadd : rankOneCoord r (m₁ + m₂) = rankOneCoord r m₁ + rankOneCoord r m₂ :=
          rankOneCoord_eq r (m₁ + m₂) (rankOneCoord r m₁ + rankOneCoord r m₂)
            (by rw [add_smul, rankOneCoord_spec, rankOneCoord_spec]; rfl)
        rw [hadd, add_smul, add_tmul]
      map_smul' := fun c m => by
        have hsm : rankOneCoord r (c • m) = c * rankOneCoord r m := by
          apply rankOneCoord_eq
          change (c * rankOneCoord r m) • rankOneDcrisGen (p := p) r =
            Dcris.coeffAction (p := p) (dualRep (cyclotomicRep (p := p) r)) c m.1
          rw [Dcris.coeffAction_zp_eq_smul, mul_smul, rankOneCoord_spec]
        rw [hsm, mul_smul, TensorProduct.smul_tmul']
        rfl }
  toBmax_eq := fun m => by
    change Acris.toBmax (p := p) (rankOneCoord r m • Acris.tFontaine (p := p) ^ r) ⊗ₜ[ℤ_[p]]
        (LinearMap.id : ℤ_[p] →ₗ[ℤ_[p]] ℤ_[p]) = m.1.1
    rw [map_smul, ← TensorProduct.smul_tmul']
    exact congrArg Subtype.val (rankOneCoord_spec r m)
  gal_inv := fun g m => by
    change Acris.galAct (p := p) g (rankOneCoord r m • Acris.tFontaine (p := p) ^ r) ⊗ₜ[ℤ_[p]]
        dualRep (cyclotomicRep (p := p) r) g (LinearMap.id : ℤ_[p] →ₗ[ℤ_[p]] ℤ_[p]) =
      (rankOneCoord r m • Acris.tFontaine (p := p) ^ r) ⊗ₜ[ℤ_[p]]
        (LinearMap.id : ℤ_[p] →ₗ[ℤ_[p]] ℤ_[p])
    have hgal : Acris.galAct (p := p) g (rankOneCoord r m • Acris.tFontaine (p := p) ^ r) =
        ((cyclotomicGp g : ℤ_[p]) ^ r) • (rankOneCoord r m • Acris.tFontaine (p := p) ^ r) := by
      rw [map_smul, Acris.galAct_tFontaine_pow, smul_comm]
    have hdual : dualRep (cyclotomicRep (p := p) r) g (LinearMap.id : ℤ_[p] →ₗ[ℤ_[p]] ℤ_[p]) =
        ((cyclotomicGp g⁻¹ : ℤ_[p]) ^ r) • (LinearMap.id : ℤ_[p] →ₗ[ℤ_[p]] ℤ_[p]) :=
      LinearMap.ext fun _ => rfl
    rw [hgal, hdual, TensorProduct.smul_tmul, smul_smul]
    have hcancel : (cyclotomicGp g : ℤ_[p]) ^ r * (cyclotomicGp g⁻¹ : ℤ_[p]) ^ r = 1 := by
      rw [← mul_pow, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one, one_pow]
    rw [hcancel, one_smul]
  frob_compat := fun i m => by
    change Acris.frob (p := p) (rankOneCoord r m.1 • Acris.tFontaine (p := p) ^ r) ⊗ₜ[ℤ_[p]]
        (LinearMap.id : ℤ_[p] →ₗ[ℤ_[p]] ℤ_[p]) =
      ((p : ℤ_[p]) ^ i) •
        ((rankOneCoord r ((rankOneStronglyDivisible (p := p) r hr).toFLModule.divFrob i m) •
          Acris.tFontaine (p := p) ^ r) ⊗ₜ[ℤ_[p]] (LinearMap.id : ℤ_[p] →ₗ[ℤ_[p]] ℤ_[p]))
    by_cases hir : i ≤ r
    · have hcoord_div :
          rankOneCoord r ((rankOneStronglyDivisible (p := p) r hr).toFLModule.divFrob i m) =
            (p : ℤ_[p]) ^ (r - i) * rankOneCoord r m.1 := by
        apply rankOneCoord_eq
        change ((p : ℤ_[p]) ^ (r - i) * rankOneCoord r m.1) • rankOneDcrisGen (p := p) r =
          ((p : ℚ_[p]) ^ i)⁻¹ •
            Dcris.frobQp (p := p) (dualRep (cyclotomicRep (p := p) r)) m.1.1
        rw [← rankOneCoord_spec r m.1]
        exact (rankOneDcrisGen_divFrob_eq r i hir (rankOneCoord r m.1)).symm
      rw [hcoord_div, map_smul, map_pow, Acris.frob_tFontaine, mul_pow]
      have hsm : ((p : ℤ_[p]) ^ i) •
          ((((p : ℤ_[p]) ^ (r - i) * rankOneCoord r m.1) • Acris.tFontaine (p := p) ^ r) ⊗ₜ[ℤ_[p]]
            (LinearMap.id : ℤ_[p] →ₗ[ℤ_[p]] ℤ_[p])) =
          (((p : ℤ_[p]) ^ i) •
            (((p : ℤ_[p]) ^ (r - i) * rankOneCoord r m.1) • Acris.tFontaine (p := p) ^ r)) ⊗ₜ[ℤ_[p]]
            (LinearMap.id : ℤ_[p] →ₗ[ℤ_[p]] ℤ_[p]) :=
        TensorProduct.smul_tmul' ((p : ℤ_[p]) ^ i)
          (((p : ℤ_[p]) ^ (r - i) * rankOneCoord r m.1) • Acris.tFontaine (p := p) ^ r)
          (LinearMap.id : ℤ_[p] →ₗ[ℤ_[p]] ℤ_[p])
      rw [hsm, smul_smul, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hir]
      congr 1
      rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_pow, map_natCast]
      ring
    · have hc0 : rankOneCoord r m.1 = 0 := by
        by_contra hc
        have hfil : rankOneCoord r m.1 • rankOneDcrisGen (p := p) r ∈
            Dcris.hodgeFil _ ((r + 1 : ℕ) : ℤ) := by
          rw [rankOneCoord_spec r m.1]
          exact Dcris.hodgeFil_antitone _ (Int.ofNat_le.mpr (by omega)) m.2
        exact rankOneDcrisGen_not_mem_hodgeFil_succ r hc hfil
      have hm0 : m.1 = 0 := Subtype.ext (by
        change m.1.1 = 0
        rw [← rankOneCoord_spec r m.1, hc0, zero_smul])
      have hdiv0 : (rankOneStronglyDivisible (p := p) r hr).toFLModule.divFrob i m = 0 := by
        have hm' : m = 0 := Subtype.ext hm0
        rw [hm', map_zero]
      have hcoord0 : rankOneCoord r 0 = 0 := rankOneCoord_eq r 0 0 (zero_smul _ _)
      rw [hc0, hdiv0, hcoord0, zero_smul, map_zero, zero_tmul, smul_zero]

/-- Explicit `FLModule` isomorphism `FLModule.rankOne ℤ_[p] id p r hr → M_r`. -/
def rankOneStronglyDivisibleIso (r : ℕ) (hr : r < p - 1) :
    FLModule.Hom (FLModule.rankOne ℤ_[p] (RingHom.id ℤ_[p]) p r hr)
      (rankOneStronglyDivisible (p := p) r hr).toFLModule where
  toLinearMap :=
    { toFun := fun c =>
        ⟨c • rankOneDcrisGen (p := p) r,
          (mem_rankOneStronglyDivisibleSubmodule_iff r _).mpr ⟨c, rfl⟩⟩
      map_add' := fun c₁ c₂ => Subtype.ext (add_smul c₁ c₂ _)
      map_smul' := fun a c => Subtype.ext (by
        change (a * c) • rankOneDcrisGen (p := p) r =
          Dcris.coeffAction (p := p) (dualRep (cyclotomicRep (p := p) r)) a
            (c • rankOneDcrisGen (p := p) r)
        rw [Dcris.coeffAction_zp_eq_smul, mul_smul]) }
  map_fil := fun j => by
    rintro _ ⟨c, hc, rfl⟩
    change c • rankOneDcrisGen (p := p) r ∈ Dcris.hodgeFil _ (j : ℤ)
    by_cases hjr : j ≤ r
    · rw [← Dcris.coeffAction_zp_eq_smul]
      exact Dcris.coeffAction_mem_hodgeFil _ c (j : ℤ)
        (Dcris.hodgeFil_antitone _ (Int.ofNat_le.mpr hjr) (rankOneDcrisGen_mem_hodgeFil r))
    · have hc0 : c = 0 := by
        simp only [FLModule.rankOne, hjr, ↓reduceIte] at hc
        exact hc
      rw [hc0, zero_smul]
      exact Submodule.zero_mem _
  comm_divFrob := fun j c => Subtype.ext (by
    change ((FLModule.rankOne ℤ_[p] (RingHom.id ℤ_[p]) p r hr).divFrob j c) •
        rankOneDcrisGen (p := p) r =
      ((p : ℚ_[p]) ^ j)⁻¹ •
        Dcris.frobQp (p := p) (dualRep (cyclotomicRep (p := p) r))
          (c.1 • rankOneDcrisGen (p := p) r)
    by_cases hjr : j ≤ r
    · simp only [FLModule.rankOne, hjr, dite_true, LinearMap.coe_mk, AddHom.coe_mk,
        RingHom.id_apply]
      rw [rankOneDcrisGen_divFrob_eq r j hjr c.1, nsmul_eq_mul, Nat.cast_pow]
    · have hc0 : c.1 = 0 := by
        have hc := c.2
        simp only [FLModule.rankOne, hjr, ↓reduceIte, Submodule.mem_bot] at hc
        exact hc
      simp only [FLModule.rankOne, hjr, dite_false, LinearMap.zero_apply, hc0, zero_smul,
        map_zero, smul_zero])

/-- Inverse `FLModule` isomorphism `M_r → FLModule.rankOne ℤ_[p] id p r hr`. -/
def rankOneStronglyDivisibleIsoSymm (r : ℕ) (hr : r < p - 1) :
    FLModule.Hom (rankOneStronglyDivisible (p := p) r hr).toFLModule
      (FLModule.rankOne ℤ_[p] (RingHom.id ℤ_[p]) p r hr) where
  toLinearMap :=
    { toFun := rankOneCoord r
      map_add' := fun m₁ m₂ =>
        rankOneCoord_eq r (m₁ + m₂) (rankOneCoord r m₁ + rankOneCoord r m₂)
          (by rw [add_smul, rankOneCoord_spec, rankOneCoord_spec]; rfl)
      map_smul' := fun a m => by
        apply rankOneCoord_eq
        change (a * rankOneCoord r m) • rankOneDcrisGen (p := p) r =
          Dcris.coeffAction (p := p) (dualRep (cyclotomicRep (p := p) r)) a m.1
        rw [Dcris.coeffAction_zp_eq_smul, mul_smul, rankOneCoord_spec] }
  map_fil := fun j => by
    rintro _ ⟨m, hm, rfl⟩
    by_cases hjr : j ≤ r
    · simp [FLModule.rankOne, hjr]
    · have hc0 : rankOneCoord r m = 0 := by
        by_contra hc
        have hfil : rankOneCoord r m • rankOneDcrisGen (p := p) r ∈
            Dcris.hodgeFil _ ((r + 1 : ℕ) : ℤ) := by
          rw [rankOneCoord_spec r m]
          exact Dcris.hodgeFil_antitone _ (Int.ofNat_le.mpr (by omega)) hm
        exact rankOneDcrisGen_not_mem_hodgeFil_succ r hc hfil
      simp [FLModule.rankOne, hjr, hc0]
  comm_divFrob := fun j m => by
    by_cases hjr : j ≤ r
    · simp only [FLModule.rankOne, hjr, dite_true, LinearMap.coe_mk, AddHom.coe_mk,
        RingHom.id_apply]
      apply rankOneCoord_eq
      change (p ^ (r - j) • rankOneCoord r m.1) • rankOneDcrisGen (p := p) r =
        ((p : ℚ_[p]) ^ j)⁻¹ •
          Dcris.frobQp (p := p) (dualRep (cyclotomicRep (p := p) r)) m.1.1
      rw [← rankOneCoord_spec r m.1, rankOneDcrisGen_divFrob_eq r j hjr (rankOneCoord r m.1),
        nsmul_eq_mul, Nat.cast_pow]
    · simp only [FLModule.rankOne, hjr, dite_false, LinearMap.zero_apply]
      have hc0 : rankOneCoord r m.1 = 0 := by
        by_contra hc
        have hfil : rankOneCoord r m.1 • rankOneDcrisGen (p := p) r ∈
            Dcris.hodgeFil _ ((r + 1 : ℕ) : ℤ) := by
          rw [rankOneCoord_spec r m.1]
          exact Dcris.hodgeFil_antitone _ (Int.ofNat_le.mpr (by omega)) m.2
        exact rankOneDcrisGen_not_mem_hodgeFil_succ r hc hfil
      have hm0 : m = 0 := Subtype.ext (Subtype.ext (by
        change m.1.1 = 0
        rw [← rankOneCoord_spec r m.1, hc0, zero_smul]))
      rw [hm0, map_zero]
      exact rankOneCoord_eq r 0 0 (zero_smul _ _)

/-- `M_r` admits a rank-1 dévissage (`FLModule.HasRankOneDevissage`). -/
lemma rankOneStronglyDivisible_hasRankOneDevissage (r : ℕ) (hr : r < p - 1) :
    FLModule.HasRankOneDevissage (rankOneStronglyDivisible (p := p) r hr).toFLModule := by
  refine FLModule.HasRankOneDevissage.rankOne r hr
    (rankOneStronglyDivisible (p := p) r hr).toFLModule
    (rankOneStronglyDivisibleIsoSymm r hr)
    (rankOneStronglyDivisibleIso r hr) ?_ ?_
  · intro c
    exact rankOneCoord_eq r ((rankOneStronglyDivisibleIso (p := p) r hr).toLinearMap c) c rfl
  · intro m
    exact Subtype.ext (rankOneCoord_spec r m)

/-- **Rank-1 Integral Realization Isomorphism (Fontaine–Laffaille Theorem 8.4, Part 3(a))**:
for every `0 ≤ r < p - 1`, `eval_L : ℤ_[p](r) → T_cris^*(M_r, A_cris)` is a `Gp p`-equivariant
bijection. -/
theorem rankOneAcrisIntegralLift_evalL_bijective (r : ℕ) (hr : r < p - 1) :
    Function.Bijective (rankOneAcrisIntegralLift (p := p) r hr).evalL := by
  let iso := rankOneStronglyDivisibleIso (p := p) r hr
  let isoSymm := rankOneStronglyDivisibleIsoSymm (p := p) r hr
  let mapIso : TcrisHom (rankOneStronglyDivisible (p := p) r hr).toFLModule
        ((AcrisPeriodTarget (p := p)).compGroupHom (toGp (Γ := Gp p))) ≃ₗ[ℤ_[p]]
      TcrisHom (FLModule.rankOne ℤ_[p] (RingHom.id ℤ_[p]) p r hr) (AcrisPeriodTarget (p := p)) :=
    { toFun := fun f =>
        let g := TcrisHom.map ((AcrisPeriodTarget (p := p)).compGroupHom (toGp (Γ := Gp p))) iso f
        ⟨g.toLinearMap, g.map_fil, g.comm_divFrob⟩
      invFun := fun f =>
        TcrisHom.map ((AcrisPeriodTarget (p := p)).compGroupHom (toGp (Γ := Gp p))) isoSymm
          ⟨f.toLinearMap, f.map_fil, f.comm_divFrob⟩
      map_add' := fun _ _ => TcrisHom.ext fun _ => rfl
      map_smul' := fun _ _ => TcrisHom.ext fun _ => rfl
      left_inv := fun f => TcrisHom.ext fun m =>
        congrArg f.toLinearMap (Subtype.ext (rankOneCoord_spec r m))
      right_inv := fun f => TcrisHom.ext fun c =>
        congrArg f.toLinearMap (rankOneCoord_eq r _ c rfl) }
  have hcomp : mapIso ∘ (rankOneAcrisIntegralLift (p := p) r hr).evalL =
      (TcrisHom.equivCyclotomicAcris (p := p) r hr).symm := by
    funext ℓ
    ext a
    change evalAt (p := p) (Acris (p := p)) ℓ
        ((rankOneAcrisIntegralLift (p := p) r hr).toAcrisTensor (iso.toLinearMap a)) =
      ((TcrisHom.equivCyclotomicAcris (p := p) r hr).symm ℓ).toLinearMap a
    rw [TcrisHom.equivCyclotomicAcris_symm_apply]
    have hcoord : rankOneCoord r (iso.toLinearMap a) = a := rankOneCoord_eq r _ a rfl
    change ℓ • (rankOneCoord r (iso.toLinearMap a) • Acris.tFontaine (p := p) ^ r) =
      a • (ℓ • Acris.tFontaine (p := p) ^ r)
    rw [hcoord, smul_comm]
  have hcomp_bij : Function.Bijective (mapIso ∘ (rankOneAcrisIntegralLift (p := p) r hr).evalL) := by
    rw [hcomp]
    exact (TcrisHom.equivCyclotomicAcris (p := p) r hr).symm.bijective
  exact (Function.Bijective.of_comp_iff' mapIso.bijective _).mp hcomp_bij

/-- **Rank-1 Mod-`p^n` Realization Isomorphism (Fontaine–Laffaille Theorem 8.4, Part 3(a))**:
for every `0 ≤ r < p - 1` and every `n : ℕ`,
`eval_{L, n} : ℤ_[p]/p^n(r) → T_cris^*(M_r / p^n M_r, A_cris / p^n)` is a `Gp p`-equivariant
bijection. -/
theorem rankOneAcrisIntegralLift_evalLMod_bijective (r : ℕ) (hr : r < p - 1) (n : ℕ) :
    Function.Bijective ((rankOneAcrisIntegralLift (p := p) r hr).evalLMod n) :=
  AcrisIntegralLift.evalLMod_bijective_of_evalL_bijective
    (rankOneAcrisIntegralLift (p := p) r hr)
    (rankOneStronglyDivisible_hasRankOneDevissage (p := p) r hr)
    (rankOneAcrisIntegralLift_evalL_bijective (p := p) r hr) n

/-- **Concrete Nonzero Example (Rank-1 Mod-`p^n`)**:
for `0 ≤ r < p - 1` and `1 ≤ n`, `eval_{L, n} (1 mod p^n) ≠ 0`. -/
theorem rankOneAcrisIntegralLift_evalLMod_one_ne_zero (r : ℕ) (hr : r < p - 1)
    {n : ℕ} (hn : 1 ≤ n) :
    (rankOneAcrisIntegralLift (p := p) r hr).evalLMod n
      (Submodule.Quotient.mk (1 : ℤ_[p])) ≠ 0 := by
  intro h0
  have h1 : (Submodule.Quotient.mk (1 : ℤ_[p]) :
      ℤ_[p] ⧸ (Ideal.span {(p : ℤ_[p]) ^ n} • (⊤ : Submodule ℤ_[p] ℤ_[p]))) = 0 :=
    (rankOneAcrisIntegralLift_evalLMod_bijective (p := p) r hr n).1
      (h0.trans (map_zero _).symm)
  have hmem : (1 : ℤ_[p]) ∈ Ideal.span {(p : ℤ_[p]) ^ n} • (⊤ : Submodule ℤ_[p] ℤ_[p]) :=
    (Submodule.Quotient.mk_eq_zero _).mp h1
  rw [smul_eq_mul, Ideal.mul_top, Ideal.mem_span_singleton] at hmem
  have hp_dvd : (p : ℤ_[p]) ∣ 1 := (dvd_pow_self _ (by omega)).trans hmem
  have : Fact p.Prime := ⟨hp.out⟩
  have hnorm := PadicInt.isUnit_iff.mp (isUnit_of_dvd_one hp_dvd)
  have hnp : ‖(p : ℤ_[p])‖ = (p : ℝ)⁻¹ := by
    change ‖((p : ℤ_[p]) : ℚ_[p])‖ = (p : ℝ)⁻¹
    simp [Padic.norm_p]
  rw [hnp] at hnorm
  have hlt : ((p : ℝ)⁻¹) < 1 := inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.mpr hp.out.one_lt)
  linarith

set_option maxHeartbeats 400000 in
/-- **Concrete `B_cris`-Comparison Isomorphism for Rank-1 Lattice `M_r`**:
constructs `eComp : B_cris ⊗ M_r ≃ B_cris ⊗ ℤ_[p]^∨` compatible with `rankOneAcrisIntegralLift`,
showing that the hypotheses of `compToBcrisLattice_evalL` and `evalL_injective` can be met. -/
def rankOneBcrisCompEquiv (r : ℕ) (hr : r < p - 1) :
    (Bcris (p := p) ⊗[ℤ_[p]] (rankOneStronglyDivisible (p := p) r hr).toFLModule.Carrier) ≃ₗ[Bcris (p := p)]
      (Bcris (p := p) ⊗[ℤ_[p]] Module.Dual ℤ_[p] ℤ_[p]) := by
  have ht_unit : IsUnit (algebraMap (Acris (p := p)) (Bcris (p := p)) (Acris.tFontaine (p := p) ^ r)) := by
    have ht1 : IsUnit (algebraMap (Acris (p := p)) (Bcris (p := p)) (Acris.tFontaine (p := p))) := by
      have htP : IsUnit (algebraMap (Acris (p := p)) (Bcris (p := p)) (Acris.tPeriod (p := p))) :=
        IsLocalization.Away.algebraMap_isUnit (Acris.tPeriod (p := p))
      rw [← Acris.p_mul_tFontaine, map_mul] at htP
      exact isUnit_of_mul_isUnit_right htP
    rw [map_pow]
    exact ht1.pow r
  let bM : Module.Basis Unit ℤ_[p] (rankOneStronglyDivisible (p := p) r hr).toFLModule.Carrier :=
    (Module.Basis.singleton Unit ℤ_[p]).map
      { toFun := (rankOneStronglyDivisibleIso (p := p) r hr).toLinearMap
        invFun := (rankOneStronglyDivisibleIsoSymm (p := p) r hr).toLinearMap
        map_add' := map_add _
        map_smul' := map_smul _
        left_inv := fun c => rankOneCoord_eq r _ c rfl
        right_inv := fun m => Subtype.ext (rankOneCoord_spec r m) }
  let bD : Module.Basis Unit ℤ_[p] (Module.Dual ℤ_[p] ℤ_[p]) :=
    (Module.Basis.singleton Unit ℤ_[p]).dualBasis
  let eRaw := (bM.baseChange (Bcris (p := p))).equiv (bD.baseChange (Bcris (p := p))) (Equiv.refl Unit)
  exact eRaw.trans (LinearEquiv.smulOfUnit (ht_unit.unit : (Bcris (p := p))ˣ))

set_option maxHeartbeats 400000 in
/-- Concrete example: `compToBcrisLattice (eval_L 1) = 1 ⊗ₜ 1` on `M_r`. -/
theorem rankOne_compToBcrisLattice_evalL_one (r : ℕ) (hr : r < p - 1) :
    (rankOneStronglyDivisible (p := p) r hr).compToBcrisLattice
        (Module.Basis.singleton Unit ℤ_[p]) (rankOneBcrisCompEquiv (p := p) r hr)
        ((rankOneAcrisIntegralLift (p := p) r hr).evalL (1 : ℤ_[p])) =
      (1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] (1 : ℤ_[p]) := by
  apply (rankOneAcrisIntegralLift (p := p) r hr).compToBcrisLattice_evalL
  intro m
  set c : ℤ_[p] := rankOneCoord r m
  have hm : m = c • (rankOneStronglyDivisibleIso (p := p) r hr).toLinearMap (1 : ℤ_[p]) := by
    apply Subtype.ext
    change m.1 = Dcris.coeffAction (p := p) (dualRep (cyclotomicRep (p := p) r)) c
      ((1 : ℤ_[p]) • rankOneDcrisGen (p := p) r)
    rw [Dcris.coeffAction_zp_eq_smul, one_smul]
    exact (rankOneCoord_spec r m).symm
  rw [hm, TensorProduct.tmul_smul, ← algebraMap_smul (Bcris (p := p)) c, map_smul]
  have hgen : rankOneBcrisCompEquiv (p := p) r hr
      ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]]
        (rankOneStronglyDivisibleIso (p := p) r hr).toLinearMap (1 : ℤ_[p])) =
      algebraMap (Acris (p := p)) (Bcris (p := p)) (Acris.tFontaine (p := p) ^ r) •
        ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] (Module.Basis.singleton Unit ℤ_[p]).dualBasis ()) := by
    let bM : Module.Basis Unit ℤ_[p] (rankOneStronglyDivisible (p := p) r hr).toFLModule.Carrier :=
      (Module.Basis.singleton Unit ℤ_[p]).map
        { toFun := (rankOneStronglyDivisibleIso (p := p) r hr).toLinearMap
          invFun := (rankOneStronglyDivisibleIsoSymm (p := p) r hr).toLinearMap
          map_add' := map_add _
          map_smul' := map_smul _
          left_inv := fun c => rankOneCoord_eq r _ c rfl
          right_inv := fun m => Subtype.ext (rankOneCoord_spec r m) }
    have hbM : (1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]]
        (rankOneStronglyDivisibleIso (p := p) r hr).toLinearMap (1 : ℤ_[p]) =
        (bM.baseChange (Bcris (p := p))) () := by
      simp [bM, Module.Basis.baseChange_apply]
      rfl
    change algebraMap (Acris (p := p)) (Bcris (p := p)) (Acris.tFontaine (p := p) ^ r) •
        (((bM.baseChange (Bcris (p := p))).equiv
          (((Module.Basis.singleton Unit ℤ_[p]).dualBasis).baseChange (Bcris (p := p)))
          (Equiv.refl Unit))
          ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]]
            (rankOneStronglyDivisibleIso (p := p) r hr).toLinearMap (1 : ℤ_[p]))) = _
    rw [hbM, Module.Basis.equiv_apply]
    simp [Module.Basis.baseChange_apply]
  rw [hgen]
  have hdual1 : (Module.Basis.singleton Unit ℤ_[p]).dualBasis () =
      (LinearMap.id : ℤ_[p] →ₗ[ℤ_[p]] ℤ_[p]) :=
    LinearMap.ext fun x => by simp
  have hch : rankOneCoord r
      (c • (rankOneStronglyDivisibleIso (p := p) r hr).toLinearMap (1 : ℤ_[p])) = c := by
    apply rankOneCoord_eq
    change c • rankOneDcrisGen (p := p) r =
      Dcris.coeffAction (p := p) (dualRep (cyclotomicRep (p := p) r)) c
        ((1 : ℤ_[p]) • rankOneDcrisGen (p := p) r)
    rw [Dcris.coeffAction_zp_eq_smul, one_smul]
  change algebraMap ℤ_[p] (Bcris (p := p)) c •
      (algebraMap (Acris (p := p)) (Bcris (p := p)) (Acris.tFontaine (p := p) ^ r) •
        ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] (Module.Basis.singleton Unit ℤ_[p]).dualBasis ())) =
    algebraMap (Acris (p := p)) (Bcris (p := p))
      (rankOneCoord r (c • (rankOneStronglyDivisibleIso (p := p) r hr).toLinearMap (1 : ℤ_[p])) •
        Acris.tFontaine (p := p) ^ r) ⊗ₜ[ℤ_[p]] (LinearMap.id : ℤ_[p] →ₗ[ℤ_[p]] ℤ_[p])
  rw [hdual1, hch, smul_tmul', smul_tmul', smul_eq_mul, smul_eq_mul, mul_one, Algebra.smul_def,
    map_mul, ← IsScalarTower.algebraMap_apply ℤ_[p] (Acris (p := p)) (Bcris (p := p))]

end RankOneRealization

end New.Congruences.FontaineLaffaille
