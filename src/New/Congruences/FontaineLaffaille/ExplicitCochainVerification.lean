/-
Copyright (c) 2026 Park Junhu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Park Junhu
-/
import New.Congruences.FontaineLaffaille.YonedaVanishing

/-!
# Explicit Cochain Verification for 3-Step Galois Extensions

Provides a self-contained cochain-level treatment of the Yoneda-to-cup-product
bridge in `New.Congruences.FontaineLaffaille`:

1. **Explicit Upper-Triangular 3-Step Galois Representation & Multiplication Law**
   (`UpperTriangular3StepRep`):
   Given `R`-linear `Γ`-representations `ρA`, `ρC`, `ρE` and an upper-triangular `Γ`-representation
   `ρW` on `A × C × E` with raw off-diagonal blocks `α, β, ω` and normalized blocks
   `a g = α g ∘ₗ ρC g⁻¹`, `b g = β g ∘ₗ ρE g⁻¹`, `w g = ω g ∘ₗ ρE g⁻¹`, derives directly from
   `ρW (g * h) = ρW g * ρW h` the exact cocycle and multiplication identities:
   - `a (g * h) = a g + (ρC.linHom ρA) g (a h)`
   - `b (g * h) = b g + (ρE.linHom ρC) g (b h)`
   - `w (g * h) = w g + (ρE.linHom ρA) g (w h) + a g ∘ₗ (ρE.linHom ρC) g (b h)`
   - `cochainDiff (ρE.linHom ρA) w g h = - cupComp ρE ρC a b g h` (i.e. `δ w = - a ⌣ b`).
   Also establishes the converse constructor `UpperTriangular3StepRep.ofNormalizedBlocks` and the
   canonical embedding `ThreeStepGalExtension.toUpperTriangular3StepRep`.

2. **Explicit Coboundary-Correction Stability** (`ThreeStepGalExtension.of_coboundary_equiv` and
   `isCupCoboundary_iff_of_coboundary_equiv`):
   If `y' g = y g + (Y.ρ g v₀ - v₀)` and `x' g = x g + (L.ρ g l₀ - l₀)` differ from `y, x` by
   explicit 1-coboundaries, constructs the explicitly corrected `ThreeStepGalExtension P y' x'`
   (adjusting `sB`, `w₀`, and `c` by explicit continuous cochains) and proves
   `P.IsCupCoboundary y x ↔ P.IsCupCoboundary y' x'`.

3. **Naturality Through Equivariant Coefficient Maps** (`cochainDiff_comp_equivariant`,
   `UpperTriangular3StepRep.cochainDiff_map_wBlock`,
   `UpperTriangular3StepRep.cochainDiff_map_wBlock_cyclotomic`,
   `UpperTriangular3StepRep.cupComp_mem_B2_of_equivariant`, and
   `UpperTriangular3StepRep.isCupCoboundary_of_equivariant_factoring`):
   For any `Γ`-equivariant map `μ : (E →ₗ[ℤ_[p]] A) →ₗ[ℤ_[p]] QuotSpan (p ^ m)`, applying `μ`
   to the explicit cochain `w` yields `δ (μ ∘ w) = - μ (a ⌣ b)` directly by naturality of the
   group-cohomology differential, and yields `P.IsCupCoboundary y x` whenever `μ` factors `P`.
-/

noncomputable section

namespace New.Congruences.FontaineLaffaille

open New New.Period New.Lift

/-! ============================================================================================
## Section 1: Inhomogeneous Group-Cochain Differential & Composition Cup Product
============================================================================================ -/

section CochainDifferential

variable {R : Type*} [CommRing R] {Γ : Type*} [Group Γ]

/-- Inhomogeneous degree-1 group-cohomology coboundary operator
`(δ f)(g, h) = ρ g (f h) - f (g * h) + f g`, matching `New.B2`. -/
def cochainDiff {M : Type*} [AddCommGroup M] [Module R M]
    (ρ : Representation R Γ M) (f : Γ → M) (g h : Γ) : M :=
  ρ g (f h) - f (g * h) + f g

/-- Composition cup product `(a ⌣ b)(g, h) = a g ∘ₗ (g • b h)` for 1-cochains
`a : Γ → (C →ₗ[R] A)` and `b : Γ → (E →ₗ[R] C)`, where `Γ` acts on `E →ₗ[R] C` by
`ρE.linHom ρC`. -/
def cupComp {A C E : Type*}
    [AddCommGroup A] [Module R A]
    [AddCommGroup C] [Module R C]
    [AddCommGroup E] [Module R E]
    (ρE : Representation R Γ E) (ρC : Representation R Γ C)
    (a : Γ → (C →ₗ[R] A)) (b : Γ → (E →ₗ[R] C)) (g h : Γ) : E →ₗ[R] A :=
  a g ∘ₗ (ρE.linHom ρC) g (b h)

lemma cochainDiff_add {M : Type*} [AddCommGroup M] [Module R M]
    (ρ : Representation R Γ M) (f₁ f₂ : Γ → M) (g h : Γ) :
    cochainDiff ρ (fun x => f₁ x + f₂ x) g h =
      cochainDiff ρ f₁ g h + cochainDiff ρ f₂ g h := by
  simp only [cochainDiff, map_add]
  abel

lemma cochainDiff_sub {M : Type*} [AddCommGroup M] [Module R M]
    (ρ : Representation R Γ M) (f₁ f₂ : Γ → M) (g h : Γ) :
    cochainDiff ρ (fun x => f₁ x - f₂ x) g h =
      cochainDiff ρ f₁ g h - cochainDiff ρ f₂ g h := by
  simp only [cochainDiff, map_sub]
  abel

lemma cochainDiff_neg {M : Type*} [AddCommGroup M] [Module R M]
    (ρ : Representation R Γ M) (f : Γ → M) (g h : Γ) :
    cochainDiff ρ (fun x => - f x) g h = - cochainDiff ρ f g h := by
  simp only [cochainDiff, map_neg]
  abel

lemma cochainDiff_smul {M : Type*} [AddCommGroup M] [Module R M]
    (ρ : Representation R Γ M) (r : R) (f : Γ → M) (g h : Γ) :
    cochainDiff ρ (fun x => r • f x) g h = r • cochainDiff ρ f g h := by
  simp only [cochainDiff, map_smul, smul_add, smul_sub]

/-- **Naturality of the inhomogeneous group-cohomology differential** along any `Γ`-equivariant
`R`-linear map `μ : M →ₗ[R] N`. -/
theorem cochainDiff_comp_equivariant {M N : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {ρM : Representation R Γ M} {ρN : Representation R Γ N}
    (μ : M →ₗ[R] N) (hμ : ∀ (g : Γ) (m : M), μ (ρM g m) = ρN g (μ m))
    (f : Γ → M) (g h : Γ) :
    cochainDiff ρN (fun x => μ (f x)) g h = μ (cochainDiff ρM f g h) := by
  simp only [cochainDiff, map_add, map_sub, hμ]

/-- Every continuous 1-cochain `c : Γ → M` has coboundary `(g, h) ↦ cochainDiff ρ c g h`
lying in `New.B2 ρ`. -/
theorem cochainDiff_mem_B2 {M : Type*} [AddCommGroup M] [Module R M]
    [TopologicalSpace Γ] [TopologicalSpace M] [DiscreteTopology M]
    (ρ : Representation R Γ M) {c : Γ → M} (hc : Continuous c) :
    (fun q : Γ × Γ => cochainDiff ρ c q.1 q.2) ∈ New.B2 ρ :=
  ⟨c, hc, fun _ _ => rfl⟩

end CochainDifferential

/-! ============================================================================================
## Section 2: Explicit Upper-Triangular 3-Step Galois Representation & Multiplication Law
============================================================================================ -/

section UpperTriangular3Step

variable {R : Type*} [CommRing R] {Γ : Type*} [Group Γ]
variable {A C E : Type*}
  [AddCommGroup A] [Module R A]
  [AddCommGroup C] [Module R C]
  [AddCommGroup E] [Module R E]

/-- An explicit upper-triangular 3-step `R`-linear `Γ`-representation on `A × C × E` with
diagonal blocks `ρA, ρC, ρE` and raw off-diagonal blocks `α : Γ → (C →ₗ[R] A)`,
`β : Γ → (E →ₗ[R] C)`, `ω : Γ → (E →ₗ[R] A)`. -/
structure UpperTriangular3StepRep
    (ρA : Representation R Γ A)
    (ρC : Representation R Γ C)
    (ρE : Representation R Γ E) where
  ρW : Representation R Γ (A × C × E)
  α : Γ → (C →ₗ[R] A)
  β : Γ → (E →ₗ[R] C)
  ω : Γ → (E →ₗ[R] A)
  ρW_apply : ∀ (g : Γ) (u : A) (v : C) (e : E),
    ρW g (u, v, e) = (ρA g u + α g v + ω g e, ρC g v + β g e, ρE g e)

namespace UpperTriangular3StepRep

variable {ρA : Representation R Γ A} {ρC : Representation R Γ C} {ρE : Representation R Γ E}

/-- Raw `(A, C)`-block multiplication law derived directly from `ρW (g * h) = ρW g * ρW h`. -/
theorem α_mul (rep : UpperTriangular3StepRep ρA ρC ρE) (g h : Γ) :
    rep.α (g * h) = ρA g ∘ₗ rep.α h + rep.α g ∘ₗ ρC h := by
  ext v
  have hmul := congrArg (fun f : (A × C × E) →ₗ[R] (A × C × E) => (f (0, v, 0)).1)
    (rep.ρW.map_mul g h)
  change (rep.ρW (g * h) (0, v, 0)).1 = (rep.ρW g (rep.ρW h (0, v, 0))).1 at hmul
  simp only [rep.ρW_apply, map_zero, zero_add, add_zero] at hmul
  simpa [LinearMap.add_apply, LinearMap.comp_apply] using hmul

/-- Raw `(C, E)`-block multiplication law derived directly from `ρW (g * h) = ρW g * ρW h`. -/
theorem β_mul (rep : UpperTriangular3StepRep ρA ρC ρE) (g h : Γ) :
    rep.β (g * h) = ρC g ∘ₗ rep.β h + rep.β g ∘ₗ ρE h := by
  ext e
  have hmul := congrArg (fun f : (A × C × E) →ₗ[R] (A × C × E) => (f (0, 0, e)).2.1)
    (rep.ρW.map_mul g h)
  change (rep.ρW (g * h) (0, 0, e)).2.1 = (rep.ρW g (rep.ρW h (0, 0, e))).2.1 at hmul
  simp only [rep.ρW_apply, map_zero, zero_add] at hmul
  simpa [LinearMap.add_apply, LinearMap.comp_apply] using hmul

/-- Raw `(A, E)`-block multiplication law derived directly from `ρW (g * h) = ρW g * ρW h`. -/
theorem ω_mul (rep : UpperTriangular3StepRep ρA ρC ρE) (g h : Γ) :
    rep.ω (g * h) = ρA g ∘ₗ rep.ω h + rep.α g ∘ₗ rep.β h + rep.ω g ∘ₗ ρE h := by
  ext e
  have hmul := congrArg (fun f : (A × C × E) →ₗ[R] (A × C × E) => (f (0, 0, e)).1)
    (rep.ρW.map_mul g h)
  change (rep.ρW (g * h) (0, 0, e)).1 = (rep.ρW g (rep.ρW h (0, 0, e))).1 at hmul
  simp only [rep.ρW_apply, map_zero, zero_add] at hmul
  simpa [LinearMap.add_apply, LinearMap.comp_apply] using hmul

/-- Normalized `(A, C)` 1-cocycle block `a g := α g ∘ₗ ρC g⁻¹`. -/
def aBlock (rep : UpperTriangular3StepRep ρA ρC ρE) (g : Γ) : C →ₗ[R] A :=
  rep.α g ∘ₗ ρC g⁻¹

/-- Normalized `(C, E)` 1-cocycle block `b g := β g ∘ₗ ρE g⁻¹`. -/
def bBlock (rep : UpperTriangular3StepRep ρA ρC ρE) (g : Γ) : E →ₗ[R] C :=
  rep.β g ∘ₗ ρE g⁻¹

/-- Normalized `(A, E)` 1-cochain block `w g := ω g ∘ₗ ρE g⁻¹`. -/
def wBlock (rep : UpperTriangular3StepRep ρA ρC ρE) (g : Γ) : E →ₗ[R] A :=
  rep.ω g ∘ₗ ρE g⁻¹

lemma aBlock_comp_ρC (rep : UpperTriangular3StepRep ρA ρC ρE) (g : Γ) :
    rep.aBlock g ∘ₗ ρC g = rep.α g := by
  ext v
  simp only [aBlock, LinearMap.comp_apply]
  have hinv : ρC g⁻¹ (ρC g v) = v := by
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
  rw [hinv]

lemma bBlock_comp_ρE (rep : UpperTriangular3StepRep ρA ρC ρE) (g : Γ) :
    rep.bBlock g ∘ₗ ρE g = rep.β g := by
  ext e
  simp only [bBlock, LinearMap.comp_apply]
  have hinv : ρE g⁻¹ (ρE g e) = e := by
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
  rw [hinv]

lemma wBlock_comp_ρE (rep : UpperTriangular3StepRep ρA ρC ρE) (g : Γ) :
    rep.wBlock g ∘ₗ ρE g = rep.ω g := by
  ext e
  simp only [wBlock, LinearMap.comp_apply]
  have hinv : ρE g⁻¹ (ρE g e) = e := by
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
  rw [hinv]

/-- **Normalized `(A, C)` 1-cocycle identity:**
`a (g * h) = a g + (ρC.linHom ρA) g (a h)`, i.e. `a (g * h) = a g + ρA g ∘ₗ a h ∘ₗ ρC g⁻¹`. -/
theorem aBlock_cocycle (rep : UpperTriangular3StepRep ρA ρC ρE) (g h : Γ) :
    rep.aBlock (g * h) = rep.aBlock g + (ρC.linHom ρA) g (rep.aBlock h) := by
  ext v
  simp only [aBlock, LinearMap.comp_apply, LinearMap.add_apply, Representation.linHom_apply]
  rw [mul_inv_rev, map_mul, Module.End.mul_apply, rep.α_mul g h]
  simp only [LinearMap.add_apply, LinearMap.comp_apply]
  have hinv : ρC h (ρC h⁻¹ (ρC g⁻¹ v)) = ρC g⁻¹ v := by
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
  rw [hinv, add_comm]

/-- **Normalized `(C, E)` 1-cocycle identity:**
`b (g * h) = b g + (ρE.linHom ρC) g (b h)`, i.e. `b (g * h) = b g + ρC g ∘ₗ b h ∘ₗ ρE g⁻¹`. -/
theorem bBlock_cocycle (rep : UpperTriangular3StepRep ρA ρC ρE) (g h : Γ) :
    rep.bBlock (g * h) = rep.bBlock g + (ρE.linHom ρC) g (rep.bBlock h) := by
  ext e
  simp only [bBlock, LinearMap.comp_apply, LinearMap.add_apply, Representation.linHom_apply]
  rw [mul_inv_rev, map_mul, Module.End.mul_apply, rep.β_mul g h]
  simp only [LinearMap.add_apply, LinearMap.comp_apply]
  have hinv : ρE h (ρE h⁻¹ (ρE g⁻¹ e)) = ρE g⁻¹ e := by
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
  rw [hinv, add_comm]

/-- **Normalized `(A, E)` corner multiplication law:**
`w (g * h) = w g + (ρE.linHom ρA) g (w h) + a g ∘ₗ (ρE.linHom ρC) g (b h)`. -/
theorem wBlock_mul_law (rep : UpperTriangular3StepRep ρA ρC ρE) (g h : Γ) :
    rep.wBlock (g * h) =
      rep.wBlock g + (ρE.linHom ρA) g (rep.wBlock h) +
        rep.aBlock g ∘ₗ (ρE.linHom ρC) g (rep.bBlock h) := by
  ext e
  simp only [wBlock, aBlock, bBlock, LinearMap.comp_apply, LinearMap.add_apply,
    Representation.linHom_apply]
  rw [mul_inv_rev, map_mul, Module.End.mul_apply, rep.ω_mul g h]
  simp only [LinearMap.add_apply, LinearMap.comp_apply]
  have hEinv : ρE h (ρE h⁻¹ (ρE g⁻¹ e)) = ρE g⁻¹ e := by
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
  have hCinv : ρC g⁻¹ (ρC g (rep.β h (ρE h⁻¹ (ρE g⁻¹ e)))) = rep.β h (ρE h⁻¹ (ρE g⁻¹ e)) := by
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
  rw [hEinv, hCinv]
  abel

/-- **Exact coboundary identity `δ w = - a ⌣ b`:**
derived directly from the corner multiplication law `wBlock_mul_law`. -/
theorem cochainDiff_wBlock_eq_neg_cup (rep : UpperTriangular3StepRep ρA ρC ρE) (g h : Γ) :
    cochainDiff (ρE.linHom ρA) rep.wBlock g h =
      - cupComp ρE ρC rep.aBlock rep.bBlock g h := by
  simp only [cochainDiff, cupComp, rep.wBlock_mul_law g h]
  abel

/-- Converse construction: any triple `(a, b, w)` satisfying the two 1-cocycle identities and
the corner multiplication law defines an `UpperTriangular3StepRep ρA ρC ρE` whose normalized
blocks recover `(a, b, w)`. -/
def ofNormalizedBlocks
    (a : Γ → (C →ₗ[R] A))
    (b : Γ → (E →ₗ[R] C))
    (w : Γ → (E →ₗ[R] A))
    (ha : ∀ g h : Γ, a (g * h) = a g + (ρC.linHom ρA) g (a h))
    (hb : ∀ g h : Γ, b (g * h) = b g + (ρE.linHom ρC) g (b h))
    (hw : ∀ g h : Γ,
      w (g * h) = w g + (ρE.linHom ρA) g (w h) + a g ∘ₗ (ρE.linHom ρC) g (b h)) :
    UpperTriangular3StepRep ρA ρC ρE := by
  have ha1 : a 1 = 0 := by
    have h1 := ha 1 1
    rw [one_mul, map_one, Module.End.one_apply] at h1
    exact left_eq_add.mp h1
  have hb1 : b 1 = 0 := by
    have h1 := hb 1 1
    rw [one_mul, map_one, Module.End.one_apply] at h1
    exact left_eq_add.mp h1
  have hw1 : w 1 = 0 := by
    have h1 := hw 1 1
    rw [one_mul, map_one, Module.End.one_apply, map_one, Module.End.one_apply,
      ha1, hb1, LinearMap.zero_comp, add_zero] at h1
    exact left_eq_add.mp h1
  refine
    { ρW :=
        { toFun := fun g =>
            { toFun := fun x =>
                (ρA g x.1 + a g (ρC g x.2.1) + w g (ρE g x.2.2),
                  ρC g x.2.1 + b g (ρE g x.2.2),
                  ρE g x.2.2)
              map_add' := fun x y => by
                ext <;> simp only [Prod.fst_add, Prod.snd_add, map_add] <;> abel
              map_smul' := fun r x => by
                ext <;> simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, map_smul,
                  smul_add] }
          map_one' := LinearMap.ext fun ⟨u, v, e⟩ => by
            simp [ha1, hb1, hw1]
          map_mul' := fun g h => LinearMap.ext fun ⟨u, v, e⟩ => by
            refine Prod.ext ?_ (Prod.ext ?_ ?_)
            · change ρA (g * h) u + a (g * h) (ρC (g * h) v) + w (g * h) (ρE (g * h) e) =
                ρA g (ρA h u + a h (ρC h v) + w h (ρE h e)) +
                  a g (ρC g (ρC h v + b h (ρE h e))) +
                  w g (ρE g (ρE h e))
              rw [ha g h, hw g h, map_mul, map_mul, map_mul]
              simp only [LinearMap.add_apply, LinearMap.comp_apply, Module.End.mul_apply,
                Representation.linHom_apply, map_add]
              have hCinv : ρC g⁻¹ (ρC g (ρC h v)) = ρC h v := by
                rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
              have hEinv : ρE g⁻¹ (ρE g (ρE h e)) = ρE h e := by
                rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
              rw [hCinv, hEinv]
              abel
            · change ρC (g * h) v + b (g * h) (ρE (g * h) e) =
                ρC g (ρC h v + b h (ρE h e)) + b g (ρE g (ρE h e))
              rw [hb g h, map_mul, map_mul]
              simp only [LinearMap.add_apply, LinearMap.comp_apply, Module.End.mul_apply,
                Representation.linHom_apply, map_add]
              have hEinv : ρE g⁻¹ (ρE g (ρE h e)) = ρE h e := by
                rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
              rw [hEinv]
              abel
            · change ρE (g * h) e = ρE g (ρE h e)
              rw [map_mul, Module.End.mul_apply] }
      α := fun g => a g ∘ₗ ρC g
      β := fun g => b g ∘ₗ ρE g
      ω := fun g => w g ∘ₗ ρE g
      ρW_apply := fun _ _ _ _ => rfl }

lemma ofNormalizedBlocks_aBlock
    (a : Γ → (C →ₗ[R] A)) (b : Γ → (E →ₗ[R] C)) (w : Γ → (E →ₗ[R] A))
    (ha : ∀ g h : Γ, a (g * h) = a g + (ρC.linHom ρA) g (a h))
    (hb : ∀ g h : Γ, b (g * h) = b g + (ρE.linHom ρC) g (b h))
    (hw : ∀ g h : Γ,
      w (g * h) = w g + (ρE.linHom ρA) g (w h) + a g ∘ₗ (ρE.linHom ρC) g (b h))
    (g : Γ) :
    (ofNormalizedBlocks a b w ha hb hw).aBlock g = a g := by
  ext v
  change a g (ρC g (ρC g⁻¹ v)) = a g v
  rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]

lemma ofNormalizedBlocks_bBlock
    (a : Γ → (C →ₗ[R] A)) (b : Γ → (E →ₗ[R] C)) (w : Γ → (E →ₗ[R] A))
    (ha : ∀ g h : Γ, a (g * h) = a g + (ρC.linHom ρA) g (a h))
    (hb : ∀ g h : Γ, b (g * h) = b g + (ρE.linHom ρC) g (b h))
    (hw : ∀ g h : Γ,
      w (g * h) = w g + (ρE.linHom ρA) g (w h) + a g ∘ₗ (ρE.linHom ρC) g (b h))
    (g : Γ) :
    (ofNormalizedBlocks a b w ha hb hw).bBlock g = b g := by
  ext e
  change b g (ρE g (ρE g⁻¹ e)) = b g e
  rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]

lemma ofNormalizedBlocks_wBlock
    (a : Γ → (C →ₗ[R] A)) (b : Γ → (E →ₗ[R] C)) (w : Γ → (E →ₗ[R] A))
    (ha : ∀ g h : Γ, a (g * h) = a g + (ρC.linHom ρA) g (a h))
    (hb : ∀ g h : Γ, b (g * h) = b g + (ρE.linHom ρC) g (b h))
    (hw : ∀ g h : Γ,
      w (g * h) = w g + (ρE.linHom ρA) g (w h) + a g ∘ₗ (ρE.linHom ρC) g (b h))
    (g : Γ) :
    (ofNormalizedBlocks a b w ha hb hw).wBlock g = w g := by
  ext e
  change w g (ρE g (ρE g⁻¹ e)) = w g e
  rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]

end UpperTriangular3StepRep

end UpperTriangular3Step

/-! ============================================================================================
## Section 3: Cyclotomic Representation, `ThreeStepGalExtension` Embedding, and
## Explicit Coboundary-Correction Stability
============================================================================================ -/

section CoboundaryStability

variable {p : ℕ} [ThePrime p] {Γ : Type} [Group Γ] [OverGp Γ p]
  {O : CoeffRing p}

/-- The cyclotomic `ℤ_[p]`-linear `Γ`-representation on `QuotSpan (p ^ m) = ℤ_p / p^m (1)`. -/
def cyclotomicQuotRep (m : ℕ) :
    Representation ℤ_[p] Γ (QuotSpan ((p : ℤ_[p]) ^ m)) where
  toFun g := (cyclotomicGp (toGp g)).val • LinearMap.id
  map_one' := LinearMap.ext fun x => by
    simp
  map_mul' g h := LinearMap.ext fun x => by
    change (cyclotomicGp (toGp (g * h))).val • x =
      (cyclotomicGp (toGp g)).val • ((cyclotomicGp (toGp h)).val • x)
    rw [map_mul, map_mul, Units.val_mul, mul_smul]

lemma cyclotomicQuotRep_apply (m : ℕ) (g : Γ) (a : QuotSpan ((p : ℤ_[p]) ^ m)) :
    cyclotomicQuotRep (p := p) (Γ := Γ) m g a = (cyclotomicGp (toGp g)).val • a := rfl

/-- The `ℤ_[p]`-linear restriction of `Y.ρ` on a Galois lattice `Y`. -/
def galLatticeZpRep (Y : GalLattice O Γ) : Representation ℤ_[p] Γ Y.Carrier where
  toFun g := (Y.ρ g).restrictScalars ℤ_[p]
  map_one' := by
    ext v
    change Y.ρ 1 v = v
    rw [map_one, Module.End.one_apply]
  map_mul' g h := by
    ext v
    change Y.ρ (g * h) v = Y.ρ g (Y.ρ h v)
    rw [map_mul, Module.End.mul_apply]

private lemma linearMap_map_sub {R M N : Type*} [Semiring R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) (a b : M) : f (a - b) = f a - f b :=
  eq_sub_of_add_eq ((f.map_add (a - b) b).symm.trans (congrArg f (sub_add_cancel a b)))

/-- The Yoneda connecting identity extracted directly from a `ThreeStepGalExtension`. -/
lemma ThreeStepGalExtension.yoneda_identity [TopologicalSpace Γ]
    {Y L : GalLattice O Γ} {P : Pairing Y L}
    {y : Γ → Y.Carrier} {x : Γ → L.Carrier}
    (hy_cocycle : ∀ g h : Γ, y (g * h) = y g + Y.ρ g (y h))
    (ext : ThreeStepGalExtension P y x) (g h : Γ) :
    P.modPairing (Y.ρ g (y h)) (x g) =
      ext.c (g * h) - ext.c g - (cyclotomicGp (toGp g)).val • ext.c h := by
  apply ext.ιA_inj
  have h1 : ext.ρW (g * h) ext.w₀ - ext.w₀ =
      ext.sB (y g) + ext.sB (Y.ρ g (y h)) + ext.ιA (ext.c (g * h)) := by
    rw [ext.w₀_coboundary (g * h), hy_cocycle g h, ext.sB.map_add]
  have h2 : ext.ρW (g * h) ext.w₀ - ext.w₀ =
      ext.sB (y g) + ext.ρW g (ext.sB (y h)) +
        ext.ιA (ext.c g) + ext.ιA ((cyclotomicGp (toGp g)).val • ext.c h) := by
    have hgh : ext.ρW (g * h) ext.w₀ - ext.ρW g ext.w₀ =
        ext.ρW g (ext.sB (y h)) + ext.ιA ((cyclotomicGp (toGp g)).val • ext.c h) := by
      have hstep := congrArg (ext.ρW g) (ext.w₀_coboundary h)
      rw [linearMap_map_sub (ext.ρW g), (ext.ρW g).map_add, ← Module.End.mul_apply, ← map_mul,
        ext.ιA_equivariant] at hstep
      exact hstep
    calc ext.ρW (g * h) ext.w₀ - ext.w₀
        = (ext.ρW (g * h) ext.w₀ - ext.ρW g ext.w₀) + (ext.ρW g ext.w₀ - ext.w₀) := by abel
      _ = (ext.ρW g (ext.sB (y h)) + ext.ιA ((cyclotomicGp (toGp g)).val • ext.c h)) +
          (ext.sB (y g) + ext.ιA (ext.c g)) := by rw [hgh, ext.w₀_coboundary g]
      _ = ext.sB (y g) + ext.ρW g (ext.sB (y h)) +
          ext.ιA (ext.c g) + ext.ιA ((cyclotomicGp (toGp g)).val • ext.c h) := by abel
  have hdiff : ext.ρW g (ext.sB (y h)) - ext.sB (Y.ρ g (y h)) =
      ext.ιA (ext.c (g * h)) - ext.ιA (ext.c g) -
        ext.ιA ((cyclotomicGp (toGp g)).val • ext.c h) := by
    have heq := h1.symm.trans h2
    calc ext.ρW g (ext.sB (y h)) - ext.sB (Y.ρ g (y h))
        = (ext.sB (y g) + ext.ρW g (ext.sB (y h)) + ext.ιA (ext.c g) +
            ext.ιA ((cyclotomicGp (toGp g)).val • ext.c h)) -
          ext.sB (y g) - ext.sB (Y.ρ g (y h)) - ext.ιA (ext.c g) -
          ext.ιA ((cyclotomicGp (toGp g)).val • ext.c h) := by abel
      _ = (ext.sB (y g) + ext.sB (Y.ρ g (y h)) + ext.ιA (ext.c (g * h))) -
          ext.sB (y g) - ext.sB (Y.ρ g (y h)) - ext.ιA (ext.c g) -
          ext.ιA ((cyclotomicGp (toGp g)).val • ext.c h) := by rw [← heq]
      _ = ext.ιA (ext.c (g * h)) - ext.ιA (ext.c g) -
          ext.ιA ((cyclotomicGp (toGp g)).val • ext.c h) := by abel
  rw [ext.sB_cocycle g (y h)] at hdiff
  rw [linearMap_map_sub ext.ιA, linearMap_map_sub ext.ιA]
  exact hdiff

/-- Every `ThreeStepGalExtension P y x` (for 1-cocycles `y, x`) canonically determines an
`UpperTriangular3StepRep` on `QuotSpan (p ^ P.exponent) × Y.Carrier × ℤ_[p]` with:
- `aBlock g = P.modPairing.flip (x g)`,
- `bBlock g r = r • y g`,
- `wBlock g r = r • ext.c g`. -/
def ThreeStepGalExtension.toUpperTriangular3StepRep [TopologicalSpace Γ]
    {Y L : GalLattice O Γ} {P : Pairing Y L}
    {y : Γ → Y.Carrier} {x : Γ → L.Carrier}
    (hy_cocycle : ∀ g h : Γ, y (g * h) = y g + Y.ρ g (y h))
    (hx_cocycle : ∀ g h : Γ, x (g * h) = x g + L.ρ g (x h))
    (ext : ThreeStepGalExtension P y x) :
    UpperTriangular3StepRep
      (cyclotomicQuotRep (p := p) (Γ := Γ) P.exponent)
      (galLatticeZpRep Y)
      (Representation.trivial ℤ_[p] Γ ℤ_[p]) := by
  let a : Γ → (Y.Carrier →ₗ[ℤ_[p]] QuotSpan ((p : ℤ_[p]) ^ P.exponent)) :=
    fun g => P.modPairing.flip (x g)
  let b : Γ → (ℤ_[p] →ₗ[ℤ_[p]] Y.Carrier) :=
    fun g => LinearMap.smulRight LinearMap.id (y g)
  let w : Γ → (ℤ_[p] →ₗ[ℤ_[p]] QuotSpan ((p : ℤ_[p]) ^ P.exponent)) :=
    fun g => LinearMap.smulRight LinearMap.id (ext.c g)
  have ha : ∀ g h : Γ,
      a (g * h) = a g + ((galLatticeZpRep Y).linHom (cyclotomicQuotRep (p := p) (Γ := Γ) P.exponent)) g (a h) := by
    intro g h
    refine LinearMap.ext fun v => ?_
    change P.modPairing v (x (g * h)) =
      P.modPairing v (x g) + (cyclotomicGp (toGp g)).val • P.modPairing (Y.ρ g⁻¹ v) (x h)
    rw [hx_cocycle g h, (P.modPairing v).map_add, ← modPairing_equivariant P g (Y.ρ g⁻¹ v) (x h)]
    have hinv : Y.ρ g (Y.ρ g⁻¹ v) = v := by
      rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
    rw [hinv]
  have hb : ∀ g h : Γ,
      b (g * h) = b g + ((Representation.trivial ℤ_[p] Γ ℤ_[p]).linHom (galLatticeZpRep Y)) g (b h) := by
    intro g h
    refine LinearMap.ext fun r => ?_
    change r • y (g * h) = r • y g + (galLatticeZpRep Y g) (r • y h)
    rw [hy_cocycle g h, smul_add, (galLatticeZpRep Y g).map_smul r (y h)]
    rfl
  have hw : ∀ g h : Γ,
      w (g * h) = w g +
        ((Representation.trivial ℤ_[p] Γ ℤ_[p]).linHom (cyclotomicQuotRep (p := p) (Γ := Γ) P.exponent)) g (w h) +
        a g ∘ₗ ((Representation.trivial ℤ_[p] Γ ℤ_[p]).linHom (galLatticeZpRep Y)) g (b h) := by
    intro g h
    have hc_mul : ext.c (g * h) =
        ext.c g + (cyclotomicGp (toGp g)).val • ext.c h + P.modPairing (Y.ρ g (y h)) (x g) := by
      rw [ext.yoneda_identity hy_cocycle g h]
      abel
    refine LinearMap.ext fun r => ?_
    change r • ext.c (g * h) =
      r • ext.c g + (cyclotomicGp (toGp g)).val • (r • ext.c h) +
        P.modPairing ((galLatticeZpRep Y g) (r • y h)) (x g)
    rw [hc_mul, smul_add, smul_add, smul_comm r (cyclotomicGp (toGp g)).val (ext.c h),
      (galLatticeZpRep Y g).map_smul r (y h), P.modPairing.map_smul r (galLatticeZpRep Y g (y h)),
      LinearMap.smul_apply]
    rfl
  exact UpperTriangular3StepRep.ofNormalizedBlocks a b w ha hb hw

omit [OverGp Γ p] in
/-- Generic `sB` and `w₀` coboundary-correction calculation for any `Γ`-equivariant
bilinear pairing `B : M₁ →ₗ[ℤ_[p]] M₂ →ₗ[ℤ_[p]] Q`. -/
private lemma of_coboundary_equiv_aux
    {M₁ M₂ Q W : Type*}
    [AddCommGroup M₁] [Module ℤ_[p] M₁]
    [AddCommGroup M₂] [Module ℤ_[p] M₂]
    [AddCommGroup Q] [Module ℤ_[p] Q]
    [AddCommGroup W] [Module ℤ_[p] W]
    (ρ₁ : Representation ℤ_[p] Γ M₁)
    (ρ₂ : Representation ℤ_[p] Γ M₂)
    (ρQ : Representation ℤ_[p] Γ Q)
    (ρW : Representation ℤ_[p] Γ W)
    (B : M₁ →ₗ[ℤ_[p]] M₂ →ₗ[ℤ_[p]] Q)
    (hB : ∀ (g : Γ) (a : M₁) (b : M₂), B (ρ₁ g a) (ρ₂ g b) = ρQ g (B a b))
    (ιA : Q →ₗ[ℤ_[p]] W)
    (hιA_eq : ∀ (g : Γ) (a : Q), ρW g (ιA a) = ιA (ρQ g a))
    (sB : M₁ →ₗ[ℤ_[p]] W)
    {y y' : Γ → M₁} {x x' : Γ → M₂}
    (hsB_cocycle : ∀ (g : Γ) (b : M₁), ρW g (sB b) - sB (ρ₁ g b) = ιA (B (ρ₁ g b) (x g)))
    (w₀ : W) (c : Γ → Q)
    (hw₀ : ∀ g : Γ, ρW g w₀ - w₀ = sB (y g) + ιA (c g))
    (v₀ : M₁) (l₀ : M₂)
    (hy' : ∀ g : Γ, y' g = y g + (ρ₁ g v₀ - v₀))
    (hx' : ∀ g : Γ, x' g = x g + (ρ₂ g l₀ - l₀)) :
    let sB' : M₁ →ₗ[ℤ_[p]] W := sB + ιA.comp (B.flip l₀)
    let corr : Γ → Q := fun g => B (ρ₁ g v₀) (x' g) - B (y g) l₀
    (∀ (g : Γ) (b : M₁), ρW g (sB' b) - sB' (ρ₁ g b) = ιA (B (ρ₁ g b) (x' g))) ∧
    (∀ g : Γ, ρW g (w₀ + sB' v₀) - (w₀ + sB' v₀) = sB' (y' g) + ιA (c g + corr g)) := by
  intro sB' corr
  have hsB'_cocycle : ∀ (g : Γ) (b : M₁),
      ρW g (sB' b) - sB' (ρ₁ g b) = ιA (B (ρ₁ g b) (x' g)) := by
    intro g b
    dsimp only [sB']
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.flip_apply, map_add, hιA_eq]
    rw [← hB g b l₀, hx' g, map_add, map_sub, map_add, map_sub]
    have hsB := hsB_cocycle g b
    calc ρW g (sB b) + ιA (B (ρ₁ g b) (ρ₂ g l₀)) - (sB (ρ₁ g b) + ιA (B (ρ₁ g b) l₀))
        = (ρW g (sB b) - sB (ρ₁ g b)) + ιA (B (ρ₁ g b) (ρ₂ g l₀)) - ιA (B (ρ₁ g b) l₀) := by abel
      _ = ιA (B (ρ₁ g b) (x g)) + (ιA (B (ρ₁ g b) (ρ₂ g l₀)) - ιA (B (ρ₁ g b) l₀)) := by
            rw [hsB]; abel
  refine ⟨hsB'_cocycle, fun g => ?_⟩
  have hw := hw₀ g
  have hv := hsB'_cocycle g v₀
  have hsBy : sB (y g) = sB' (y g) - ιA (B (y g) l₀) := by
    dsimp only [sB']
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.flip_apply]
    abel
  calc ρW g (w₀ + sB' v₀) - (w₀ + sB' v₀)
      = (ρW g w₀ - w₀) + (ρW g (sB' v₀) - sB' (ρ₁ g v₀)) + (sB' (ρ₁ g v₀) - sB' v₀) := by
          rw [map_add]; abel
    _ = (sB (y g) + ιA (c g)) + ιA (B (ρ₁ g v₀) (x' g)) + sB' (ρ₁ g v₀ - v₀) := by
          rw [hw, hv, map_sub]
    _ = (sB' (y g) + sB' (ρ₁ g v₀ - v₀)) +
          (ιA (c g) + ιA (B (ρ₁ g v₀) (x' g)) - ιA (B (y g) l₀)) := by
          rw [hsBy]; abel
    _ = sB' (y' g) + ιA (c g + corr g) := by
          rw [← map_add sB', ← hy' g]
          dsimp only [corr]
          rw [map_add, map_sub]
          abel

/-- **Explicit Coboundary-Correction Stability for `ThreeStepGalExtension`:**
If `y' g = y g + (Y.ρ g v₀ - v₀)` and `x' g = x g + (L.ρ g l₀ - l₀)` differ from `y, x` by
explicit 1-coboundaries, constructs the corrected `ThreeStepGalExtension P y' x'` on the same
underlying `Γ`-module `(ext.W, ext.ρW)` by modifying:
- `sB' b := ext.sB b + ext.ιA (P.modPairing b l₀)`
- `w₀' := ext.w₀ + sB' v₀`
- `c' g := ext.c g + (P.modPairing (Y.ρ g v₀) (x' g) - P.modPairing (y g) l₀)`. -/
def ThreeStepGalExtension.of_coboundary_equiv [TopologicalSpace Γ]
    {Y L : GalLattice O Γ} {P : Pairing Y L}
    {y y' : Γ → Y.Carrier} {x x' : Γ → L.Carrier}
    (v₀ : Y.Carrier) (l₀ : L.Carrier)
    (hy' : ∀ g : Γ, y' g = y g + (Y.ρ g v₀ - v₀))
    (hx' : ∀ g : Γ, x' g = x g + (L.ρ g l₀ - l₀))
    (hcorr_cont : Continuous (fun g : Γ =>
      zmodPowToUnits P.exponent (P.modPairing (Y.ρ g v₀) (x' g) - P.modPairing (y g) l₀)))
    (ext : ThreeStepGalExtension P y x) :
    ThreeStepGalExtension P y' x' :=
  have haux := of_coboundary_equiv_aux
    (galLatticeZpRep Y) (galLatticeZpRep L) (cyclotomicQuotRep (p := p) (Γ := Γ) P.exponent)
    ext.ρW P.modPairing (modPairing_equivariant P) ext.ιA ext.ιA_equivariant ext.sB
    ext.sB_cocycle ext.w₀ ext.c ext.w₀_coboundary v₀ l₀ hy' hx'
  let sB' : Y.Carrier →ₗ[ℤ_[p]] ext.W := ext.sB + ext.ιA.comp (P.modPairing.flip l₀)
  let corr : Γ → QuotSpan ((p : ℤ_[p]) ^ P.exponent) :=
    fun g => P.modPairing (Y.ρ g v₀) (x' g) - P.modPairing (y g) l₀
  { W := ext.W
    ρW := ext.ρW
    ιA := ext.ιA
    ιA_inj := ext.ιA_inj
    ιA_equivariant := ext.ιA_equivariant
    sB := sB'
    sB_cocycle := haux.1
    w₀ := ext.w₀ + sB' v₀
    c := fun g => ext.c g + corr g
    c_continuous := by
      have hfun : (fun g : Γ => zmodPowToUnits P.exponent (ext.c g + corr g)) =
          fun g : Γ => zmodPowToUnits P.exponent (ext.c g) + zmodPowToUnits P.exponent (corr g) := by
        funext g
        exact map_add (zmodPowToUnits P.exponent) (ext.c g) (corr g)
      rw [hfun]
      exact ext.c_continuous.add hcorr_cont
    w₀_coboundary := haux.2 }

omit [OverGp Γ p] in
/-- Generic bilinear coboundary-shift identity for any `Γ`-equivariant bilinear pairing `B`. -/
private lemma bilinear_cup_sub_of_coboundary_equiv
    {M₁ M₂ Q : Type*}
    [AddCommGroup M₁] [Module ℤ_[p] M₁]
    [AddCommGroup M₂] [Module ℤ_[p] M₂]
    [AddCommGroup Q] [Module ℤ_[p] Q]
    (ρ₁ : Representation ℤ_[p] Γ M₁)
    (ρ₂ : Representation ℤ_[p] Γ M₂)
    (ρQ : Representation ℤ_[p] Γ Q)
    (B : M₁ →ₗ[ℤ_[p]] M₂ →ₗ[ℤ_[p]] Q)
    (hB : ∀ (g : Γ) (a : M₁) (b : M₂), B (ρ₁ g a) (ρ₂ g b) = ρQ g (B a b))
    {y y' : Γ → M₁} {x x' : Γ → M₂}
    (v₀ : M₁) (l₀ : M₂)
    (hy_cocycle : ∀ g h : Γ, y (g * h) = y g + ρ₁ g (y h))
    (hx_cocycle : ∀ g h : Γ, x (g * h) = x g + ρ₂ g (x h))
    (hy' : ∀ g : Γ, y' g = y g + (ρ₁ g v₀ - v₀))
    (hx' : ∀ g : Γ, x' g = x g + (ρ₂ g l₀ - l₀))
    (g h : Γ) :
    B (y' g) (ρ₂ g (x' h)) - B (y g) (ρ₂ g (x h)) =
      cochainDiff ρQ (fun t => B v₀ (x' t) - B (y t) (ρ₂ t l₀)) g h := by
  have hx'_cocycle : x' (g * h) = x' g + ρ₂ g (x' h) := by
    rw [hx' (g * h), hx' g, hx' h, hx_cocycle g h, map_add, map_sub, map_mul, Module.End.mul_apply]
    abel
  have hpart1 : B (ρ₁ g v₀ - v₀) (ρ₂ g (x' h)) =
      ρQ g (B v₀ (x' h)) - B v₀ (x' (g * h)) + B v₀ (x' g) := by
    rw [← hB g v₀ (x' h), hx'_cocycle, map_add, map_sub, LinearMap.sub_apply]
    abel
  have hpart2 : B (y g) (ρ₂ g (ρ₂ h l₀ - l₀)) =
      - (ρQ g (B (y h) (ρ₂ h l₀)) - B (y (g * h)) (ρ₂ (g * h) l₀) + B (y g) (ρ₂ g l₀)) := by
    rw [← hB g (y h) (ρ₂ h l₀), hy_cocycle g h, map_mul, Module.End.mul_apply,
      map_add, LinearMap.add_apply, map_sub, map_sub]
    abel
  have hsplit : B (y' g) (ρ₂ g (x' h)) - B (y g) (ρ₂ g (x h)) =
      B (ρ₁ g v₀ - v₀) (ρ₂ g (x' h)) + B (y g) (ρ₂ g (ρ₂ h l₀ - l₀)) := by
    rw [hy' g, map_add, LinearMap.add_apply, hx' h, map_add, map_add]
    abel
  simp only [cochainDiff, map_sub]
  rw [hsplit, hpart1, hpart2]
  abel

/-- **Explicit 1-cochain difference formula under coboundary shifts:**
For 1-cocycles `y, x` and coboundary-equivalent `y' g = y g + (Y.ρ g v₀ - v₀)`,
`x' g = x g + (L.ρ g l₀ - l₀)`, the difference of cup-product 2-cocycles is the exact
coboundary of `η g := P.modPairing v₀ (x' g) - P.modPairing (y g) (L.ρ g l₀)`. -/
lemma modPairing_cup_sub_of_coboundary_equiv [TopologicalSpace Γ]
    {Y L : GalLattice O Γ} (P : Pairing Y L)
    {y y' : Γ → Y.Carrier} {x x' : Γ → L.Carrier}
    (v₀ : Y.Carrier) (l₀ : L.Carrier)
    (hy_cocycle : ∀ g h : Γ, y (g * h) = y g + Y.ρ g (y h))
    (hx_cocycle : ∀ g h : Γ, x (g * h) = x g + L.ρ g (x h))
    (hy' : ∀ g : Γ, y' g = y g + (Y.ρ g v₀ - v₀))
    (hx' : ∀ g : Γ, x' g = x g + (L.ρ g l₀ - l₀))
    (g h : Γ) :
    P.modPairing (y' g) (L.ρ g (x' h)) - P.modPairing (y g) (L.ρ g (x h)) =
      cochainDiff (cyclotomicQuotRep (p := p) (Γ := Γ) P.exponent)
        (fun t => P.modPairing v₀ (x' t) - P.modPairing (y t) (L.ρ t l₀)) g h :=
  bilinear_cup_sub_of_coboundary_equiv
    (galLatticeZpRep Y) (galLatticeZpRep L) (cyclotomicQuotRep (p := p) (Γ := Γ) P.exponent)
    P.modPairing (modPairing_equivariant P) v₀ l₀ hy_cocycle hx_cocycle hy' hx' g h

/-- **Cup-coboundary invariance under explicit 1-coboundary shifts:**
`P.IsCupCoboundary y x ↔ P.IsCupCoboundary y' x'` whenever `y', x'` differ from 1-cocycles
`y, x` by explicit 1-coboundaries and the correction cochain
`g ↦ zmodPowToUnits P.exponent (P.modPairing v₀ (x' g) - P.modPairing (y g) (L.ρ g l₀))`
is continuous. -/
theorem isCupCoboundary_iff_of_coboundary_equiv [TopologicalSpace Γ]
    {Y L : GalLattice O Γ} (P : Pairing Y L)
    {y y' : Γ → Y.Carrier} {x x' : Γ → L.Carrier}
    (v₀ : Y.Carrier) (l₀ : L.Carrier)
    (hy_cocycle : ∀ g h : Γ, y (g * h) = y g + Y.ρ g (y h))
    (hx_cocycle : ∀ g h : Γ, x (g * h) = x g + L.ρ g (x h))
    (hy' : ∀ g : Γ, y' g = y g + (Y.ρ g v₀ - v₀))
    (hx' : ∀ g : Γ, x' g = x g + (L.ρ g l₀ - l₀))
    (hη_cont : Continuous (fun g : Γ =>
      zmodPowToUnits P.exponent (P.modPairing v₀ (x' g) - P.modPairing (y g) (L.ρ g l₀)))) :
    P.IsCupCoboundary y x ↔ P.IsCupCoboundary y' x' := by
  let η : Γ → QuotSpan ((p : ℤ_[p]) ^ P.exponent) :=
    fun t => P.modPairing v₀ (x' t) - P.modPairing (y t) (L.ρ t l₀)
  let Φ := fun q : Γ × Γ => zmodPowToUnits P.exponent (P.modPairing (y q.1) (L.ρ q.1 (x q.2)))
  let Φ' := fun q : Γ × Γ => zmodPowToUnits P.exponent (P.modPairing (y' q.1) (L.ρ q.1 (x' q.2)))
  have hdiff_B2 : Φ' - Φ ∈ New.B2 (unitsRep.comp toGp) := by
    refine ⟨fun g => zmodPowToUnits P.exponent (η g), hη_cont, fun g h => ?_⟩
    change zmodPowToUnits P.exponent (P.modPairing (y' g) (L.ρ g (x' h))) -
        zmodPowToUnits P.exponent (P.modPairing (y g) (L.ρ g (x h))) =
      (unitsRep.comp toGp) g (zmodPowToUnits P.exponent (η h)) -
        zmodPowToUnits P.exponent (η (g * h)) +
        zmodPowToUnits P.exponent (η g)
    rw [← map_sub (zmodPowToUnits P.exponent),
      modPairing_cup_sub_of_coboundary_equiv P v₀ l₀ hy_cocycle hx_cocycle hy' hx' g h]
    change zmodPowToUnits P.exponent
        ((cyclotomicGp (toGp g)).val • η h - η (g * h) + η g) = _
    rw [map_add (zmodPowToUnits P.exponent), map_sub (zmodPowToUnits P.exponent)]
    have hact : zmodPowToUnits P.exponent ((cyclotomicGp (toGp g)).val • η h) =
        (unitsRep.comp toGp) g (zmodPowToUnits P.exponent (η h)) := by
      simpa using map_cyclotomicGp_smul (zmodPowToUnits P.exponent)
        (nsmul_zmodPowToUnits (m := P.exponent)) (η h) (toGp g)
    rw [hact]
  constructor
  · intro hΦ
    have hadd : (Φ' - Φ) + Φ ∈ New.B2 (unitsRep.comp toGp) :=
      (New.B2 (unitsRep.comp toGp)).add_mem hdiff_B2 hΦ
    change Φ' ∈ New.B2 (unitsRep.comp toGp)
    simpa [sub_add_cancel] using hadd
  · intro hΦ'
    change Φ' ∈ New.B2 (unitsRep.comp toGp) at hΦ'
    have hsub : Φ' - (Φ' - Φ) ∈ New.B2 (unitsRep.comp toGp) :=
      sub_mem hΦ' hdiff_B2
    change Φ ∈ New.B2 (unitsRep.comp toGp)
    simpa [sub_sub_cancel] using hsub

end CoboundaryStability

/-! ============================================================================================
## Section 4: Naturality Through Equivariant Coefficient Maps
============================================================================================ -/

section EquivariantNaturality

variable {R : Type*} [CommRing R] {Γ : Type*} [Group Γ]

/-- **Naturality on `UpperTriangular3StepRep` (general `R`-linear form):**
For any `Γ`-equivariant `R`-linear map `μ : (E →ₗ[R] A) →ₗ[R] N`, applying `μ` to the
explicit normalized corner cochain `rep.wBlock` yields
`δ (μ ∘ w) = - μ (a ⌣ b)` directly by naturality of `cochainDiff`. -/
theorem UpperTriangular3StepRep.cochainDiff_map_wBlock
    {A C E N : Type*}
    [AddCommGroup A] [Module R A]
    [AddCommGroup C] [Module R C]
    [AddCommGroup E] [Module R E]
    [AddCommGroup N] [Module R N]
    {ρA : Representation R Γ A} {ρC : Representation R Γ C}
    {ρE : Representation R Γ E} {ρN : Representation R Γ N}
    (rep : UpperTriangular3StepRep ρA ρC ρE)
    (μ : (E →ₗ[R] A) →ₗ[R] N)
    (hμ : ∀ (g : Γ) (f : E →ₗ[R] A), μ ((ρE.linHom ρA) g f) = ρN g (μ f))
    (g h : Γ) :
    cochainDiff ρN (fun x => μ (rep.wBlock x)) g h =
      - μ (cupComp ρE ρC rep.aBlock rep.bBlock g h) := by
  rw [cochainDiff_comp_equivariant μ hμ rep.wBlock g h,
    rep.cochainDiff_wBlock_eq_neg_cup g h, map_neg]

end EquivariantNaturality

section CyclotomicNaturality

variable {p : ℕ} [ThePrime p] {Γ : Type} [Group Γ] [OverGp Γ p]

/-- **Naturality into `QuotSpan (p ^ m)` (cyclotomic twist `ℤ_p / p^m (1)`):**
Given any `Γ`-equivariant `ℤ_[p]`-linear map `μ : (E →ₗ[ℤ_[p]] A) →ₗ[ℤ_[p]] QuotSpan (p ^ m)`,
applying `μ` to the explicit corner cochain `rep.wBlock` yields
`δ (μ ∘ w) = - μ (a ⌣ b)` in `QuotSpan (p ^ m)`. -/
theorem UpperTriangular3StepRep.cochainDiff_map_wBlock_cyclotomic
    {A C E : Type*}
    [AddCommGroup A] [Module ℤ_[p] A]
    [AddCommGroup C] [Module ℤ_[p] C]
    [AddCommGroup E] [Module ℤ_[p] E]
    {ρA : Representation ℤ_[p] Γ A} {ρC : Representation ℤ_[p] Γ C}
    {ρE : Representation ℤ_[p] Γ E}
    (rep : UpperTriangular3StepRep ρA ρC ρE)
    (m : ℕ)
    (μ : (E →ₗ[ℤ_[p]] A) →ₗ[ℤ_[p]] QuotSpan ((p : ℤ_[p]) ^ m))
    (hμ : ∀ (g : Γ) (f : E →ₗ[ℤ_[p]] A),
      μ ((ρE.linHom ρA) g f) = (cyclotomicGp (toGp g)).val • μ f)
    (g h : Γ) :
    cochainDiff (cyclotomicQuotRep (p := p) (Γ := Γ) m) (fun x => μ (rep.wBlock x)) g h =
      - μ (cupComp ρE ρC rep.aBlock rep.bBlock g h) :=
  rep.cochainDiff_map_wBlock μ hμ g h

/-- Pushing `μ (a ⌣ b)` forward along `zmodPowToUnits m` lands in `New.B2 (unitsRep.comp toGp)`
whenever `g ↦ zmodPowToUnits m (μ (rep.wBlock g))` is continuous. -/
theorem UpperTriangular3StepRep.cupComp_mem_B2_of_equivariant [TopologicalSpace Γ]
    {A C E : Type*}
    [AddCommGroup A] [Module ℤ_[p] A]
    [AddCommGroup C] [Module ℤ_[p] C]
    [AddCommGroup E] [Module ℤ_[p] E]
    {ρA : Representation ℤ_[p] Γ A} {ρC : Representation ℤ_[p] Γ C}
    {ρE : Representation ℤ_[p] Γ E}
    (rep : UpperTriangular3StepRep ρA ρC ρE)
    (m : ℕ)
    (μ : (E →ₗ[ℤ_[p]] A) →ₗ[ℤ_[p]] QuotSpan ((p : ℤ_[p]) ^ m))
    (hμ : ∀ (g : Γ) (f : E →ₗ[ℤ_[p]] A),
      μ ((ρE.linHom ρA) g f) = (cyclotomicGp (toGp g)).val • μ f)
    (hcont : Continuous (fun g : Γ => zmodPowToUnits m (μ (rep.wBlock g)))) :
    (fun q : Γ × Γ => zmodPowToUnits m (μ (cupComp ρE ρC rep.aBlock rep.bBlock q.1 q.2))) ∈
      New.B2 (unitsRep.comp toGp) := by
  refine ⟨fun g => - zmodPowToUnits m (μ (rep.wBlock g)), hcont.neg, fun g h => ?_⟩
  dsimp only
  have hcob := rep.cochainDiff_map_wBlock_cyclotomic m μ hμ g h
  have hpos : μ (cupComp ρE ρC rep.aBlock rep.bBlock g h) =
      cochainDiff (cyclotomicQuotRep (p := p) (Γ := Γ) m)
        (fun x => - μ (rep.wBlock x)) g h := by
    rw [cochainDiff_neg, hcob, neg_neg]
  rw [hpos]
  change zmodPowToUnits m
      ((cyclotomicGp (toGp g)).val • (- μ (rep.wBlock h)) - (- μ (rep.wBlock (g * h))) +
        (- μ (rep.wBlock g))) = _
  rw [map_add (zmodPowToUnits m), map_sub (zmodPowToUnits m),
    map_neg (zmodPowToUnits m), map_neg (zmodPowToUnits m)]
  have hact : zmodPowToUnits m ((cyclotomicGp (toGp g)).val • (- μ (rep.wBlock h))) =
      (unitsRep.comp toGp) g (- zmodPowToUnits m (μ (rep.wBlock h))) := by
    rw [← map_neg (zmodPowToUnits m)]
    simpa using map_cyclotomicGp_smul (zmodPowToUnits m)
      (nsmul_zmodPowToUnits (m := m)) (- μ (rep.wBlock h)) (toGp g)
  rw [hact]

/-- If a `Γ`-equivariant map `μ : (E →ₗ[ℤ_[p]] A) →ₗ[ℤ_[p]] QuotSpan (p ^ P.exponent)` factors
the pairing `P.modPairing` directly as
`μ (a g ∘ₗ g • b h) = P.modPairing (y g) (L.ρ g (x h))`, then `P.IsCupCoboundary y x` holds. -/
theorem UpperTriangular3StepRep.isCupCoboundary_of_equivariant_factoring
    [TopologicalSpace Γ] {O : CoeffRing p} {Y L : GalLattice O Γ} (P : Pairing Y L)
    {y : Γ → Y.Carrier} {x : Γ → L.Carrier}
    {A C E : Type*}
    [AddCommGroup A] [Module ℤ_[p] A]
    [AddCommGroup C] [Module ℤ_[p] C]
    [AddCommGroup E] [Module ℤ_[p] E]
    {ρA : Representation ℤ_[p] Γ A} {ρC : Representation ℤ_[p] Γ C}
    {ρE : Representation ℤ_[p] Γ E}
    (rep : UpperTriangular3StepRep ρA ρC ρE)
    (μ : (E →ₗ[ℤ_[p]] A) →ₗ[ℤ_[p]] QuotSpan ((p : ℤ_[p]) ^ P.exponent))
    (hμ : ∀ (g : Γ) (f : E →ₗ[ℤ_[p]] A),
      μ ((ρE.linHom ρA) g f) = (cyclotomicGp (toGp g)).val • μ f)
    (hfactor : ∀ g h : Γ,
      μ (cupComp ρE ρC rep.aBlock rep.bBlock g h) = P.modPairing (y g) (L.ρ g (x h)))
    (hcont : Continuous (fun g : Γ => zmodPowToUnits P.exponent (μ (rep.wBlock g)))) :
    P.IsCupCoboundary y x := by
  have hmem := rep.cupComp_mem_B2_of_equivariant P.exponent μ hμ hcont
  have hfun : (fun q : Γ × Γ =>
        zmodPowToUnits P.exponent (P.modPairing (y q.1) (L.ρ q.1 (x q.2)))) =
      fun q : Γ × Γ =>
        zmodPowToUnits P.exponent (μ (cupComp ρE ρC rep.aBlock rep.bBlock q.1 q.2)) := by
    funext ⟨g, h⟩
    rw [hfactor g h]
  rw [Pairing.IsCupCoboundary, hfun]
  exact hmem

omit [OverGp Γ p] in
/-- Generic graded-commutativity combination for an arbitrary `Γ`-equivariant bilinear pairing `B`. -/
private lemma graded_comm_coboundary_aux
    {M₁ M₂ Q : Type*}
    [AddCommGroup M₁] [Module ℤ_[p] M₁]
    [AddCommGroup M₂] [Module ℤ_[p] M₂]
    [AddCommGroup Q] [Module ℤ_[p] Q]
    (ρ₁ : Representation ℤ_[p] Γ M₁)
    (ρ₂ : Representation ℤ_[p] Γ M₂)
    (ρQ : Representation ℤ_[p] Γ Q)
    (B : M₁ →ₗ[ℤ_[p]] M₂ →ₗ[ℤ_[p]] Q)
    (hB : ∀ (g : Γ) (a : M₁) (b : M₂), B (ρ₁ g a) (ρ₂ g b) = ρQ g (B a b))
    {y : Γ → M₁} {x : Γ → M₂}
    (hy_cocycle : ∀ g h : Γ, y (g * h) = y g + ρ₁ g (y h))
    (hx_cocycle : ∀ g h : Γ, x (g * h) = x g + ρ₂ g (x h))
    (c : Γ → Q)
    (hc : ∀ g h : Γ, cochainDiff ρQ c g h = - B (ρ₁ g (y h)) (x g))
    (g h : Γ) :
    B (y g) (ρ₂ g (x h)) =
      cochainDiff ρQ (fun t => c t - B (y t) (x t)) g h := by
  have hd : cochainDiff ρQ (fun t => B (y t) (x t)) g h =
      - B (y g) (ρ₂ g (x h)) - B (ρ₁ g (y h)) (x g) := by
    simp only [cochainDiff]
    rw [← hB g (y h) (x h), hy_cocycle g h, hx_cocycle g h,
      map_add (B (y g + ρ₁ g (y h))), map_add B, LinearMap.add_apply, LinearMap.add_apply]
    abel
  rw [cochainDiff_sub, hc g h, hd]
  abel

/-- Swapped-order variant (matching Yoneda composition `P.modPairing (Y.ρ g (y h)) (x g)`):
if `y, x` are 1-cocycles, `μ` factors the swapped cup product
`μ (a g ∘ₗ g • b h) = P.modPairing (Y.ρ g (y h)) (x g)`, and both `μ ∘ w` and the diagonal
`g ↦ P.modPairing (y g) (x g)` are continuous after `zmodPowToUnits P.exponent`, then
`P.IsCupCoboundary y x` holds via graded commutativity. -/
theorem UpperTriangular3StepRep.isCupCoboundary_of_equivariant_factoring_swap
    [TopologicalSpace Γ] {O : CoeffRing p} {Y L : GalLattice O Γ} (P : Pairing Y L)
    {y : Γ → Y.Carrier} {x : Γ → L.Carrier}
    (hy_cocycle : ∀ g h : Γ, y (g * h) = y g + Y.ρ g (y h))
    (hx_cocycle : ∀ g h : Γ, x (g * h) = x g + L.ρ g (x h))
    (hdiag_cont : Continuous (fun g : Γ => zmodPowToUnits P.exponent (P.modPairing (y g) (x g))))
    {A C E : Type*}
    [AddCommGroup A] [Module ℤ_[p] A]
    [AddCommGroup C] [Module ℤ_[p] C]
    [AddCommGroup E] [Module ℤ_[p] E]
    {ρA : Representation ℤ_[p] Γ A} {ρC : Representation ℤ_[p] Γ C}
    {ρE : Representation ℤ_[p] Γ E}
    (rep : UpperTriangular3StepRep ρA ρC ρE)
    (μ : (E →ₗ[ℤ_[p]] A) →ₗ[ℤ_[p]] QuotSpan ((p : ℤ_[p]) ^ P.exponent))
    (hμ : ∀ (g : Γ) (f : E →ₗ[ℤ_[p]] A),
      μ ((ρE.linHom ρA) g f) = (cyclotomicGp (toGp g)).val • μ f)
    (hfactor : ∀ g h : Γ,
      μ (cupComp ρE ρC rep.aBlock rep.bBlock g h) = P.modPairing (Y.ρ g (y h)) (x g))
    (hcont : Continuous (fun g : Γ => zmodPowToUnits P.exponent (μ (rep.wBlock g)))) :
    P.IsCupCoboundary y x := by
  let c_tot : Γ → QuotSpan ((p : ℤ_[p]) ^ P.exponent) :=
    fun g => μ (rep.wBlock g) - P.modPairing (y g) (x g)
  have hcob_mod : ∀ g h : Γ,
      P.modPairing (y g) (L.ρ g (x h)) =
        (cyclotomicGp (toGp g)).val • c_tot h - c_tot (g * h) + c_tot g := fun g h =>
    graded_comm_coboundary_aux
      (galLatticeZpRep Y) (galLatticeZpRep L) (cyclotomicQuotRep (p := p) (Γ := Γ) P.exponent)
      P.modPairing (modPairing_equivariant P) hy_cocycle hx_cocycle
      (fun t => μ (rep.wBlock t))
      (fun g' h' => by
        rw [rep.cochainDiff_map_wBlock_cyclotomic P.exponent μ hμ g' h', hfactor g' h']
        rfl)
      g h
  refine ⟨fun g => zmodPowToUnits P.exponent (c_tot g), ?_, ?_⟩
  · have hfun : (fun g : Γ => zmodPowToUnits P.exponent (c_tot g)) =
        fun g : Γ => zmodPowToUnits P.exponent (μ (rep.wBlock g)) -
          zmodPowToUnits P.exponent (P.modPairing (y g) (x g)) := by
      funext g
      exact map_sub (zmodPowToUnits P.exponent) (μ (rep.wBlock g)) (P.modPairing (y g) (x g))
    rw [hfun]
    exact hcont.sub hdiag_cont
  · intro g h
    dsimp only
    rw [hcob_mod g h, map_add (zmodPowToUnits P.exponent), map_sub (zmodPowToUnits P.exponent)]
    have hact : zmodPowToUnits P.exponent ((cyclotomicGp (toGp g)).val • c_tot h) =
        (unitsRep.comp toGp) g (zmodPowToUnits P.exponent (c_tot h)) := by
      simpa using map_cyclotomicGp_smul (zmodPowToUnits P.exponent)
        (nsmul_zmodPowToUnits (m := P.exponent)) (c_tot h) (toGp g)
    rw [hact]

end CyclotomicNaturality

end New.Congruences.FontaineLaffaille
