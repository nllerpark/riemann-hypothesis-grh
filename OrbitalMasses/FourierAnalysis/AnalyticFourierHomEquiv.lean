-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.FourierAnalysis.AnalyticFourierAveraging

/-! Full preservation of intertwining spaces by a single Fourier fiber.
Restriction is inverted by the explicit finite conjugation sum divided by
the little-group cardinality. This proves the Hom equivalence concretely. -/
namespace A32.AnalyticFourierHomEquiv
open scoped BigOperators
open A32.AnalyticFourierWeights A32.AnalyticFourierOrbit
open A32.AnalyticFourierIntertwiners A32.AnalyticFourierAveraging
attribute [local instance] Classical.propDecidable

variable {V L E F : Type*} [AddCommGroup V] [Fintype V] [Group L] [Fintype L]
  [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
  (φ : L →* MulAut (Multiplicative V))
  (ρ : Representation ℂ ((Multiplicative V) ⋊[φ] L) E)
  (σ : Representation ℂ ((Multiplicative V) ⋊[φ] L) F)
  (ψ : AddChar V ℂ)

omit [Fintype L] in
/-- On the chosen fiber the projected extension is exactly the original map. -/
theorem liftFiber_on_weight
    (T : (fiberRepresentation φ ρ ψ).IntertwiningMap (fiberRepresentation φ σ ψ))
    (x : weightSpace (normalRepresentation φ ρ) ψ) :
    liftFiber φ ρ σ ψ T (x : E) = (T x : F) := by
  have hq : fiberProjection φ ρ ψ (x : E) = x := by
    apply Subtype.ext
    exact weightProjector_eq_self (normalRepresentation φ ρ) ψ x.property
  change (T (fiberProjection φ ρ ψ (x : E)) : F) = (T x : F)
  rw [hq]

omit [Fintype L] in
/-- A stabilizer conjugate contributes one copy of the fiber map. -/
theorem conjugateTerm_of_mem
    (T : (fiberRepresentation φ ρ ψ).IntertwiningMap (fiberRepresentation φ σ ψ))
    (l : L) (hl : l ∈ littleGroup φ ψ)
    (x : weightSpace (normalRepresentation φ ρ) ψ) :
    σ (SemidirectProduct.inr l)
      (liftFiber φ ρ σ ψ T (ρ (SemidirectProduct.inr l⁻¹) (x : E))) = (T x : F) := by
  have h := liftFiber_little φ ρ σ ψ T (⟨l,hl⟩ : littleGroup φ ψ)⁻¹ (x : E)
  change liftFiber φ ρ σ ψ T (ρ (SemidirectProduct.inr l⁻¹) (x : E)) =
    σ (SemidirectProduct.inr l⁻¹) (liftFiber φ ρ σ ψ T (x : E)) at h
  rw [h]
  rw [← Module.End.mul_apply, ← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one]
  exact liftFiber_on_weight φ ρ σ ψ T x

omit [Fintype L] in
/-- Orthogonality kills every conjugate outside the actual little group. -/
theorem conjugateTerm_of_not_mem
    (T : (fiberRepresentation φ ρ ψ).IntertwiningMap (fiberRepresentation φ σ ψ))
    (l : L) (hl : l ∉ littleGroup φ ψ)
    (x : weightSpace (normalRepresentation φ ρ) ψ) :
    σ (SemidirectProduct.inr l)
      (liftFiber φ ρ σ ψ T (ρ (SemidirectProduct.inr l⁻¹) (x : E))) = 0 := by
  have hi : l⁻¹ ∉ littleGroup φ ψ := by
    intro hi
    apply hl
    simpa using (littleGroup φ ψ).inv_mem hi
  have hne : ψ ≠ transportCharacter (additiveAction φ l⁻¹) ψ := by
    intro h
    exact hi h.symm
  have hw := (semidirectWeightTransport φ ρ l⁻¹ ψ x).property
  change ρ (SemidirectProduct.inr l⁻¹) (x : E) ∈
    weightSpace (normalRepresentation φ ρ)
      (transportCharacter (additiveAction φ l⁻¹) ψ) at hw
  have hq : fiberProjection φ ρ ψ (ρ (SemidirectProduct.inr l⁻¹) (x : E)) = 0 := by
    apply Subtype.ext
    exact weightProjector_eq_zero (normalRepresentation φ ρ) hne hw
  change σ (SemidirectProduct.inr l)
    (T (fiberProjection φ ρ ψ (ρ (SemidirectProduct.inr l⁻¹) (x : E))) : F) = 0
  rw [hq, map_zero]
  simp

/-- Exactly |Lψ| conjugates survive on the chosen weight space. -/
theorem sumLift_on_weight
    (T : (fiberRepresentation φ ρ ψ).IntertwiningMap (fiberRepresentation φ σ ψ))
    (x : weightSpace (normalRepresentation φ ρ) ψ) :
    sumLift φ ρ σ ψ T (x : E) = (Fintype.card (littleGroup φ ψ) : ℂ) • (T x : F) := by
  rw [sumLift_apply]
  have ht (l : L) : σ (SemidirectProduct.inr l)
      (liftFiber φ ρ σ ψ T (ρ (SemidirectProduct.inr l⁻¹) (x : E))) =
      if l ∈ littleGroup φ ψ then (T x : F) else 0 := by
    split_ifs with hl
    · exact conjugateTerm_of_mem φ ρ σ ψ T l hl x
    · exact conjugateTerm_of_not_mem φ ρ σ ψ T l hl x
  simp_rw [ht]
  simp [Finset.sum_ite, Fintype.card_subtype, Nat.cast_smul_eq_nsmul]

/-- Explicit full-group extension of a little-group intertwiner. -/
noncomputable def extendIntertwiner
    (T : (fiberRepresentation φ ρ ψ).IntertwiningMap (fiberRepresentation φ σ ψ)) :
    ρ.IntertwiningMap σ :=
  (Fintype.card (littleGroup φ ψ) : ℂ)⁻¹ • sumLiftIntertwiner φ ρ σ ψ T

/-- Restricting the explicit extension recovers the given little-group map. -/
theorem restrict_extend
    (T : (fiberRepresentation φ ρ ψ).IntertwiningMap (fiberRepresentation φ σ ψ)) :
    restrictIntertwiner φ ρ σ ψ (extendIntertwiner φ ρ σ ψ T) = T := by
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change (Fintype.card (littleGroup φ ψ) : ℂ)⁻¹ • sumLift φ ρ σ ψ T (x : E) = (T x : F)
  rw [sumLift_on_weight, smul_smul]
  have hc : (Fintype.card (littleGroup φ ψ) : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  simp [hc]

/-- Every little-group intertwiner extends; this needs no single-orbit support. -/
theorem restrictIntertwiner_surjective :
    Function.Surjective (restrictIntertwiner φ ρ σ ψ) := by
  intro T
  exact ⟨extendIntertwiner φ ρ σ ψ T, restrict_extend φ ρ σ ψ T⟩

/-- Restriction is a concrete linear map on the actual intertwining spaces. -/
noncomputable def restrictLinear : ρ.IntertwiningMap σ →ₗ[ℂ]
    (fiberRepresentation φ ρ ψ).IntertwiningMap (fiberRepresentation φ σ ψ) where
  toFun := restrictIntertwiner φ ρ σ ψ
  map_add' A B := by ext x; rfl
  map_smul' c A := by ext x; rfl

/-- The finite little-group Hom equivalence, derived from explicit Fourier
projectors, actual group actions, and the averaged extension formula. -/
noncomputable def intertwinerEquiv
    (hsupport : ∀ ω : AddChar V ℂ, ω ∉ characterOrbit φ ψ →
      weightSpace (normalRepresentation φ ρ) ω = ⊥) :
    ρ.IntertwiningMap σ ≃ₗ[ℂ]
      (fiberRepresentation φ ρ ψ).IntertwiningMap (fiberRepresentation φ σ ψ) :=
  LinearEquiv.ofBijective (restrictLinear φ ρ σ ψ)
    ⟨restrictIntertwiner_injective φ ρ σ ψ hsupport,
      restrictIntertwiner_surjective φ ρ σ ψ⟩


end A32.AnalyticFourierHomEquiv
