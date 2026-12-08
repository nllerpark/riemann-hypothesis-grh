-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.IntegralGeometry.AnalyticCoinductionTransport

/-! Canonical subgroup form of the proved little-group output.
The intersection initially lives inside the inducing complement B; this
module explicitly moves it inside the little group K without changing the
character or actual coinduced representation. -/
namespace A32.AnalyticIntersectionStep
open A32.AnalyticFourierInducedSupport A32.AnalyticFourierIntertwiners
open A32.AnalyticFourierOrbit A32.AnalyticInductionRestriction
open A32.AnalyticInducedFourierFiber A32.AnalyticLittleGroupStep
open A32.AnalyticCoinductionTransport

section Intersection
variable {G : Type*} [Group G] (B K : Subgroup G)

/-- The same actual intersection, with its two subgroup inclusions exchanged. -/
def intersectionSwap : intersection K B ≃* intersection B K where
  toFun j := ⟨⟨j.val.val,j.property⟩,j.val.property⟩
  invFun j := ⟨⟨j.val.val,j.property⟩,j.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- The exact inherited character on the intersection viewed as a subgroup of K. -/
def intersectionCharacter (η : B →* ℂˣ) : intersection K B →* ℂˣ :=
  η.comp (intersectionToK K B)

/-- Identity reindexing identifies the two actual covariance models. -/
noncomputable def intersectionCoindFunctionEquiv (η : B →* ℂˣ) :
    Representation.coindV (intersectionToK B K)
      (scalarRepresentation (η.comp (intersection B K).subtype)) ≃ₗ[ℂ]
    Representation.coindV (intersection K B).subtype
      (scalarRepresentation (intersectionCharacter B K η)) :=
  coindFunctionEquiv (intersectionSwap B K) (MulEquiv.refl K)
    (intersection K B).subtype (intersectionToK B K) (fun _ => rfl)
    (η.comp (intersection B K).subtype)


/-- Exact endomorphism transport to the canonical actual intersection subgroup. -/
noncomputable def intersectionCoindEndEquiv (η : B →* ℂˣ) :
    (Representation.coind (intersectionToK B K)
      (scalarRepresentation (η.comp (intersection B K).subtype))).IntertwiningMap
      (Representation.coind (intersectionToK B K)
        (scalarRepresentation (η.comp (intersection B K).subtype))) ≃ₗ[ℂ]
    (Representation.coind (intersection K B).subtype
      (scalarRepresentation (intersectionCharacter B K η))).IntertwiningMap
      (Representation.coind (intersection K B).subtype
        (scalarRepresentation (intersectionCharacter B K η))) :=
  coindEndEquiv (intersectionSwap B K) (MulEquiv.refl K)
    (intersection K B).subtype (intersectionToK B K) (fun _ => rfl)
    (η.comp (intersection B K).subtype)

end Intersection

section Step
variable {V L : Type*} [AddCommGroup V] [Fintype V] [Group L] [Fintype L]
  (φ : L →* MulAut (Multiplicative V))
  (H : Subgroup ((Multiplicative V) ⋊[φ] L)) (χ : H →* ℂˣ) (ψ : AddChar V ℂ)

/-- The concrete next inducing subgroup actually inside the little group. -/
abbrev nextSubgroup : Subgroup (littleGroup φ ψ) :=
  intersection (littleGroup φ ψ) (inducingComplement φ H)

/-- The concrete next character, with all inherited inclusions retained. -/
def nextCharacter : nextSubgroup φ H ψ →* ℂˣ :=
  intersectionCharacter (inducingComplement φ H) (littleGroup φ ψ)
    (complementCharacter φ H χ)

/-- The canonical next representation, ready for another actual group transport. -/
noncomputable abbrev nextRepresentation :=
  Representation.coind (nextSubgroup φ H ψ).subtype
    (scalarRepresentation (nextCharacter φ H χ ψ))

/-- One full finite step ending in a literal subgroup-induced model, without
an assumed identification of the differently nested intersection subtypes. -/
noncomputable def canonicalOneStepEndEquiv
    (hS : SplitCondition φ H) (hψ : ExtendsNormal φ H χ ψ)
    (htrans : ∀ ω : AddChar V ℂ, ExtendsNormal φ H χ ω →
      ∃ b : inducingComplement φ H, transportCharacter (additiveAction φ b.val) ψ = ω) :
    (fullInducedRepresentation φ H χ).IntertwiningMap (fullInducedRepresentation φ H χ) ≃ₗ[ℂ]
    (nextRepresentation φ H χ ψ).IntertwiningMap (nextRepresentation φ H χ ψ) :=
  (oneStepEndEquiv φ H χ ψ hS hψ htrans).trans
    (intersectionCoindEndEquiv (inducingComplement φ H) (littleGroup φ ψ)
      (complementCharacter φ H χ))

end Step
end A32.AnalyticIntersectionStep
