-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.IntegralGeometry.AnalyticIntersectionStep

/-! Complete left-step specialization when the entire normal row lies in H.
Splitting and extension-set transitivity are derived from literal subgroup
containment; even the distinguished Fourier character can be constructed
from the original inducing character rather than supplied as a hypothesis. -/
namespace A32.AnalyticFullNormalStep
open A32.AnalyticFourierOrbit A32.AnalyticFourierIntertwiners
open A32.AnalyticInducedFourierFiber A32.AnalyticLittleGroupStep
open A32.AnalyticIntersectionStep

section Normal
variable {V L : Type*} [AddCommGroup V] [Group L]
  (φ : L →* MulAut (Multiplicative V))
  (H : Subgroup ((Multiplicative V) ⋊[φ] L)) (χ : H →* ℂˣ)
  (hN : ∀ v : V, SemidirectProduct.inl (Multiplicative.ofAdd v) ∈ H)
include hN

/-- Full normal-row containment implies actual subgroup splitting. -/
theorem split_of_full_normal : SplitCondition φ H := by
  intro h
  have hn : SemidirectProduct.inl h.val.left ∈ H := hN h.val.left.toAdd
  have hm := H.mul_mem (H.inv_mem hn) h.property
  have he : (SemidirectProduct.inl h.val.left)⁻¹*h.val =
      SemidirectProduct.inr h.val.right := by
    calc
      _ = (SemidirectProduct.inl h.val.left)⁻¹ *
          (SemidirectProduct.inl h.val.left * SemidirectProduct.inr h.val.right) :=
        congrArg (fun z => (SemidirectProduct.inl h.val.left)⁻¹*z)
          (SemidirectProduct.inl_left_mul_inr_right h.val).symm
      _ = _ := inv_mul_cancel_left _ _
  exact he ▸ hm

/-- On the full normal row, an extending character is unique pointwise. -/
theorem extension_unique (ψ ω : AddChar V ℂ)
    (hψ : ExtendsNormal φ H χ ψ) (hω : ExtendsNormal φ H χ ω) : ω = ψ := by
  ext v
  exact (hω v (hN v)).symm.trans (hψ v (hN v))

/-- The extension orbit is a singleton, hence actual transitivity is automatic. -/
theorem extensions_transitive (ψ : AddChar V ℂ) (hψ : ExtendsNormal φ H χ ψ) :
    ∀ ω : AddChar V ℂ, ExtendsNormal φ H χ ω →
      ∃ b : inducingComplement φ H, transportCharacter (additiveAction φ b.val) ψ = ω := by
  intro ω hω
  refine ⟨1,?_⟩
  rw [extension_unique φ H χ hN ψ ω hψ hω]
  exact character_one φ ψ


/-- Literal inclusion of the entire normal group into the original subgroup. -/
def normalToH : Multiplicative V →* H where
  toFun n := ⟨SemidirectProduct.inl n,hN n.toAdd⟩
  map_one' := rfl
  map_mul' x y := by apply Subtype.ext; exact map_mul SemidirectProduct.inl x y

end Normal

section Reduction
variable {V L : Type*} [AddCommGroup V] [Fintype V] [Group L] [Fintype L]
  (φ : L →* MulAut (Multiplicative V))
  (H : Subgroup ((Multiplicative V) ⋊[φ] L)) (χ : H →* ℂˣ)
  (hN : ∀ v : V, SemidirectProduct.inl (Multiplicative.ofAdd v) ∈ H)
include hN

/-- Full left step for a displayed actual normal character: neither splitting
nor extension transitivity is an unproved input. -/
noncomputable def fullNormalOneStepEndEquiv (ψ : AddChar V ℂ)
    (hψ : ExtendsNormal φ H χ ψ) :
    (fullInducedRepresentation φ H χ).IntertwiningMap (fullInducedRepresentation φ H χ) ≃ₗ[ℂ]
    (nextRepresentation φ H χ ψ).IntertwiningMap (nextRepresentation φ H χ ψ) :=
  canonicalOneStepEndEquiv φ H χ ψ (split_of_full_normal φ H hN) hψ
    (extensions_transitive φ H χ hN ψ hψ)


end Reduction
end A32.AnalyticFullNormalStep
