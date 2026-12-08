-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.FourierAnalysis.AnalyticFourierOrbit

/-! Actual support restrictions on Fourier fibers of induced functions.
We use Mathlib's concrete coinduced-function model: left subgroup covariance,
right ambient group action. For finite groups this is the usual induction
model. No fiber isomorphism or dimension formula is supplied as a hypothesis.
The result identifies exactly which character restrictions can contribute. -/
namespace A32.AnalyticFourierInducedSupport
open A32.AnalyticFourierWeights
attribute [local instance] Classical.propDecidable

section Scalar
variable {H : Type*} [Group H]

/-- The actual one-dimensional representation attached to a unit-valued character. -/
noncomputable def scalarRepresentation (χ : H →* ℂˣ) : Representation ℂ H ℂ where
  toFun h := (χ h : ℂ) • LinearMap.id
  map_one' := by ext; simp
  map_mul' a b := by ext; simp [mul_comm]

end Scalar

section Semidirect
variable {V L : Type*} [AddCommGroup V] [Fintype V] [Group L]
  (φ : L →* MulAut (Multiplicative V))
  (H : Subgroup ((Multiplicative V) ⋊[φ] L)) (χ : H →* ℂˣ)

/-- Concrete equivariant functions on the semidirect product. -/
noncomputable abbrev inducedFunctions := Representation.coindV H.subtype (scalarRepresentation χ)

/-- Restriction of the actual right-translation action to the abelian normal group. -/
noncomputable abbrev normalInducedRepresentation :
    Representation ℂ (Multiplicative V) (inducedFunctions φ H χ) :=
  (Representation.coind H.subtype (scalarRepresentation χ)).comp SemidirectProduct.inl

omit [Fintype V] in
/-- Membership in a Fourier weight space is actual right covariance of functions. -/
theorem induced_weight_right (ψ : AddChar V ℂ)
    (f : weightSpace (normalInducedRepresentation φ H χ) ψ)
    (v : V) (p : (Multiplicative V) ⋊[φ] L) :
    f.val.val (p * SemidirectProduct.inl (Multiplicative.ofAdd v)) =
      ψ v * f.val.val p := by
  have h := congrArg (fun F : inducedFunctions φ H χ => F.val p) (f.property v)
  exact h

omit [Fintype V] in
/-- A nonzero value in a Fourier fiber forces the transported normal character
to agree with the inducing character on every normal-subgroup element in H. -/
theorem induced_weight_character_match (ψ : AddChar V ℂ)
    (f : weightSpace (normalInducedRepresentation φ H χ) ψ)
    (p : (Multiplicative V) ⋊[φ] L) (hp : f.val.val p ≠ 0)
    (v : V) (hv : SemidirectProduct.inl (Multiplicative.ofAdd v) ∈ H) :
    (χ ⟨SemidirectProduct.inl (Multiplicative.ofAdd v),hv⟩ : ℂ) =
      ψ ((φ p.right⁻¹ (Multiplicative.ofAdd v)).toAdd) := by
  have hleft := f.val.property
    ⟨SemidirectProduct.inl (Multiplicative.ofAdd v),hv⟩ p
  change f.val.val (SemidirectProduct.inl (Multiplicative.ofAdd v) * p) =
    (χ ⟨SemidirectProduct.inl (Multiplicative.ofAdd v),hv⟩ : ℂ) * f.val.val p at hleft
  have hright := induced_weight_right φ H χ ψ f
    ((φ p.right⁻¹ (Multiplicative.ofAdd v)).toAdd) p
  have he : SemidirectProduct.inl (Multiplicative.ofAdd v) * p =
      p * SemidirectProduct.inl (φ p.right⁻¹ (Multiplicative.ofAdd v)) := by
    ext <;> simp [map_inv, mul_comm]
  simp only [ofAdd_toAdd] at hright
  rw [he, hright] at hleft
  exact (mul_right_cancel₀ hp hleft).symm

omit [Fintype V] in
/-- Failure of one exact restricted-character equation forces the induced
Fourier-fiber function to vanish at that point. -/
theorem induced_weight_zero_of_mismatch (ψ : AddChar V ℂ)
    (f : weightSpace (normalInducedRepresentation φ H χ) ψ)
    (p : (Multiplicative V) ⋊[φ] L)
    (v : V) (hv : SemidirectProduct.inl (Multiplicative.ofAdd v) ∈ H)
    (hmismatch : (χ ⟨SemidirectProduct.inl (Multiplicative.ofAdd v),hv⟩ : ℂ) ≠
      ψ ((φ p.right⁻¹ (Multiplicative.ofAdd v)).toAdd)) : f.val.val p = 0 := by
  by_contra hp
  exact hmismatch (induced_weight_character_match φ H χ ψ f p hp v hv)

omit [Fintype V] in
/-- An inadmissible character has zero induced Fourier fiber. The input is a
concrete mismatch at every complement point, not an assumed vanishing fiber. -/
theorem induced_weightSpace_eq_bot (ψ : AddChar V ℂ)
    (hmismatch : ∀ p : (Multiplicative V) ⋊[φ] L,
      ∃ (v : V) (hv : SemidirectProduct.inl (Multiplicative.ofAdd v) ∈ H),
        (χ ⟨SemidirectProduct.inl (Multiplicative.ofAdd v),hv⟩ : ℂ) ≠
          ψ ((φ p.right⁻¹ (Multiplicative.ofAdd v)).toAdd)) :
    weightSpace (normalInducedRepresentation φ H χ) ψ = ⊥ := by
  apply le_antisymm
  · intro f hf
    change f = 0
    apply Subtype.ext
    funext p
    obtain ⟨v,hv,hm⟩ := hmismatch p
    exact induced_weight_zero_of_mismatch φ H χ ψ ⟨f,hf⟩ p v hv hm
  · exact bot_le


end Semidirect
end A32.AnalyticFourierInducedSupport
