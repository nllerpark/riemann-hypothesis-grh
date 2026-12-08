-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.IntegralGeometry.AnalyticFullNormalStep

/-! The actual semidirect full-row character χ(v,b)=λ(v)η(b).
Its multiplicativity, normal restriction, and section character are proved
from literal B-invariance. No primitive or nonzero coefficient hypothesis is
needed for this generic connector. -/
namespace A32.AnalyticFullRowCharacter
open A32.AnalyticFourierOrbit A32.AnalyticFourierIntertwiners
open A32.AnalyticInducedFourierFiber A32.AnalyticLittleGroupStep
open A32.AnalyticIntersectionStep A32.AnalyticFullNormalStep

section Construction
variable {V L : Type*} [AddCommGroup V] [Group L]
  (φ : L →* MulAut (Multiplicative V)) (B : Subgroup L)
  (ψ : AddChar V ℂ)
  (hB : ∀ b : B, transportCharacter (additiveAction φ b.val) ψ = ψ)
  (η : B →* ℂˣ)

/-- Literal full-row subgroup: unrestricted normal coordinate, complement in B. -/
def fullRowH : Subgroup ((Multiplicative V) ⋊[φ] L) :=
  B.comap (SemidirectProduct.rightHom (φ := φ))

/-- The actual right-coordinate homomorphism into the inducing complement. -/
def fullRowRight : fullRowH φ B →* B where
  toFun p := ⟨p.val.right,p.property⟩
  map_one' := rfl
  map_mul' _ _ := rfl


include hB in
/-- Character invariance under the transported action gives the exact direct
normal-coordinate invariance needed for semidirect multiplication. -/
theorem invariant_normal (b : B) (v : Multiplicative V) :
    ψ ((φ b.val v).toAdd) = ψ v.toAdd := by
  have h := congrArg (fun ω : AddChar V ℂ => ω v.toAdd) (hB b⁻¹)
  simpa [transportCharacter,additiveAction,map_inv] using h

/-- The actual complex-valued multiplicative character of the full-row subgroup. -/
def fullRowCharacterComplex : fullRowH φ B →* ℂ where
  toFun p := ψ p.val.left.toAdd * (η (fullRowRight φ B p) : ℂ)
  map_one' := by change ψ 0 * (η 1 : ℂ) = 1; simp
  map_mul' p q := by
    change ψ (p.val.left.toAdd + (φ p.val.right q.val.left).toAdd) *
      (η (fullRowRight φ B (p*q)) : ℂ) = _
    have hi : ψ ((φ p.val.right q.val.left).toAdd) = ψ q.val.left.toAdd :=
      invariant_normal φ B ψ hB ⟨p.val.right,p.property⟩ q.val.left
    rw [ψ.map_add_eq_mul,hi]
    rw [(fullRowRight φ B).map_mul,η.map_mul,Units.val_mul]
    ring

/-- The units-valued actual character used by coinduction, with its original
complex values retained by the canonical lift from a group homomorphism. -/
def fullRowCharacter : fullRowH φ B →* ℂˣ :=
  (fullRowCharacterComplex φ B ψ hB η).toHomUnits

/-- Explicit value formula for the actual units-valued character. -/
theorem fullRowCharacter_apply (p : fullRowH φ B) :
    (fullRowCharacter φ B ψ hB η p : ℂ) =
      ψ p.val.left.toAdd * (η (fullRowRight φ B p) : ℂ) := rfl

/-- Every normal-row element actually lies in the full-row subgroup. -/
theorem fullRow_contains_normal (v : V) :
    SemidirectProduct.inl (Multiplicative.ofAdd v) ∈ fullRowH φ B := B.one_mem

/-- Exact normal restriction of the constructed inducing character. -/
theorem fullRow_normal_character :
    ExtendsNormal φ (fullRowH φ B) (fullRowCharacter φ B ψ hB η) ψ := by
  intro v hv
  rw [fullRowCharacter_apply]
  change ψ v * (η 1 : ℂ) = ψ v
  simp

end Construction

section Reduction
variable {V L : Type*} [AddCommGroup V] [Fintype V] [Group L] [Fintype L]
  (φ : L →* MulAut (Multiplicative V)) (B : Subgroup L)
  (ψ : AddChar V ℂ)
  (hB : ∀ b : B, transportCharacter (additiveAction φ b.val) ψ = ψ)
  (η : B →* ℂˣ)

/-- Actual full-row character construction composed with the proved Fourier
left step; all splitting and extension-transitivity obligations are discharged. -/
noncomputable def fullRowEndEquiv :
    (fullInducedRepresentation φ (fullRowH φ B) (fullRowCharacter φ B ψ hB η)).IntertwiningMap
      (fullInducedRepresentation φ (fullRowH φ B) (fullRowCharacter φ B ψ hB η)) ≃ₗ[ℂ]
    (nextRepresentation φ (fullRowH φ B) (fullRowCharacter φ B ψ hB η) ψ).IntertwiningMap
      (nextRepresentation φ (fullRowH φ B) (fullRowCharacter φ B ψ hB η) ψ) :=
  fullNormalOneStepEndEquiv φ (fullRowH φ B) (fullRowCharacter φ B ψ hB η)
    (fullRow_contains_normal φ B) ψ (fullRow_normal_character φ B ψ hB η)

end Reduction
end A32.AnalyticFullRowCharacter
