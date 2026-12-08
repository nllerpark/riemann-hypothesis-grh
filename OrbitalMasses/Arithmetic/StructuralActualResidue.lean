-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import New.Spanning.Unfolding.Climbing
import OrbitalMasses.Arithmetic.StructuralQuotientCharacter
import OrbitalMasses.Arithmetic.StructuralResidueCharacter

/-! Actual A31 residue characters obtained from the recovered self-duality and
CRT theorems. No arithmetic mass or weighted-fixer estimate is used. -/
noncomputable section
namespace New.Filling
open NumberField
open scoped Classical

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰)

abbrev A32ResidueIndex := (Σ i : Fin 2, S.chosenPlaces i) × Bool
abbrev A32ResidueRing := ∀ x : S.A32ResidueIndex, ResField (x.1.snd : FinPlace E)

def a32ResidueMap : Ô E →+* S.A32ResidueRing := RingHom.pi fun x => S.reduceAboveM x

theorem a32ResidueMap_surjective : Function.Surjective S.a32ResidueMap := by
  intro a
  obtain ⟨r,hr⟩ := S.exists_reduceAboveM_eq a
  exact ⟨r, funext hr⟩

theorem a32ResidueMap_kernel (r : Ô E) :
    S.a32ResidueMap r=0 ↔ S.ideleM⁻¹.val * (r : 𝔸f E) ∈ Ô E := by
  rw [funext_iff]
  exact (S.inv_ideleM_smul_mem_iff r).symm

/-- A primitive additive character of the ENTIRE actual residue product, with
its exact pullback to the original finite-adelic character. -/
theorem exists_a32PrimitiveResidueCharacter :
    ∃ Ψ : AddChar S.A32ResidueRing ℂ, Ψ.IsPrimitive ∧
      ∀ r : Ô E, Ψ (S.a32ResidueMap r) =
        S.selfDualChar (S.ideleM⁻¹.val * (r : 𝔸f E)) := by
  exact A32.StructuralQuotient.exists_primitive_residue_character (Ô E) S.ideleM
    S.selfDualChar S.a32ResidueMap S.a32ResidueMap_surjective
    S.forall_selfDualChar_mul_eq_one_iff S.a32ResidueMap_kernel

/-- Every actual place/Boolean phase is primitive; this is derived from the
adelic self-duality theorem, not added as a separate genericity assumption. -/
theorem exists_a32PrimitiveSiteCharacters :
    ∃ Ψ : AddChar S.A32ResidueRing ℂ,
      (∀ x : S.A32ResidueIndex, (A32.StructuralResidue.coordinateChar Ψ x).IsPrimitive) ∧
      ∀ r : Ô E, Ψ (S.a32ResidueMap r) =
        S.selfDualChar (S.ideleM⁻¹.val * (r : 𝔸f E)) := by
  obtain ⟨Ψ,hΨ,hpull⟩ := S.exists_a32PrimitiveResidueCharacter
  exact ⟨Ψ, fun x => A32.StructuralResidue.primitive_coordinate Ψ hΨ x, hpull⟩

end New.Filling
