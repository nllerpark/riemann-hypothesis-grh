-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.Arithmetic.StructuralActualResidue
import New.Spanning.MainTerm.FillingLevel

/-! The exact star/inverse sign in the actual residue phase. -/
noncomputable section
namespace New.Filling
open NumberField
open scoped Classical
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰)

def a32SwapResidue (a : S.A32ResidueRing) : S.A32ResidueRing :=
  fun x => a (x.1, !x.2)

theorem a32ResidueMap_star (r : Ô E) :
    S.a32ResidueMap (star r) = S.a32SwapResidue (S.a32ResidueMap r) := by
  ext x
  obtain ⟨p,b⟩ := x
  cases b <;> simp [a32ResidueMap, a32SwapResidue, reduceAboveM, starRingEnd_apply]

theorem a32SelfDualChar_star (x : 𝔸f E) :
    S.selfDualChar (star x) = (S.selfDualChar x)⁻¹ := by
  have hneg : ψf E ((-S.deltaE.val⁻¹ : E) * star x) =
      ψf E (-((-S.deltaE.val⁻¹ : E) * x)) := by
    rw [← ψf_star, star_mul', star_star, S.star_neg_inv_deltaE, neg_mul]
  change (ψf E ((-S.deltaE.val⁻¹ : E) * star x) : ℂ) =
    (ψf E ((-S.deltaE.val⁻¹ : E) * x) : ℂ)⁻¹
  rw [hneg, AddChar.map_neg_eq_inv]
  simp

/-- The Boolean swap introduces exactly inversion, with no field automorphism
or factor two in the actual character. -/
theorem a32ResidueCharacter_swap (Ψ : AddChar S.A32ResidueRing ℂ)
    (hpull : ∀ r : Ô E, Ψ (S.a32ResidueMap r) =
      S.selfDualChar (S.ideleM⁻¹.val * (r : 𝔸f E))) (a : S.A32ResidueRing) :
    Ψ (S.a32SwapResidue a) = (Ψ a)⁻¹ := by
  obtain ⟨r,rfl⟩ := S.a32ResidueMap_surjective a
  rw [← S.a32ResidueMap_star, hpull, hpull]
  have hM : star S.ideleM⁻¹.val = S.ideleM⁻¹.val := by simp [ideleM]
  simpa [star_mul', hM] using S.a32SelfDualChar_star (S.ideleM⁻¹.val * (r : 𝔸f E))

end New.Filling
