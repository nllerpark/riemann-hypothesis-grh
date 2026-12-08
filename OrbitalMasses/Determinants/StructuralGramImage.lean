-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.IntegralGeometry.StructuralShearChartPacking

/-! The realized Gram image of arbitrary actual near integral terms is small.
No frame injectivity, fixed-lattice count or lattice inventory is assumed. -/
noncomputable section
namespace New.Filling
open NumberField Matrix Module Fintype ENNReal
open scoped Classical BigOperators
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰)

theorem a32_near_gram_image_count [S.IsAdmissible]
    {c : S.Classes} {B : Set (S.Classes × S.G E)}
    (hnear : ∀ p ∈ B, S.IsNear p.2)
    (hover : ∀ p ∈ B, ∃ s, p.2 ∈ S.termsOver c s p.1) :
    ((fun p : S.Classes × S.G E => S.frameProducts p.2) '' B).encard ≤
      ENNReal.ofReal (S.b^(148*𝔰.n^3*Core.numInfPlaces E)) := by
  classical
  let F := fun p : S.Classes × S.G E => S.frameProducts p.2
  let C : Set (S.Classes × S.G E) :=
    {p | ∃ z : F '' B, p = Classical.choose z.property}
  have hC : C ⊆ B := by
    rintro p ⟨z,rfl⟩
    exact (Classical.choose_spec z.property).1
  have hinj : Set.InjOn F C := by
    rintro p ⟨z,rfl⟩ q ⟨w,rfl⟩ he
    have hz := (Classical.choose_spec z.property).2
    have hw := (Classical.choose_spec w.property).2
    have hzw : z = w := Subtype.ext (hz.symm.trans (he.trans hw))
    subst w
    rfl
  have himage : F '' C = F '' B := by
    apply Set.Subset.antisymm (Set.image_mono hC)
    intro z hz
    refine ⟨Classical.choose hz, ⟨⟨z,hz⟩,rfl⟩,?_⟩
    exact (Classical.choose_spec hz).2
  rw [← himage, hinj.encard_image]
  exact S.a32_gram_injective_near_count (fun p hp => hnear p (hC hp))
    (fun p hp => hover p (hC hp)) hinj

end New.Filling
