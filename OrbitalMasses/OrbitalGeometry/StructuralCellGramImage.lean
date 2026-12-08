-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.OrbitalGeometry.StructuralProperFrameCount

/-! Simultaneous cell and Gram coloring. A common cell rank is not inferred
from equality of Gram matrices. Its finite multiplicity is kept explicitly. -/
noncomputable section
namespace New.Filling
open NumberField Matrix Module ENNReal
open scoped Classical
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰) [S.IsAdmissible]

theorem a32_cell_gram_image_count {c : S.Classes} {A : Set (S.Classes × S.G E)}
    (hnear : ∀p∈A,S.IsNear p.2)
    (hover : ∀p∈A,∃s,p.2∈S.termsOver c s p.1) :
    (Set.range fun p : A=>(S.cellRank p.val.2,S.frameProducts p.val.2)).encard≤
      ENNReal.ofReal ((𝔰.n+1:ℕ)*S.b^(148*𝔰.n^3*Core.numInfPlaces E)) := by
  have hg := S.a32_near_gram_image_count hnear hover
  let C := (fun p : S.Classes × S.G E=>S.frameProducts p.2) '' A
  have hsub : (Set.range fun p : A=>(S.cellRank p.val.2,S.frameProducts p.val.2))⊆
      (Set.univ:Set (Fin (𝔰.ϱ+2)))×ˢC := by
    rintro _ ⟨p,rfl⟩
    exact ⟨Set.mem_univ _,p.val,p.property,rfl⟩
  have hh := ENat.toENNReal_mono (Set.encard_mono hsub)
  rw [Set.encard_prod,ENat.toENNReal_mul,Set.encard_univ,ENat.card_eq_coe_fintype_card,
    Fintype.card_fin,ENat.toENNReal_coe] at hh
  change _≤((𝔰.n+1:ℕ):ℝ≥0∞)*C.encard at hh
  refine hh.trans ?_
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast]
  gcongr

end New.Filling
