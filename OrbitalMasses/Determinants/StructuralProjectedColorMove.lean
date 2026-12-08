-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.Determinants.StructuralProjectedSource

/-! Equal projected colors relative to one actual reference term yield the
exact permitted class-unipotent move between the two middle frames. -/
noncomputable section
namespace New.Filling
open NumberField Matrix Module
open scoped Classical
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰)

theorem a32_intrinsic_source_cocycle (c : S.Classes) (g0 g1 g2 : S.G E) :
    S.a32IntrinsicSourceCorrection c g0 g2-S.a32IntrinsicSourceCorrection c g0 g1=
      S.a32IntrinsicSourceCorrection c g1 g2 := by
  have he : S.a32NormalizedMiddleDifference g0 g2-S.a32NormalizedMiddleDifference g0 g1=
      S.a32NormalizedMiddleDifference g1 g2 := by
    simp only [a32NormalizedMiddleDifference,← smul_sub]
    congr 1
    abel
  have hm : finAdeleMatrix (S.a32NormalizedMiddleDifference g0 g2-S.a32NormalizedMiddleDifference g0 g1)=
      finAdeleMatrix (S.a32NormalizedMiddleDifference g0 g2)-finAdeleMatrix (S.a32NormalizedMiddleDifference g0 g1) := by
    apply Matrix.ext
    intro i j
    exact map_sub (algebraMap E (𝔸f E)) _ _
  simp only [a32IntrinsicSourceCorrection,← Matrix.mul_sub]
  rw [← hm,he]

theorem a32_same_projected_color_rows [S.IsAdmissible]
    {c c0 c1 c2 : S.Classes} {s0 s1 s2 : S.ResidueGL} {g0 g1 g2 : S.G E}
    (h0 : g0∈S.termsOver c s0 c0) (h1 : g1∈S.termsOver c s1 c1) (h2 : g2∈S.termsOver c s2 c2)
    {j : Fin (𝔰.ϱ+2)} (hc0 : S.HasCellRank j g0) (hc1 : S.HasCellRank j g1)
    (hc2 : S.HasCellRank j g2) (hj : j.val≤𝔰.ϱ)
    (hZ1 : S.frameProducts g1=S.frameProducts g0) (hZ2 : S.frameProducts g2=S.frameProducts g0)
    (he : S.a32ProjectedSourceColor h0 h2 hc0 hc2 hj hZ2=
      S.a32ProjectedSourceColor h0 h1 hc0 hc1 hj hZ1) :
    ∀i,(S.a32IntrinsicSourceCorrection c g1 g2) i∈S.a32IntrinsicRowLattice g1 := by
  let T := (S.a32IntrinsicRowLattice g0).comap (S.a32IntrinsicDenominator g0).subtype
  intro i
  have hi := congrFun he i
  change S.a32IntrinsicToProjected j g0 _=S.a32IntrinsicToProjected j g0 _ at hi
  have hq := hc0.a32_intrinsic_to_projected_injective S hi
  have hm := (Submodule.Quotient.eq T).mp hq
  change (S.a32IntrinsicSourceCorrection c g0 g2 i-S.a32IntrinsicSourceCorrection c g0 g1 i)
    ∈S.a32IntrinsicRowLattice g0 at hm
  have hrow := congrFun (S.a32_intrinsic_source_cocycle c g0 g1 g2) i
  change S.a32IntrinsicSourceCorrection c g0 g2 i-S.a32IntrinsicSourceCorrection c g0 g1 i=_ at hrow
  rw [hrow] at hm
  simpa only [a32IntrinsicRowLattice,hZ1] using hm

theorem a32_same_projected_color_class_move [S.IsAdmissible] [HasPrimitiveRoot5040 E]
    {c c0 c1 c2 : S.Classes} {s0 s1 s2 : S.ResidueGL} {g0 g1 g2 : S.G E}
    (h0 : g0∈S.termsOver c s0 c0) (h1 : g1∈S.termsOver c s1 c1) (h2 : g2∈S.termsOver c s2 c2)
    {j : Fin (𝔰.ϱ+2)} (hc0 : S.HasCellRank j g0) (hc1 : S.HasCellRank j g1)
    (hc2 : S.HasCellRank j g2) (hj : j.val≤𝔰.ϱ)
    (hZ1 : S.frameProducts g1=S.frameProducts g0) (hZ2 : S.frameProducts g2=S.frameProducts g0)
    (he : S.a32ProjectedSourceColor h0 h2 hc0 hc2 hj hZ2=
      S.a32ProjectedSourceColor h0 h1 hc0 hc1 hj hZ1) :
    ∃u∈S.classUnipotent₀ c,framePartX₀ (u*g2)=framePartX₀ g1 :=
  S.a32_intrinsic_rows_class_move c g1 g2 (hZ2.trans hZ1.symm)
    (S.a32_same_projected_color_rows h0 h1 h2 hc0 hc1 hc2 hj hZ1 hZ2 he)

end New.Filling
