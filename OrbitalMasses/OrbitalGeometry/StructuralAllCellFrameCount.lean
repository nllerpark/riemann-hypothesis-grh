-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.Determinants.StructuralUnifiedFixedGram
import OrbitalMasses.OrbitalGeometry.StructuralCellGramImage

/-! Actual all-cell, all-Gram frame count. The cell-rank multiplicity remains
visible before its scalar absorption. No nonsingularity or detZ premise is
present. The near-term source condition supplies the actual cell ranks. -/
noncomputable section
namespace New.Filling
open NumberField Matrix Module ENNReal
open scoped Classical
variable {E : Type} [Field E] [CMType E] [HasPrimitiveRoot5040 E]
  {𝔰 : Shape} (S : Filling E 𝔰) [S.IsAdmissible]

theorem a32_all_cell_frame_count_raw {r l : ℕ}
    (c : S.Classes) (t : S.reducedImage besselS) (A : Set (S.Classes × S.G E))
    (hnear : ∀p∈A,S.IsNearTermAt c t p)
    {y : Matrix 𝔰.κ (Fin r) E} (hy : HasLeftInv y) (a : GL (Fin r) (𝔸f E)) (hr : r+l=𝔰.k)
    (hL : ∀p∈A,colLattice (Ô E) (finAdeleMatrix y*a.val)≤S.termLattice c p.1 p.2)
    (hdisc : discriminant r (colLattice (Ô E) (finAdeleMatrix y*a.val))≤S.discriminantBound) :
    A.encard≤ENNReal.ofReal (((𝔰.n+1:ℕ):ℝ)*S.b^(148*𝔰.n^3*Core.numInfPlaces E)*
      S.b^((406*l+710)*𝔰.n^4*Core.numInfPlaces E)) := by
  let color (p : A) := (S.cellRank p.val.2,S.frameProducts p.val.2)
  have hcolors := S.a32_cell_gram_image_count (fun p hp=>(hnear p hp).1.1.1)
    (fun p hp=>by obtain ⟨s,hs,_⟩ := (hnear p hp).2;exact ⟨s,hs⟩)
  have hcount : A.encard≤ENNReal.ofReal (((𝔰.n+1:ℕ):ℝ)*S.b^(148*𝔰.n^3*Core.numInfPlaces E))*
      ENNReal.ofReal (S.b^((406*l+710)*𝔰.n^4*Core.numInfPlaces E)) := by
    rw [← ENNReal.tsum_set_one]
    refine tsum_le_of_encard_range_le
      (R:=fun p q=>(S.cellRank p.2,S.frameProducts p.2)=(S.cellRank q.2,S.frameProducts q.2))
      (w:=fun _=>1) (x:=ENNReal.ofReal (S.b^((406*l+710)*𝔰.n^4*Core.numInfPlaces E)))
      color hcolors (fun _ _ h=>h) ?_
    intro C hC p0 hp0 he
    rw [ENNReal.tsum_set_one]
    have hc (p : S.Classes × S.G E) (hp : p∈C) : S.HasCellRank (S.cellRank p0.2) p.2 := by
      have heq := congrArg Prod.fst (he p hp p0 hp0)
      change S.cellRank p.2=S.cellRank p0.2 at heq
      rw [← heq]
      obtain ⟨j,hj⟩ := (hnear p (hC hp)).1.2
      exact hj.hasCellRank_cellRank
    exact S.a32_unified_fixed_cell_gram_bound c t C (fun p hp=>hnear p (hC hp)) hc
      hy a hr (fun p hp=>hL p (hC hp)) hdisc p0 hp0
      (fun p hp=>congrArg Prod.snd (he p hp p0 hp0))
  exact hcount.trans_eq (ENNReal.ofReal_mul (by positivity [S.b_pos])).symm

end New.Filling
