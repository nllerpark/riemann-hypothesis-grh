-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.OrbitalGeometry.StructuralProperFrameCount
import OrbitalMasses.Determinants.IntrinsicFixedGramBudget
import OrbitalMasses.Determinants.WeightedAllCorankFixedGram

/-! Uniform actual frame counts at one cell and Gram. Proper cells use the
intrinsic row-module proof; the top cell reuses the completed residual-vector
count. Neither arithmetic mechanism is hidden behind an assumed count. -/
noncomputable section
namespace New.Filling
open NumberField Matrix Module ENNReal
open scoped Classical
variable {E : Type} [Field E] [CMType E] [HasPrimitiveRoot5040 E]
  {𝔰 : Shape} (S : Filling E 𝔰) [S.IsAdmissible]

theorem a32_proper_fixed_gram_bound {r l : ℕ}
    (c : S.Classes) (t : S.reducedImage besselS) (A : Set (S.Classes × S.G E))
    (hnear : ∀p∈A,S.IsNearTermAt c t p)
    {j : Fin (𝔰.ϱ+2)} (hj : j.val≤𝔰.ϱ) (hcell : ∀p∈A,S.HasCellRank j p.2)
    {y : Matrix 𝔰.κ (Fin r) E} (hy : HasLeftInv y) (a : GL (Fin r) (𝔸f E)) (hr : r+l=𝔰.k)
    (hL : ∀p∈A,colLattice (Ô E) (finAdeleMatrix y*a.val)≤S.termLattice c p.1 p.2)
    (hdisc : discriminant r (colLattice (Ô E) (finAdeleMatrix y*a.val))≤S.discriminantBound)
    (p0 : S.Classes × S.G E) (hp0 : p0∈A)
    (hZ : ∀p∈A,S.frameProducts p.2=S.frameProducts p0.2) :
    A.encard≤ENNReal.ofReal (S.b^((194*l+710)*𝔰.n^4*Core.numInfPlaces E)) := by
  let d' : (𝔸f E)ˣ := Units.map (algebraMap E (𝔸f E)).toMonoidHom
    (Units.mk0 (S.frameModulus j (S.frameProducts p0.2))
      (frameModulus_ne_zero (hcell p0 hp0).leadingMinor_ne_zero))
  have hh := S.a32_proper_fixed_gram_count c t A hnear hj hcell hy a (by omega) hL p0 hp0 hZ d' rfl
  have he : 𝔰.k-r=l := by omega
  have hpos : 0≤discriminant r (colLattice (Ô E) (finAdeleMatrix y*a.val)) :=
    (show IsLatticeOfRank r (colLattice (Ô E) (finAdeleMatrix y*a.val)) from ⟨y,a,hy,rfl⟩).discriminant_pos.le
  refine hh.trans (ENNReal.ofReal_le_ofReal ?_)
  change S.b^(366*𝔰.n^4*Core.numInfPlaces E)*
    (genIndex (((S.M:E)^j.val*leadingMinor (S.frameProducts p0.2) j:E):𝔸f E)^(𝔰.k-r)*
      discriminant r (colLattice (Ô E) (finAdeleMatrix y*a.val))^(2*j.val)*
      genIndex (S.frameModulus j (S.frameProducts p0.2):𝔸f E)^(𝔰.ϱ*𝔰.n))≤_
  rw [he,← mul_assoc]
  exact S.a32_intrinsic_fixed_gram_shared_budget (hnear p0 hp0).1.1.1 hj l hpos hdisc

theorem a32_unified_fixed_cell_gram_bound {r l : ℕ}
    (c : S.Classes) (t : S.reducedImage besselS) (A : Set (S.Classes × S.G E))
    (hnear : ∀p∈A,S.IsNearTermAt c t p)
    {j : Fin (𝔰.ϱ+2)} (hcell : ∀p∈A,S.HasCellRank j p.2)
    {y : Matrix 𝔰.κ (Fin r) E} (hy : HasLeftInv y) (a : GL (Fin r) (𝔸f E)) (hr : r+l=𝔰.k)
    (hL : ∀p∈A,colLattice (Ô E) (finAdeleMatrix y*a.val)≤S.termLattice c p.1 p.2)
    (hdisc : discriminant r (colLattice (Ô E) (finAdeleMatrix y*a.val))≤S.discriminantBound)
    (p0 : S.Classes × S.G E) (hp0 : p0∈A)
    (hZ : ∀p∈A,S.frameProducts p.2=S.frameProducts p0.2) :
    A.encard≤ENNReal.ofReal (S.b^((406*l+710)*𝔰.n^4*Core.numInfPlaces E)) := by
  by_cases hj : j.val≤𝔰.ϱ
  · exact (S.a32_proper_fixed_gram_bound c t A hnear hj hcell hy a hr hL hdisc p0 hp0 hZ).trans
      (ENNReal.ofReal_le_ofReal (pow_le_pow_right₀ S.one_le_b (by gcongr;omega)))
  · have hd : S.termDisc p0.2≠0 :=
      (hcell p0 hp0).lt_iff_termDisc_ne_zero.mp (Nat.lt_of_not_ge hj)
    exact (S.a32_fixed_gram_all_corank_count c t A hnear hy a hr hL hdisc p0 hp0 hd hZ).trans
      (ENNReal.ofReal_le_ofReal (pow_le_pow_right₀ S.one_le_b (by gcongr;omega)))

end New.Filling
