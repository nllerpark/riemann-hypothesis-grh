-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.Determinants.WeightedResidualFiberCount
import OrbitalMasses.Determinants.WeightedAllCorankBudget
import OrbitalMasses.Determinants.StructuralResidualPacking

/-! Actual all-corank fixed-Gram count. The residual-image hypothesis is
fully discharged by source-specific archimedean packing. -/
noncomputable section
namespace New.Filling
open NumberField Matrix Module ENNReal
open scoped Classical
variable {E : Type} [Field E] [CMType E] [HasPrimitiveRoot5040 E]
  {𝔰 : Shape} (S : Filling E 𝔰) [S.IsAdmissible]

 theorem a32_fixed_gram_all_corank_count {r l : ℕ}
    (c : S.Classes) (t : S.reducedImage besselS) (A : Set (S.Classes × S.G E))
    (hnear : ∀ p∈A, S.IsNearTermAt c t p)
    {y : Matrix 𝔰.κ (Fin r) E} (hy : HasLeftInv y) (a : GL (Fin r) (𝔸f E))
    (hr : r+l=𝔰.k)
    (hL : ∀ p∈A, colLattice (Ô E) (finAdeleMatrix y*a.val) ≤ S.termLattice c p.1 p.2)
    (hdisc : discriminant r (colLattice (Ô E) (finAdeleMatrix y*a.val))≤S.discriminantBound)
    (p0 : S.Classes × S.G E) (hp0 : p0∈A) (hd0 : S.termDisc p0.2≠0)
    (hZ : ∀ p∈A, S.frameProducts p.2=S.frameProducts p0.2) :
    A.encard ≤ ENNReal.ofReal (S.b^((406*l+344)*𝔰.n^4*Core.numInfPlaces E)) := by
  let d : (𝔸f E)ˣ := Units.map (algebraMap E (𝔸f E)).toMonoidHom
    (Units.mk0 ((S.M:E)*(S.frameProducts p0.2).det) (S.a32_correction_modulus_ne_zero hd0))
  let d' : (𝔸f E)ˣ := Units.map (algebraMap E (𝔸f E)).toMonoidHom
    (Units.mk0 (S.frameModulus ⊤ (S.frameProducts p0.2))
      (frameModulus_ne_zero (S.hasCellRank_last hd0).leadingMinor_ne_zero))
  have hres := S.a32_near_residual_image_count hy hr
    (fun p hp=>(hnear p hp).1.1.1)
    (fun p hp=>by obtain ⟨s,hs,_⟩ := (hnear p hp).2;exact ⟨s,hs⟩) hL
  have hh := S.a32_fixed_gram_residual_count c t A hnear hy a (by omega) hL p0 hd0 hZ d d' rfl rfl hres
  rw [← ENNReal.ofReal_mul (by positivity [S.b_pos])] at hh
  have he : 𝔰.k-r=l := by omega
  have hpos : 0≤discriminant r (colLattice (Ô E) (finAdeleMatrix y*a.val)) :=
    (show IsLatticeOfRank r (colLattice (Ô E) (finAdeleMatrix y*a.val)) from ⟨y,a,hy,rfl⟩).discriminant_pos.le
  refine hh.trans (ENNReal.ofReal_le_ofReal ?_)
  change S.b^((148*𝔰.n^2+60*𝔰.n+4)*Core.numInfPlaces E*l)*
    ((genIndex (((S.M:E)*(S.frameProducts p0.2).det : E) : 𝔸f E)^(𝔰.k-r)*
    discriminant r (colLattice (Ô E) (finAdeleMatrix y*a.val))^2)^𝔰.ϱ*
    genIndex (S.frameModulus ⊤ (S.frameProducts p0.2) : 𝔸f E)^(𝔰.ϱ*𝔰.n))≤_
  rw [he,← mul_assoc]
  exact S.a32_all_corank_fixed_gram_budget (hnear p0 hp0).1.1.1 l hpos hdisc

end New.Filling
