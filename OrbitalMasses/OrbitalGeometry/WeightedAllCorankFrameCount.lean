-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.Determinants.WeightedAllCorankFixedGram
import OrbitalMasses.Determinants.StructuralGramImage

/-! Actual independent nonsingular frame count in every common-lattice corank.
Residual-vector packing replaces scalar phase coloring, while the finite dual
correction quotient and source isotropic reconstruction remain exact. -/
noncomputable section
namespace New.Filling
open NumberField Matrix Module ENNReal
open scoped Classical
variable {E : Type} [Field E] [CMType E] [HasPrimitiveRoot5040 E]
  {𝔰 : Shape} (S : Filling E 𝔰) [S.IsAdmissible]

 theorem a32_all_corank_frame_count {r l : ℕ}
    (c : S.Classes) (t : S.reducedImage besselS) (A : Set (S.Classes × S.G E))
    (hnear : ∀ p∈A, S.IsNearTermAt c t p)
    {y : Matrix 𝔰.κ (Fin r) E} (hy : HasLeftInv y) (a : GL (Fin r) (𝔸f E))
    (hr : r+l=𝔰.k)
    (hL : ∀ p∈A, colLattice (Ô E) (finAdeleMatrix y*a.val) ≤ S.termLattice c p.1 p.2)
    (hdisc : discriminant r (colLattice (Ô E) (finAdeleMatrix y*a.val))≤S.discriminantBound)
    (hδ : ∀ p∈A, S.termDisc p.2≠0) :
    A.encard ≤ ENNReal.ofReal (S.b^((406*l+492)*𝔰.n^4*Core.numInfPlaces E)) := by
  let color (p : A) := S.frameProducts p.val.2
  have himage := S.a32_near_gram_image_count (fun p hp=>(hnear p hp).1.1.1)
    (fun p hp=>by obtain ⟨s,hs,_⟩ := (hnear p hp).2;exact ⟨s,hs⟩)
  have hsub : Set.range color⊆(fun p : S.Classes × S.G E=>S.frameProducts p.2) '' A := by
    rintro _ ⟨p,rfl⟩
    exact ⟨p.val,p.property,rfl⟩
  have hcolors : (Set.range color).encard ≤ ENNReal.ofReal (S.b^(148*𝔰.n^3*Core.numInfPlaces E)) :=
    (ENat.toENNReal_mono (Set.encard_mono hsub)).trans himage
  have hcount : A.encard ≤ ENNReal.ofReal (S.b^(148*𝔰.n^3*Core.numInfPlaces E))*
      ENNReal.ofReal (S.b^((406*l+344)*𝔰.n^4*Core.numInfPlaces E)) := by
    rw [← ENNReal.tsum_set_one]
    refine tsum_le_of_encard_range_le (R:=fun p q=>S.frameProducts p.2=S.frameProducts q.2)
      (w:=fun _=>1) (x:=ENNReal.ofReal (S.b^((406*l+344)*𝔰.n^4*Core.numInfPlaces E)))
      color hcolors (fun _ _ h=>h) ?_
    intro B hB p0 hp0 hZ
    rw [ENNReal.tsum_set_one]
    exact S.a32_fixed_gram_all_corank_count c t B (fun p hp=>hnear p (hB hp))
      hy a hr (fun p hp=>hL p (hB hp)) hdisc p0 hp0 (hδ p0 (hB hp0))
      (fun p hp=>hZ p hp p0 hp0)
  refine hcount.trans ?_
  rw [← ENNReal.ofReal_mul (by positivity [S.b_pos])]
  exact ENNReal.ofReal_le_ofReal (S.a32_all_corank_gram_budget l)

 theorem a32_nonsingular_common_all_corank_near_count {r l : ℕ}
    (c : S.Classes) (t : S.reducedImage besselS)
    (L : Submodule (Ô E) (𝔰.κ→𝔸f E)) (hL : IsLatticeOfRank r L)
    (hr : r+l=𝔰.k) (hdisc : discriminant r L≤S.discriminantBound) :
    {p : S.Classes × S.G E | S.IsNearTermAt c t p ∧ S.termDisc p.2≠0 ∧
      L≤S.termLattice c p.1 p.2}.encard ≤
        ENNReal.ofReal (S.b^((406*l+492)*𝔰.n^4*Core.numInfPlaces E)) := by
  obtain ⟨y,a,hy,rfl⟩ := hL
  exact S.a32_all_corank_frame_count c t _ (fun _ hp=>hp.1) hy a hr
    (fun _ hp=>hp.2.2) hdisc (fun _ hp=>hp.2.1)

 theorem a32_nonsingular_common_all_corank_pair_count {r l : ℕ}
    (c : S.Classes) (t : S.reducedImage besselS)
    (L : Submodule (Ô E) (𝔰.κ→𝔸f E)) (hL : IsLatticeOfRank r L)
    (hr : r+l=𝔰.k) (hdisc : discriminant r L≤S.discriminantBound) :
    (({p : S.Classes × S.G E | S.IsNearTermAt c t p ∧ S.termDisc p.2≠0 ∧
      L≤S.termLattice c p.1 p.2}.encard : ℝ≥0∞)^2) ≤
        ENNReal.ofReal (S.b^(2*((406*l+492)*𝔰.n^4*Core.numInfPlaces E))) := by
  have hh := pow_le_pow_left₀ (by positivity)
    (S.a32_nonsingular_common_all_corank_near_count c t L hL hr hdisc) 2
  convert hh using 1
  rw [← ENNReal.ofReal_pow (by positivity [S.b_pos]),← pow_mul]
  congr 2
  ring

 theorem a32_nonsingular_common_all_corank_pair_tail {r l : ℕ}
    (c : S.Classes) (t : S.reducedImage besselS)
    (L : Submodule (Ô E) (𝔰.κ→𝔸f E)) (hL : IsLatticeOfRank r L)
    (hr : r+l=𝔰.k) (hdisc : discriminant r L≤S.discriminantBound) (hl : l≤𝔰.n^3) :
    (({p : S.Classes × S.G E | S.IsNearTermAt c t p ∧ S.termDisc p.2≠0 ∧
      L≤S.termLattice c p.1 p.2}.encard : ℝ≥0∞)^2)≤ENNReal.ofReal S.tailScale :=
  (S.a32_nonsingular_common_all_corank_pair_count c t L hL hr hdisc).trans
    (ENNReal.ofReal_le_ofReal (S.a32_all_corank_squared_count_le_tailScale hl))

end New.Filling
