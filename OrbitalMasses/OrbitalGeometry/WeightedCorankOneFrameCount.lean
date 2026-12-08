-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.Determinants.WeightedFixedGramCount
import OrbitalMasses.Determinants.StructuralGramImage

/-! Independent arithmetic count for actual nonsingular near representatives
whose term lattices contain one common rank-(k-1) lattice of small discriminant.
The proof counts Gram, source residual phase, finite dual-lattice correction,
and final isotropic residues. It does not invoke the old corank frame supplier. -/
noncomputable section
namespace New.Filling
open NumberField Matrix Module ENNReal
open scoped Classical
variable {E : Type} [Field E] [CMType E] [HasPrimitiveRoot5040 E]
  {𝔰 : Shape} (S : Filling E 𝔰) [S.IsAdmissible]

 theorem a32_corank_one_frame_count {r : ℕ}
    (c : S.Classes) (t : S.reducedImage besselS) (A : Set (S.Classes × S.G E))
    (hnear : ∀ p∈A, S.IsNearTermAt c t p)
    {y : Matrix 𝔰.κ (Fin r) E} (hy : HasLeftInv y) (a : GL (Fin r) (𝔸f E))
    (hr : r+1=𝔰.k)
    (hL : ∀ p∈A, colLattice (Ô E) (finAdeleMatrix y*a.val) ≤ S.termLattice c p.1 p.2)
    (hdisc : discriminant r (colLattice (Ô E) (finAdeleMatrix y*a.val))≤S.discriminantBound)
    (hδ : ∀ p∈A, S.termDisc p.2≠0) :
    A.encard ≤ ENNReal.ofReal (S.b^(1130*𝔰.n^4*Core.numInfPlaces E)) := by
  let color (p : A) := S.frameProducts p.val.2
  have himage := S.a32_near_gram_image_count (fun p hp=>(hnear p hp).1.1.1)
    (fun p hp=>by obtain ⟨s,hs,_⟩ := (hnear p hp).2;exact ⟨s,hs⟩)
  have hsub : Set.range color⊆(fun p : S.Classes × S.G E=>S.frameProducts p.2) '' A := by
    rintro _ ⟨p,rfl⟩
    exact ⟨p.val,p.property,rfl⟩
  have hcolors : (Set.range color).encard ≤ ENNReal.ofReal (S.b^(148*𝔰.n^3*Core.numInfPlaces E)) :=
    (ENat.toENNReal_mono (Set.encard_mono hsub)).trans himage
  have hcount : A.encard ≤ ENNReal.ofReal (S.b^(148*𝔰.n^3*Core.numInfPlaces E))*
      ENNReal.ofReal (S.b^(982*𝔰.n^4*Core.numInfPlaces E)) := by
    rw [← ENNReal.tsum_set_one]
    refine tsum_le_of_encard_range_le (R:=fun p q=>S.frameProducts p.2=S.frameProducts q.2)
      (w:=fun _=>1) (x:=ENNReal.ofReal (S.b^(982*𝔰.n^4*Core.numInfPlaces E)))
      color hcolors (fun _ _ h=>h) ?_
    intro B hB p0 hp0 hZ
    rw [ENNReal.tsum_set_one]
    exact S.a32_fixed_gram_corank_one_count_rounded c t B (fun p hp=>hnear p (hB hp))
      hy a hr (fun p hp=>hL p (hB hp)) hdisc p0 hp0 (hδ p0 (hB hp0))
      (fun p hp=>hZ p hp p0 hp0)
  refine hcount.trans ?_
  rw [← ENNReal.ofReal_mul (by positivity [S.b_pos]),← pow_add]
  apply ENNReal.ofReal_le_ofReal
  apply pow_le_pow_right₀ S.one_le_b
  have hn : 1≤𝔰.n := Nat.succ_le_iff.mpr (Nat.succ_pos _)
  have hn3 : 𝔰.n^3≤𝔰.n^4 := pow_le_pow_right₀ hn (by decide : 3≤4)
  calc
    _ = (148*𝔰.n^3+982*𝔰.n^4)*Core.numInfPlaces E := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

 theorem a32_nonsingular_common_corank_one_near_count {r : ℕ}
    (c : S.Classes) (t : S.reducedImage besselS)
    (L : Submodule (Ô E) (𝔰.κ→𝔸f E)) (hL : IsLatticeOfRank r L)
    (hr : r+1=𝔰.k) (hdisc : discriminant r L≤S.discriminantBound) :
    {p : S.Classes × S.G E | S.IsNearTermAt c t p ∧ S.termDisc p.2≠0 ∧
      L≤S.termLattice c p.1 p.2}.encard ≤
        ENNReal.ofReal (S.b^(1130*𝔰.n^4*Core.numInfPlaces E)) := by
  obtain ⟨y,a,hy,rfl⟩ := hL
  exact S.a32_corank_one_frame_count c t _ (fun _ hp=>hp.1) hy a hr
    (fun _ hp=>hp.2.2) hdisc (fun _ hp=>hp.2.1)

 theorem a32_nonsingular_common_corank_one_pair_count {r : ℕ}
    (c : S.Classes) (t : S.reducedImage besselS)
    (L : Submodule (Ô E) (𝔰.κ→𝔸f E)) (hL : IsLatticeOfRank r L)
    (hr : r+1=𝔰.k) (hdisc : discriminant r L≤S.discriminantBound) :
    (({p : S.Classes × S.G E | S.IsNearTermAt c t p ∧ S.termDisc p.2≠0 ∧
      L≤S.termLattice c p.1 p.2}.encard : ℝ≥0∞)^2) ≤
        ENNReal.ofReal (S.b^(2260*𝔰.n^4*Core.numInfPlaces E)) := by
  have hh := pow_le_pow_left₀ (by positivity)
    (S.a32_nonsingular_common_corank_one_near_count c t L hL hr hdisc) 2
  convert hh using 1
  rw [← ENNReal.ofReal_pow (by positivity [S.b_pos]),← pow_mul]
  congr 2
  ring

end New.Filling
