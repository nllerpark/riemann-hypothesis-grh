-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.OrbitalGeometry.StructuralAllCellFrameCount
import OrbitalMasses.Determinants.IntrinsicProperBudget

/-! Independent actual common-lattice frame and pair counts in every cell.
No term-discriminant or Gram-invertibility condition remains. Shared vectors,
cell ranks, endpoint classes and source representatives are all counted. -/
noncomputable section
namespace New.Filling
open NumberField Matrix Module ENNReal
open scoped Classical
variable {E : Type} [Field E] [CMType E] [HasPrimitiveRoot5040 E]
  {𝔰 : Shape} (S : Filling E 𝔰) [S.IsAdmissible]

theorem a32_all_cell_frame_count {r l : ℕ}
    (c : S.Classes) (t : S.reducedImage besselS) (A : Set (S.Classes × S.G E))
    (hnear : ∀p∈A,S.IsNearTermAt c t p)
    {y : Matrix 𝔰.κ (Fin r) E} (hy : HasLeftInv y) (a : GL (Fin r) (𝔸f E)) (hr : r+l=𝔰.k)
    (hL : ∀p∈A,colLattice (Ô E) (finAdeleMatrix y*a.val)≤S.termLattice c p.1 p.2)
    (hdisc : discriminant r (colLattice (Ô E) (finAdeleMatrix y*a.val))≤S.discriminantBound) :
    A.encard≤ENNReal.ofReal (S.b^((406*l+858)*𝔰.n^4*Core.numInfPlaces E)) := by
  refine (S.a32_all_cell_frame_count_raw c t A hnear hy a hr hL hdisc).trans
    (ENNReal.ofReal_le_ofReal ?_)
  calc
    _ ≤ S.b^(148*𝔰.n^4*Core.numInfPlaces E)*S.b^((406*l+710)*𝔰.n^4*Core.numInfPlaces E) := by
      apply mul_le_mul_of_nonneg_right
      · simpa only [Nat.cast_add,Nat.cast_one] using S.a32_cell_gram_image_budget
      · positivity [S.b_pos]
    _ = _ := by
      rw [← pow_add]
      exact congrArg (fun n : ℕ=>S.b^n) (by ring)

theorem a32_all_cell_common_lattice_near_count {r l : ℕ}
    (c : S.Classes) (t : S.reducedImage besselS)
    (L : Submodule (Ô E) (𝔰.κ→𝔸f E)) (hL : IsLatticeOfRank r L)
    (hr : r+l=𝔰.k) (hdisc : discriminant r L≤S.discriminantBound) :
    {p : S.Classes × S.G E | S.IsNearTermAt c t p ∧ L≤S.termLattice c p.1 p.2}.encard≤
      ENNReal.ofReal (S.b^((406*l+858)*𝔰.n^4*Core.numInfPlaces E)) := by
  obtain ⟨y,a,hy,rfl⟩ := hL
  exact S.a32_all_cell_frame_count c t _ (fun _ hp=>hp.1) hy a hr (fun _ hp=>hp.2) hdisc

theorem a32_all_cell_common_lattice_pair_count {r l : ℕ}
    (c : S.Classes) (t : S.reducedImage besselS)
    (L : Submodule (Ô E) (𝔰.κ→𝔸f E)) (hL : IsLatticeOfRank r L)
    (hr : r+l=𝔰.k) (hdisc : discriminant r L≤S.discriminantBound) :
    (({p : S.Classes × S.G E | S.IsNearTermAt c t p ∧ L≤S.termLattice c p.1 p.2}.encard:ℝ≥0∞)^2)≤
      ENNReal.ofReal (S.b^(2*((406*l+858)*𝔰.n^4*Core.numInfPlaces E))) := by
  have hh := pow_le_pow_left₀ (by positivity)
    (S.a32_all_cell_common_lattice_near_count c t L hL hr hdisc) 2
  convert hh using 1
  rw [← ENNReal.ofReal_pow (by positivity [S.b_pos]),← pow_mul]
  congr 2
  ring


end New.Filling
