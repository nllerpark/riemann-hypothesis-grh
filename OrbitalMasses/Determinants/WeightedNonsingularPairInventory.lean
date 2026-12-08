-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.OrbitalGeometry.WeightedPairLatticeColoring
import OrbitalMasses.IntegralGeometry.StructuralFixedInventory

/-! Nonsingular corank-one pair count with the new fixed-exponent lattice
inventory. The inventory's retained finite row-incidence and height-sum
provenance is separate from the independently replaced frame count. -/
noncomputable section
namespace New.Filling
open NumberField Matrix Module Fintype ENNReal
open scoped Classical
variable {E : Type} [Field E] [CMType E] [HasPrimitiveRoot5040 E]
  {𝔰 : Shape} (S : Filling E 𝔰) [S.IsAdmissible]

 theorem a32_nonsingular_pairDiscriminant_inv_le_exact :
    (∑c : S.Classes,∑c' : S.Classes,∑'q : S.a32NonsingularCorankOnePairs c c',
      ENNReal.ofReal (S.pairDiscriminant c c' q.val.1 q.val.2^𝔰.k)⁻¹) ≤
      ENNReal.ofReal (S.pairCountScale*S.tailScale^2*
        S.b^(2260*𝔰.n^4*Core.numInfPlaces E)) := by
  have hk : 1≤𝔰.k := by have := S.thousand_mul_le_k;omega
  have hr : (𝔰.k-1)+1=𝔰.k := Nat.sub_add_cancel hk
  have hi := a32_sum_discriminant_inv_le_fixed (S:=S) hr
  calc
    _ ≤ Nat.card (S.reducedImage besselS)*
        (∑c : S.Classes,∑'L : S.ClassBoundedDiscLattice c (𝔰.k-1),
          ENNReal.ofReal (discriminant (𝔰.k-1) L.val^𝔰.k)⁻¹)*
        ENNReal.ofReal (S.b^(2260*𝔰.n^4*Core.numInfPlaces E)) :=
      S.a32_nonsingular_pairDiscriminant_inv_sum_le_inventory hr
    _ ≤ Nat.card (S.reducedImage besselS)*
        ENNReal.ofReal ((card S.Classes:ℝ)/S.N^(𝔰.k*Core.numInfPlaces E)*S.tailScale^2)*
        ENNReal.ofReal (S.b^(2260*𝔰.n^4*Core.numInfPlaces E)) := by
      exact mul_le_mul' (mul_le_mul' le_rfl hi) le_rfl
    _ = _ := by
      rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      unfold pairCountScale
      ring

 theorem a32_nonsingular_pairDiscriminant_inv_le_tail :
    (∑c : S.Classes,∑c' : S.Classes,∑'q : S.a32NonsingularCorankOnePairs c c',
      ENNReal.ofReal (S.pairDiscriminant c c' q.val.1 q.val.2^𝔰.k)⁻¹) ≤
      ENNReal.ofReal (S.tailScale^3*S.pairCountScale) := by
  refine S.a32_nonsingular_pairDiscriminant_inv_le_exact.trans (ENNReal.ofReal_le_ofReal ?_)
  have h := mul_le_mul_of_nonneg_left S.a32_corank_one_pair_coefficient_le_tailScale
    (show 0≤S.pairCountScale*S.tailScale^2 by positivity [pairCountScale_pos (S:=S)])
  convert h using 1
  ring

end New.Filling
