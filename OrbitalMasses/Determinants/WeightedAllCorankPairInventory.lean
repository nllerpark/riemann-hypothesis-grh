-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.Determinants.WeightedAllCorankPairColoring
import OrbitalMasses.IntegralGeometry.StructuralFixedInventory

/-! Nonsingular all-corank pair count with the new fixed-exponent lattice
inventory. The inventory's retained finite row-incidence and height-sum
provenance is separate from the independently replaced frame count. -/
noncomputable section
namespace New.Filling
open NumberField Matrix Module Fintype ENNReal
open scoped Classical
variable {E : Type} [Field E] [CMType E] [HasPrimitiveRoot5040 E]
  {𝔰 : Shape} (S : Filling E 𝔰) [S.IsAdmissible]

 theorem a32_all_corank_pairDiscriminant_inv_le_exact {l : ℕ} (hl : l≤𝔰.k) :
    (∑c : S.Classes,∑c' : S.Classes,∑'q : S.a32NonsingularAllCorankPairs l c c',
      ENNReal.ofReal (S.pairDiscriminant c c' q.val.1 q.val.2^𝔰.k)⁻¹) ≤
      ENNReal.ofReal (S.pairCountScale*S.tailScale^(l+1)*
        S.b^(2*((406*l+492)*𝔰.n^4*Core.numInfPlaces E))) := by
  have hτ : 0≤S.tailScale := zero_le_one.trans one_le_tailScale
  have hr : (𝔰.k-l)+l=𝔰.k := Nat.sub_add_cancel hl
  have hi := a32_sum_discriminant_inv_le_fixed (S:=S) hr
  calc
    _ ≤ Nat.card (S.reducedImage besselS)*
        (∑c : S.Classes,∑'L : S.ClassBoundedDiscLattice c (𝔰.k-l),
          ENNReal.ofReal (discriminant (𝔰.k-l) L.val^𝔰.k)⁻¹)*
        ENNReal.ofReal (S.b^(2*((406*l+492)*𝔰.n^4*Core.numInfPlaces E))) :=
      S.a32_all_corank_pairDiscriminant_inv_sum_le_inventory hr
    _ ≤ Nat.card (S.reducedImage besselS)*
        ENNReal.ofReal ((card S.Classes:ℝ)/S.N^(𝔰.k*Core.numInfPlaces E)*S.tailScale^(l+1))*
        ENNReal.ofReal (S.b^(2*((406*l+492)*𝔰.n^4*Core.numInfPlaces E))) := by
      exact mul_le_mul' (mul_le_mul' le_rfl hi) le_rfl
    _ = _ := by
      rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      unfold pairCountScale
      ring

 theorem a32_all_corank_pairDiscriminant_inv_le_tail {l : ℕ} (hl : l≤𝔰.n^3) :
    (∑c : S.Classes,∑c' : S.Classes,∑'q : S.a32NonsingularAllCorankPairs l c c',
      ENNReal.ofReal (S.pairDiscriminant c c' q.val.1 q.val.2^𝔰.k)⁻¹) ≤
      ENNReal.ofReal (S.tailScale^(l+2)*S.pairCountScale) := by
  have hτ : 0≤S.tailScale := zero_le_one.trans one_le_tailScale
  by_cases hk : l≤𝔰.k
  · refine (S.a32_all_corank_pairDiscriminant_inv_le_exact hk).trans (ENNReal.ofReal_le_ofReal ?_)
    have h := mul_le_mul_of_nonneg_left (S.a32_all_corank_squared_count_le_tailScale hl)
      (show 0≤S.pairCountScale*S.tailScale^(l+1) by positivity [pairCountScale_pos (S:=S)])
    convert h using 1
    rw [show l+2=(l+1)+1 by omega,pow_succ]
    ring
  · have hempty (c c' : S.Classes) : IsEmpty (S.a32NonsingularAllCorankPairs l c c') := by
      refine ⟨fun q=>?_⟩
      have hh : finrank E (commonLink q.val.1 q.val.2)+l=𝔰.k := q.property.1.2.1
      omega
    simp only [tsum_empty,Finset.sum_const_zero,zero_le]

end New.Filling
