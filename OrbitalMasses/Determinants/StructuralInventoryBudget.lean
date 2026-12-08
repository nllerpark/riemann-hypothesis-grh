-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.IntegralGeometry.StructuralInventoryZeta
import New.Spanning.RemainingTerms.LatticesOfCorank

/-! A fixed-zeta-exponent inventory budget, retaining the independently reviewed
adelic Minkowski height sum and exact finite row-incidence infrastructure. -/
noncomputable section
namespace New.Filling
open NumberField Matrix Module Fintype ENNReal
open scoped BigOperators
variable {E : Type} [Field E] [CMType E]
  {𝔰 : Shape} (S : Filling E 𝔰)

theorem a32_inventory_fixed_base_budget [S.IsAdmissible] :
    S.b^Core.numInfPlaces E * S.discriminantBound^6 *
      (3:ℝ)^(Core.numInfPlaces E*𝔰.k) ≤ S.tailScale := by
  have hn : 1 ≤ 𝔰.n := by simp [Shape.n]
  have hn3 : 𝔰.n^3 ≤ 𝔰.n^9 := Nat.pow_le_pow_right hn (by norm_num)
  have hk : 12+72*𝔰.n^3 ≤ 𝔰.k := by
    have hp := S.pow_le_k
    have he : (2*𝔰.ϱ+2)^9 = 512*𝔰.n^9 := by simp only [Shape.n]; ring
    rw [he] at hp
    nlinarith [Nat.one_le_pow 3 𝔰.n (by omega)]
  have hthree : (3:ℝ)^6 ≤ S.b := by have h:=S.thousand_le_b; norm_num at *; linarith
  refine le_of_pow_le_pow_left₀ (n:=12) (by norm_num) S.tailScale_nonneg ?_
  calc (S.b^Core.numInfPlaces E * S.discriminantBound^6 *
        (3:ℝ)^(Core.numInfPlaces E*𝔰.k))^12
    _ = S.b^((12+72*𝔰.n^3)*Core.numInfPlaces E) *
        ((3:ℝ)^6)^(2*(Core.numInfPlaces E*𝔰.k)) := by
      rw [discriminantBound, ← pow_mul (3:ℝ) 6 (2*(Core.numInfPlaces E*𝔰.k))]
      ring
    _ ≤ S.b^(𝔰.k*Core.numInfPlaces E) * S.b^(2*(Core.numInfPlaces E*𝔰.k)) := by
      gcongr
      · exact S.one_le_b
    _ = (S.b^(𝔰.k*Core.numInfPlaces E))^3 := by ring
    _ = S.tailScale^12 := by rw [← tailScale_pow_four]; ring

theorem a32_inventory_fixed_budget [S.IsAdmissible] (l : ℕ) :
    (S.N^Core.numInfPlaces E)^l * S.discriminantBound^6 *
      ((200*(Core.numInfPlaces E*𝔰.k)*rootDiscr E)^(Core.numInfPlaces E*(𝔰.k+1)*l) *
        (3:ℝ)^(Core.numInfPlaces E*𝔰.k)) ≤
      S.tailScale^(l+1)/S.b^Core.numInfPlaces E := by
  rw [le_div_iff₀ (by positivity [S.b_pos])]
  calc
    _ = (S.b^Core.numInfPlaces E * S.discriminantBound^6 *
        (3:ℝ)^(Core.numInfPlaces E*𝔰.k)) *
        (S.N^Core.numInfPlaces E *
        (200*(Core.numInfPlaces E*𝔰.k)*rootDiscr E)^(Core.numInfPlaces E*(𝔰.k+1)))^l := by
      rw [pow_mul _ _ l]
      ring
    _ ≤ S.tailScale*S.tailScale^l := by
      exact mul_le_mul S.a32_inventory_fixed_base_budget
        (pow_le_pow_left₀ (by positivity [rootDiscr_pos E]) S.pow_mul_mul_rootDiscr_pow_le_tailScale l)
        (by positivity [rootDiscr_pos E]) S.tailScale_nonneg
    _ = S.tailScale^(l+1) := by ring

end New.Filling
