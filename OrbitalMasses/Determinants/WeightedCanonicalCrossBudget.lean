-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.OrbitalGeometry.WeightedNonsingularDistinctLinks

/-! Canonical weighted distinct-link budget. The old source mass separation
is retained explicitly; the numerical nonsingular pair count is the new one. -/
noncomputable section
namespace New.Filling
open NumberField Matrix Module ENNReal Finset
open scoped Classical
variable {E : Type} [Field E] [CMType E]
  {𝔰 : Shape} (S : Filling E 𝔰) [S.IsAdmissible]

 theorem a32_canonical_cross_budget :
    S.b^(6*𝔰.k)*(S.identitySecondMoment/S.tailScale^9)≤S.mainSecondMoment/S.b^(7*𝔰.k) := by
  have hb := S.one_le_b
  have hbpos := S.b_pos
  have hI : 0≤S.identitySecondMoment := identitySecondMoment_nonneg
  have hτ : 1≤S.tailScale := one_le_tailScale
  have hk : 0<𝔰.k := by have := S.thousand_mul_le_k;omega
  have hf : 1≤Core.numInfPlaces E := le_trans hk S.k_le_f
  have hm : S.b^(11*𝔰.k)*S.identitySecondMoment≤S.mainSecondMoment :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb
      (show 11*𝔰.k≤11*(𝔰.k*Core.numInfPlaces E) by nlinarith)) hI).trans
      IsAdmissible.mul_identitySecondMoment_le
  have hpow : S.b^(2*𝔰.k)≤S.tailScale^9 := by
    calc
      _ ≤ S.b^(2*(𝔰.k*Core.numInfPlaces E)) := pow_le_pow_right₀ hb (by nlinarith)
      _ = (S.tailScale^4)^2 := by rw [tailScale_pow_four,← pow_mul];congr 1;ring
      _ = S.tailScale^8 := by rw [← pow_mul]
      _ ≤ _ := pow_le_pow_right₀ hτ (by decide : 8≤9)
  calc
    _ ≤ S.b^(6*𝔰.k)*(S.identitySecondMoment/S.b^(2*𝔰.k)) := by
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hI (by positivity) hpow)
        (by positivity)
    _ = (S.b^(11*𝔰.k)*S.identitySecondMoment)/S.b^(7*𝔰.k) := by
      field_simp
      ring
    _ ≤ _ := div_le_div_of_nonneg_right hm (by positivity)

 theorem a32_canonical_cross_budget_le_cutoff :
    S.b^(6*𝔰.k)*(S.identitySecondMoment/S.tailScale^9)≤
      S.mainSecondMoment/S.b^(5*𝔰.k+40) := by
  have hM : 0≤S.mainSecondMoment := mainSecondMoment_nonneg
  refine S.a32_canonical_cross_budget.trans ?_
  apply div_le_div_of_nonneg_left hM (by positivity [S.b_pos])
  apply pow_le_pow_right₀ S.one_le_b
  have := S.thousand_mul_le_k
  omega

end New.Filling
