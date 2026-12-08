-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.FourierAnalysis.WeightedLinkMomentInterface

/-! Actual nonsingular cut link-second-moment supplier with the independently
replaced count. The source analytic envelope and pointwise Gain estimates are
retained and classified separately. Stronger exact and tail-scale prices precede
the source-compatible old numerical allowance. -/
noncomputable section
namespace New.Filling
open NumberField Matrix Module Fintype ENNReal
open scoped Classical
variable {E : Type} [Field E] [CMType E] [HasPrimitiveRoot5040 E]
  {𝔰 : Shape} (S : Filling E 𝔰) [S.IsAdmissible]

 theorem a32_linkSecondMoment_meet_exact {Ω : Set S.ResidueGL} {z : ℕ} (hz : z≠0)
    (hmeet : ∀s∈Ω,z≤S.meetNorm s) :
    S.linkSecondMoment {γ : S.G E | S.termDisc γ≠0} Ω ≤
      ENNReal.ofReal (S.tailScale^6*S.b^(2260*𝔰.n^4*Core.numInfPlaces E)*
        S.mainSecondMoment/(z:ℝ)^𝔰.k*S.unipotentCovolume^2) := by
  refine (S.a32_linkSecondMoment_le_same_link_size_sum hmeet).trans
    ((mul_le_mul' le_rfl (S.a32_same_link_meet_sum_exact hz)).trans_eq ?_)
  rw [← ENNReal.ofReal_mul (sq_nonneg _)]
  congr 1
  ring

 theorem a32_linkSecondMoment_meet_tail {Ω : Set S.ResidueGL} {z : ℕ} (hz : z≠0)
    (hmeet : ∀s∈Ω,z≤S.meetNorm s) :
    S.linkSecondMoment {γ : S.G E | S.termDisc γ≠0} Ω ≤
      ENNReal.ofReal (S.tailScale^7*S.mainSecondMoment/(z:ℝ)^𝔰.k*S.unipotentCovolume^2) := by
  refine (S.a32_linkSecondMoment_le_same_link_size_sum hmeet).trans
    ((mul_le_mul' le_rfl (S.a32_same_link_meet_sum_tail hz)).trans_eq ?_)
  rw [← ENNReal.ofReal_mul (sq_nonneg _)]
  congr 1
  ring

 theorem a32_linkSecondMoment_meet_source_allowance {Ω : Set S.ResidueGL} {z : ℕ} (hz : z≠0)
    (hmeet : ∀s∈Ω,z≤S.meetNorm s) :
    S.linkSecondMoment {γ : S.G E | S.termDisc γ≠0} Ω ≤
      ENNReal.ofReal ((S.b^(2*Core.numInfPlaces E)/(z:ℝ))^𝔰.k*S.mainSecondMoment*
        S.unipotentCovolume^2) := by
  refine (S.a32_linkSecondMoment_meet_tail hz hmeet).trans (ENNReal.ofReal_le_ofReal ?_)
  have hpow : (S.b^(2*Core.numInfPlaces E))^𝔰.k=S.tailScale^8 := by
    calc
      _ = (S.b^(𝔰.k*Core.numInfPlaces E))^2 := by
        rw [← pow_mul,← pow_mul]
        congr 1
        ring
      _ = (S.tailScale^4)^2 := by rw [tailScale_pow_four]
      _ = _ := by rw [← pow_mul]
  rw [div_pow,hpow]
  have hmain := mainSecondMoment_nonneg (S:=S)
  have hτ : 1≤S.tailScale := one_le_tailScale
  have hh := mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hτ (by decide : 7≤8)) hmain)
      (show (0:ℝ)≤(z:ℝ)^𝔰.k by positivity)) (sq_nonneg S.unipotentCovolume)
  convert hh using 1; ring

end New.Filling
