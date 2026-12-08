-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import New.Spanning.RemainingTerms.Size
import OrbitalMasses.Determinants.WeightedShallowCap

/-! The full-to-cut error is negligible even with all shallow weights.
This reuses the recovered cutoff estimate, and does not assert an independent
bound on the cut non-Bessel remainder. -/
noncomputable section
open scoped Classical
open Finset
namespace New.Filling
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : Filling E 𝔰}
variable {V : Type*} [NormedAddCommGroup V]

def a32WeightedSecondMoment (w : S.ResidueGL → ℝ)
    (A : S.Classes → S.ResidueGL → S.Classes → V) (Ω : Set S.ResidueGL) : ℝ :=
  ∑ c : S.Classes, ∑ c' : S.Classes, ∑ s : S.ResidueGL with s ∈ Ω,
    w s * (‖A c s c'‖^2 / S.unipotentCovolume^2)

 theorem a32_weighted_secondMoment_le
    (w : S.ResidueGL → ℝ) (A : S.Classes → S.ResidueGL → S.Classes → V)
    (Ω : Set S.ResidueGL) {B : ℝ} (hw : ∀ s ∈ Ω,w s ≤ B) :
    S.a32WeightedSecondMoment w A Ω ≤ B * S.secondMoment A Ω := by
  simp only [a32WeightedSecondMoment, secondMoment, mul_sum]
  exact sum_le_sum (fun c _ => sum_le_sum (fun c' _ => sum_le_sum (fun s hs =>
    mul_le_mul_of_nonneg_right (hw s (mem_filter.mp hs).2) (by positivity))))

 theorem a32_weighted_cutoff_tail_identity [HasPrimitiveRoot5040 E] [S.IsAdmissible]
    (U : Set (S.G E)) (w : S.ResidueGL → ℝ) (Ω : Set S.ResidueGL)
    {B : ℝ} (hB : 0 ≤ B) (hw : ∀ s ∈ Ω,w s ≤ B) :
    S.a32WeightedSecondMoment w (S.amplitudeSum .full U - S.amplitudeSum .cut U) Ω ≤
      B * ((S.b^40)⁻¹*S.identitySecondMoment) := by
  exact (S.a32_weighted_secondMoment_le w _ Ω hw).trans
    (mul_le_mul_of_nonneg_left (S.secondMoment_sub_cut_le U) hB)

 theorem a32_weighted_cutoff_tail_main [HasPrimitiveRoot5040 E] [S.IsAdmissible]
    (U : Set (S.G E)) (w : S.ResidueGL → ℝ) (Ω : Set S.ResidueGL)
    (hw : ∀ s ∈ Ω,w s ≤ S.b^(6*𝔰.k)) :
    S.a32WeightedSecondMoment w (S.amplitudeSum .full U - S.amplitudeSum .cut U) Ω ≤
      S.mainSecondMoment / S.b^(5*𝔰.k+40) := by
  have hb : 1 ≤ S.b := S.one_le_b
  have hbpos : 0 < S.b := lt_of_lt_of_le (by norm_num) hb
  have hI : 0 ≤ S.identitySecondMoment := by unfold identitySecondMoment; positivity
  have hk : 0 < 𝔰.k := by have := S.thousand_mul_le_k; omega
  have hf : 1 ≤ Core.numInfPlaces E := le_trans hk S.k_le_f
  have hexp : 11*𝔰.k ≤ 11*(𝔰.k*Core.numInfPlaces E) := by nlinarith
  have hmain : S.b^(11*𝔰.k)*S.identitySecondMoment ≤ S.mainSecondMoment :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb hexp) hI).trans
      IsAdmissible.mul_identitySecondMoment_le
  calc
    _ ≤ S.b^(6*𝔰.k)*((S.b^40)⁻¹*S.identitySecondMoment) :=
      S.a32_weighted_cutoff_tail_identity U w Ω (by positivity) hw
    _ ≤ S.mainSecondMoment/S.b^(5*𝔰.k+40) := by
      apply (le_div_iff₀ (by positivity)).2
      calc
        _ = S.b^(11*𝔰.k)*S.identitySecondMoment := by
          rw [pow_add]
          field_simp
          ring
        _ ≤ _ := hmain


end New.Filling
