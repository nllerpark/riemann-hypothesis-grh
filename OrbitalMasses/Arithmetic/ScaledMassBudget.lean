-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.OrbitalGeometry.RankAdaptiveMassBudget

/-! Exact scaling of the four-rank geometric budget, for any nonnegative
pointwise coefficient C. No arithmetic assumptions are introduced. -/
noncomputable section
namespace A32.MassBudget
open Finset

 theorem adaptive_scaled_error_sum_le (C : ℝ) (hC : 0 ≤ C) (u N : ℕ) :
    (∑ i ∈ range N, C / (2:ℝ) ^ (u+i/4)) ≤ 8*C/(2:ℝ)^u := by
  have he (i : ℕ) : C/(2:ℝ)^(u+i/4)=(C/(2:ℝ)^u)*(1/2:ℝ)^(i/4) := by
    rw [pow_add, div_pow]
    ring
  simp_rw [he]
  rw [← mul_sum]
  calc
    _ ≤ (C/(2:ℝ)^u)*8 := mul_le_mul_of_nonneg_left (geometric_quarter_sum_le N)
      (div_nonneg hC (by positivity))
    _ = _ := by ring

 theorem interval_signed_error_scaled_le {a : ℕ → ℝ} {k r u : ℕ} {C : ℝ}
    (hC : 0 ≤ C) (ha : ∀ i ∈ Ico k r, |a i| ≤ C/(2:ℝ)^(u+(i-k)/4)) :
    |∑ i ∈ Ico k r, a i| ≤ 8*C/(2:ℝ)^u := by
  calc
    _ ≤ ∑ i ∈ Ico k r, |a i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Ico k r, C/(2:ℝ)^(u+(i-k)/4) := sum_le_sum ha
    _ = ∑ i ∈ range (r-k), C/(2:ℝ)^(u+i/4) := by
      rw [sum_Ico_eq_sum_range]
      simp
    _ ≤ _ := adaptive_scaled_error_sum_le C hC _ _

end A32.MassBudget
