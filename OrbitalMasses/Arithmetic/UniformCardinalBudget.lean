-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import Mathlib
noncomputable section
namespace A32.UniformCardinal

def siteCoefficient (q : ℝ) (r l : ℕ) : ℝ :=
  Real.sqrt (q ^ r) * (q ^ l - 1) / (q ^ r - 1)


theorem siteCoefficient_nonneg {q : ℝ} (hq : 1 ≤ q) (r l : ℕ) :
    0 ≤ siteCoefficient q r l :=
  div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (sub_nonneg.mpr (one_le_pow₀ hq)))
    (sub_nonneg.mpr (one_le_pow₀ hq))

/-- The full nonzero-vector denominator absorbs the square-root normalization. -/
theorem siteCoefficient_le_one {q : ℝ} {r l : ℕ}
    (hq : 1 < q) (hr : r ≠ 0) (hl : 2 * l ≤ r) :
    siteCoefficient q r l ≤ 1 := by
  have hqr : 1 < q ^ r := one_lt_pow₀ hq hr
  have hql : 1 ≤ q ^ l := one_le_pow₀ hq.le
  have hpow : (q ^ l) ^ 2 ≤ q ^ r := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ hq.le (by omega)
  have hs := Real.le_sqrt_of_sq_le hpow
  have hs1 : 1 ≤ Real.sqrt (q ^ r) := hql.trans hs
  have he : (Real.sqrt (q ^ r)) ^ 2 = q ^ r := Real.sq_sqrt (by positivity)
  have hh := mul_nonneg (sub_nonneg.mpr hs1) (show 0 ≤ Real.sqrt (q ^ r) + 1 - q ^ l by linarith)
  unfold siteCoefficient
  apply (div_le_one (by linarith : 0 < q ^ r - 1)).mpr
  nlinarith

@[simp]
theorem siteCoefficient_zero (q : ℝ) (r : ℕ) : siteCoefficient q r 0 = 0 := by
  simp [siteCoefficient]

end A32.UniformCardinal
