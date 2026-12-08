-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! A rank-adaptive geometric budget for consecutive mass ratios. The per-rank
parameter rises every four dimensions, so accumulated error has no interval-length
factor. These scalar lemmas assume only the displayed pointwise bounds. -/
noncomputable section
namespace A32.MassBudget
open Finset

 theorem four_block_sum (N : ℕ) :
    (∑ i∈range (4*N), (1/2:ℝ)^(i/4))=8*(1-(1/2:ℝ)^N) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.mul_succ, sum_range_add, ih]
    have hs : (∑ i∈range 4, (1/2:ℝ)^((4*N+i)/4))=4*(1/2:ℝ)^N := by
      calc
        _ = ∑ _i∈range 4, (1/2:ℝ)^N := by
          apply sum_congr rfl
          intro i hi
          congr 1
          have := mem_range.mp hi
          omega
        _ = _ := by simp
    rw [hs,pow_succ]
    ring

 theorem geometric_quarter_sum_le (N : ℕ) :
    (∑ i∈range N, (1/2:ℝ)^(i/4))≤8 := by
  calc
    _ ≤ ∑ i∈range (4*(N+1)), (1/2:ℝ)^(i/4) :=
      sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun _ _ _=>by positivity)
    _ = 8*(1-(1/2:ℝ)^(N+1)) := four_block_sum _
    _ ≤ 8 := by
      have : 0≤(1/2:ℝ)^(N+1) := by positivity
      linarith

 theorem adaptive_error_sum_le (u N : ℕ) :
    (∑ i∈range N, 2/(2:ℝ)^(u+i/4))≤16/(2:ℝ)^u := by
  have he (i : ℕ) : 2/(2:ℝ)^(u+i/4)=(2/(2:ℝ)^u)*(1/2:ℝ)^(i/4) := by
    rw [pow_add,div_pow]
    ring
  simp_rw [he]
  rw [← mul_sum]
  calc
    _ ≤ (2/(2:ℝ)^u)*8 := mul_le_mul_of_nonneg_left (geometric_quarter_sum_le N) (by positivity)
    _ = _ := by ring

 theorem interval_signed_error_le {a : ℕ→ℝ} {k r u : ℕ}
    (ha : ∀i∈Ico k r, |a i|≤2/(2:ℝ)^(u+(i-k)/4)) :
    |∑i∈Ico k r,a i|≤16/(2:ℝ)^u := by
  calc
    _ ≤ ∑i∈Ico k r, |a i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑i∈Ico k r, 2/(2:ℝ)^(u+(i-k)/4) := sum_le_sum ha
    _ = ∑i∈range (r-k), 2/(2:ℝ)^(u+i/4) := by
      rw [sum_Ico_eq_sum_range]
      simp
    _ ≤ _ := adaptive_error_sum_le _ _

end A32.MassBudget
