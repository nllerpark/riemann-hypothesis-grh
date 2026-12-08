-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! A rank-adaptive geometric budget for consecutive mass ratios. The per-rank
parameter rises every two dimensions, so accumulated error has no interval-length
factor. These scalar lemmas assume only the displayed pointwise bounds. -/
noncomputable section
namespace A32.MassBudget
open Finset

 theorem two_block_sum (N : ℕ) :
    (∑ i∈range (2*N), (1/2:ℝ)^(i/2))=4*(1-(1/2:ℝ)^N) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.mul_succ, sum_range_add, ih]
    have hs : (∑ i∈range 2, (1/2:ℝ)^((2*N+i)/2))=2*(1/2:ℝ)^N := by
      calc
        _ = ∑ _i∈range 2, (1/2:ℝ)^N := by
          apply sum_congr rfl
          intro i hi
          congr 1
          have := mem_range.mp hi
          omega
        _ = _ := by simp
    rw [hs,pow_succ]
    ring

 theorem geometric_half_sum_le (N : ℕ) :
    (∑ i∈range N, (1/2:ℝ)^(i/2))≤4 := by
  calc
    _ ≤ ∑ i∈range (2*(N+1)), (1/2:ℝ)^(i/2) :=
      sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun _ _ _=>by positivity)
    _ = 4*(1-(1/2:ℝ)^(N+1)) := two_block_sum _
    _ ≤ 4 := by
      have : 0≤(1/2:ℝ)^(N+1) := by positivity
      linarith

 theorem two_rank_scaled_error_sum_le (C : ℝ) (hC : 0 ≤ C) (u N : ℕ) :
    (∑ i ∈ range N, C / (2:ℝ) ^ (u+i/2)) ≤ 4*C/(2:ℝ)^u := by
  have he (i : ℕ) : C/(2:ℝ)^(u+i/2)=(C/(2:ℝ)^u)*(1/2:ℝ)^(i/2) := by
    rw [pow_add, div_pow]
    ring
  simp_rw [he]
  rw [← mul_sum]
  calc
    _ ≤ (C/(2:ℝ)^u)*4 := mul_le_mul_of_nonneg_left (geometric_half_sum_le N)
      (div_nonneg hC (by positivity))
    _ = _ := by ring

 theorem two_rank_interval_signed_error_le {a : ℕ → ℝ} {k r u : ℕ} {C : ℝ}
    (hC : 0 ≤ C) (ha : ∀ i ∈ Ico k r, |a i| ≤ C/(2:ℝ)^(u+(i-k)/2)) :
    |∑ i ∈ Ico k r, a i| ≤ 4*C/(2:ℝ)^u := by
  calc
    _ ≤ ∑ i ∈ Ico k r, |a i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Ico k r, C/(2:ℝ)^(u+(i-k)/2) := sum_le_sum ha
    _ = ∑ i ∈ range (r-k), C/(2:ℝ)^(u+i/2) := by
      rw [sum_Ico_eq_sum_range]
      simp
    _ ≤ _ := two_rank_scaled_error_sum_le C hC _ _

end A32.MassBudget
