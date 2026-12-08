-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import Lib.Analytic.QuadraticTwist

noncomputable section
namespace TrackA33
open New Finset Real Complex Nat NumberTheorySymbols jacobiSym
open scoped Classical

/-- A finite polynomial detector for the actual quadratic reciprocity kernel.
Only elementary character cancellation in the nonsquare pairs enters. -/
theorem jacobi_polynomial_second_moment (X : ℕ) (I : Finset ℕ+) (a : ℕ+ → ℂ)
    {δ : ℝ} (hδ : 0 < δ) :
    (∑ v ∈ Ioc 0 X, ‖∑ n ∈ I, a n * (J(-v | ordCompl[2] (n:ℕ)) : ℂ)‖^2) ≤
      ∑ n ∈ I, ∑ m ∈ I, ‖a n‖ * ‖a m‖ *
        (if IsSquare (ordCompl[2] (n*m:ℕ)) then (X:ℝ)
          else 2*(1+2/δ)*(n*m:ℕ)^(1/2+δ/2 : ℝ)) := by
  let F (v : ℕ) (n : ℕ+) := a n * (J(-v | ordCompl[2] (n:ℕ)) : ℂ)
  have hpair (v : ℕ) (n m : ℕ+) : F v n * star (F v m) =
      (a n*star (a m)) * J(-v | ordCompl[2] (n*m:ℕ)) := by
    rw [ordCompl_mul, mul_right' _ (ordCompl_pos 2 n.ne_zero).ne' (ordCompl_pos 2 m.ne_zero).ne']
    simp only [F, star_mul', star_intCast, Int.cast_mul]
    ring
  have hexpand (v : ℕ) :
      (∑ n ∈ I, F v n) * star (∑ n ∈ I, F v n) =
        ∑ n ∈ I, ∑ m ∈ I, (a n*star (a m)) * J(-v | ordCompl[2] (n*m:ℕ)) := by
    simp only [star_sum, sum_mul, mul_sum, hpair]
    exact sum_comm
  have hbound (n m : ℕ+) :
      ‖∑ v ∈ Ioc 0 X, (J(-v | ordCompl[2] (n*m:ℕ)) : ℂ)‖ ≤
        (if IsSquare (ordCompl[2] (n*m:ℕ)) then (X:ℝ)
          else 2*(1+2/δ)*(n*m:ℕ)^(1/2+δ/2 : ℝ)) := by
    split
    · grw [norm_sum_le_of_le _ (fun v _ ↦ norm_jacobiSym_le_one _ _)]
      simp
    · exact norm_sum_jacobiSym_ordCompl_le hδ (by positivity) (by assumption) X
  calc
    _ ≤ ‖∑ v ∈ Ioc 0 X, (∑ n ∈ I, F v n) * star (∑ n ∈ I, F v n)‖ := by
      simp_rw [star_def, mul_conj']
      exact mod_cast le_norm_self _
    _ = ‖∑ n ∈ I, ∑ m ∈ I, (a n*star (a m)) *
               ∑ v ∈ Ioc 0 X, (J(-v | ordCompl[2] (n*m:ℕ)) : ℂ)‖ := by
      simp only [hexpand, mul_sum]
      congr 1
      rw [sum_comm]
      exact sum_congr rfl (fun n _ ↦ sum_comm)
    _ ≤ _ := norm_sum_le_of_le _ (fun n _ ↦ norm_sum_le_of_le _ (fun m _ ↦ by
      rw [norm_mul, norm_mul, norm_star]
      exact mul_le_mul_of_nonneg_left (hbound n m) (by positivity)))


end TrackA33
