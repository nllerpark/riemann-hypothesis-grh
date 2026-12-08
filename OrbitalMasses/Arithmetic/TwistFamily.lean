import OrbitalMasses.Arithmetic.TwistDetector
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.BigOperators.Module

noncomputable section
namespace TrackA35
open Complex Real Finset
open scoped Classical

/-- Uniform family Abel summation. Prefix estimates are at shared endpoints.
Each family member may have different weights, including a different zero witness. -/
theorem common_prefix_moment {ι : Type*} (D : Finset ι) (N : ℕ) (a w : ι → ℕ → ℂ)
    {M U V : ℝ}
    (hpre : ∀ i ≤ N, ∑ d ∈ D, ‖∑ j ∈ range i, a d j‖^2 ≤ M)
    (hend : ∀ d ∈ D, ‖w d (N-1)‖ ≤ V)
    (hstep : ∀ d ∈ D, ∀ j ∈ range (N-1), ‖w d (j+1)-w d j‖ ≤ U) :
    (∑ d ∈ D, ‖∑ j ∈ range N, w d j * a d j‖^2) ≤
      2*(V^2 + ((N-1:ℕ):ℝ)^2*U^2)*M := by
  let F (d : ι) (k : ℕ) := ∑ j ∈ range k, a d j
  let K := N-1
  have hp (d : ι) (hd : d ∈ D) :
      ‖∑ j ∈ range N, w d j * a d j‖^2 ≤
        2*(V^2*‖F d N‖^2 + U^2*(K:ℝ)*(∑ j ∈ range K, ‖F d (j+1)‖^2)) := by
    have hi (j : ℕ) (hj : j ∈ range K) :
        ‖(w d (j+1)-w d j)*F d (j+1)‖ ≤ U * ‖F d (j+1)‖ := by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hstep d hd j hj) (norm_nonneg _)
    have hh : ‖∑ j ∈ range N, w d j * a d j‖ ≤
        V*‖F d N‖ + U*(∑ j ∈ range K, ‖F d (j+1)‖) := by
      have hab := sum_range_by_parts (w d) (a d) N
      simp only [smul_eq_mul] at hab
      rw [hab]
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hend d hd) (norm_nonneg _)
      · rw [mul_sum]
        exact (norm_sum_le ..).trans (sum_le_sum hi)
    have hcs : (∑ j ∈ range K, ‖F d (j+1)‖)^2 ≤
        (K:ℝ)*(∑ j ∈ range K, ‖F d (j+1)‖^2) := by
      simpa using sq_sum_le_card_mul_sum_sq (s := range K) (f := fun j ↦ ‖F d (j+1)‖)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hh 2
    have hv := sq_nonneg (V*‖F d N‖-U*(∑ j ∈ range K, ‖F d (j+1)‖))
    nlinarith [mul_le_mul_of_nonneg_left hcs (sq_nonneg U)]
  have ht : (∑ d ∈ D, ∑ j ∈ range K, ‖F d (j+1)‖^2) ≤ (K:ℝ)*M := by
    rw [sum_comm]
    calc _ ≤ ∑ _ ∈ range K, M := sum_le_sum fun j hj ↦ hpre (j+1) (by
                         have := mem_range.mp hj; dsimp [K] at this; omega)
         _ = _ := by simp
  have htop : (∑ d ∈ D, ‖F d N‖^2) ≤ M := hpre N le_rfl
  calc
    _ ≤ ∑ d ∈ D, 2*(V^2*‖F d N‖^2 + U^2*(K:ℝ)*(∑ j ∈ range K, ‖F d (j+1)‖^2)) :=
      sum_le_sum hp
    _ = 2*(V^2*(∑ d ∈ D, ‖F d N‖^2) + U^2*(K:ℝ)*(∑ d ∈ D, ∑ j ∈ range K, ‖F d (j+1)‖^2)) := by
      simp only [mul_sum, sum_add_distrib, mul_add]
    _ ≤ 2*(V^2*M + U^2*(K:ℝ)*((K:ℝ)*M)) := by gcongr
    _ = _ := by dsimp [K]; ring

/-- The actual inverse Mellin weight varies by at most |s| J^(-σ-1) per integer.
The real part and ordinate may vary with the family member. -/
theorem dyadic_cpow_step {σ J x : ℝ} {s : ℂ} (hσ : 0 < σ) (hs : σ ≤ s.re)
    (hJ : 1 ≤ J) (hx : J ≤ x) :
    ‖((x+1 : ℝ) : ℂ)^(-s) - (x:ℂ)^(-s)‖ ≤ ‖s‖ * J^(-σ-1) := by
  have jpos : 0 < J := by linarith
  have hs0 : -s ≠ 0 := fun h ↦ by simp only [neg_eq_zero] at h; subst s; simp at hs; linarith
  let I := Set.Icc x (x+1)
  have hpos (t : ℝ) (ht : t ∈ I) : 0 < t := jpos.trans_le (hx.trans ht.1)
  have hder (t : ℝ) (ht : t ∈ I) := (hasDerivAt_ofReal_cpow_const (hpos t ht).ne' hs0).hasDerivWithinAt (s := I)
  have hbound (t : ℝ) (ht : t ∈ I) : ‖-s * (t:ℂ)^(-s-1)‖ ≤ ‖s‖ * J^(-σ-1) := by
    rw [norm_mul,norm_neg,Complex.norm_cpow_eq_rpow_re_of_pos (hpos t ht)]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    simp only [sub_re,neg_re,one_re]
    exact (Real.rpow_le_rpow_of_exponent_le (hJ.trans (hx.trans ht.1)) (by linarith : -s.re-1 ≤ -σ-1)).trans
      (Real.rpow_le_rpow_of_nonpos jpos (hx.trans ht.1) (by linarith))
  have h := (convex_Icc x (x+1)).norm_image_sub_le_of_norm_hasDerivWithin_le hder hbound
    (Set.left_mem_Icc.mpr (by linarith)) (Set.right_mem_Icc.mpr (by linarith))
  simpa using h

/-- Specialization to the actual Dirichlet-series weights on a shell of at most J integers.
The bound costs 2(1+H²)J^(-2σ) on the prefix second moment, uniformly in all witnesses. -/
theorem dyadic_witness_family {ι : Type*} (D : Finset ι) {J N : ℕ} (hJ : 1 ≤ J)
    (hNJ : N ≤ J) (a : ι → ℕ → ℂ) (s : ι → ℂ) {σ H M : ℝ} (hσ : 0 < σ)
    (hs : ∀ d ∈ D, σ ≤ (s d).re ∧ ‖s d‖ ≤ H)
    (hpre : ∀ i ≤ N, ∑ d ∈ D, ‖∑ j ∈ range i, a d j‖^2 ≤ M) :
    (∑ d ∈ D, ‖∑ j ∈ range N, ((J+1+j : ℕ):ℂ)^(-s d) * a d j‖^2) ≤
      2*(1+H^2)*(J:ℝ)^(-2*σ)*M := by
  have hj : (1:ℝ) ≤ J := by exact_mod_cast hJ
  have hjpos : 0 < (J:ℝ) := by linarith
  have hm : 0 ≤ M := by simpa using hpre 0 (Nat.zero_le _)
  let w (d : ι) (i : ℕ) := ((J+1+i : ℕ):ℂ)^(-s d)
  have hend (d : ι) (hd : d ∈ D) : ‖w d (N-1)‖ ≤ (J:ℝ)^(-σ) := by
    have hn : J ≤ J+1+(N-1) := by omega
    dsimp only [w]
    rw [Complex.norm_natCast_cpow_of_pos (Nat.lt_of_lt_of_le (by omega) hn), neg_re]
    exact (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hJ.trans hn) (neg_le_neg (hs d hd).1)).trans
      (Real.rpow_le_rpow_of_nonpos hjpos (by exact_mod_cast hn) (by linarith))
  have hstep (d : ι) (hd : d ∈ D) (i : ℕ) (_ : i ∈ range (N-1)) :
      ‖w d (i+1)-w d i‖ ≤ H*(J:ℝ)^(-σ-1) := by
    have hx : (J:ℝ) ≤ (J+1+i : ℕ) := by exact_mod_cast (show J ≤ J+1+i by omega)
    have hc := dyadic_cpow_step hσ (hs d hd).1 hj hx
    calc _ ≤ ‖s d‖*(J:ℝ)^(-σ-1) := by simpa [w,add_assoc] using hc
         _ ≤ _ := mul_le_mul_of_nonneg_right (hs d hd).2 (Real.rpow_nonneg hjpos.le _)
  have h := common_prefix_moment D N a w hpre hend hstep
  have hk : ((N-1:ℕ):ℝ)^2 ≤ (J:ℝ)^2 := by
    apply pow_le_pow_left₀ (Nat.cast_nonneg _)
    exact_mod_cast ((Nat.sub_le N 1).trans hNJ)
  have hprod : (J:ℝ)^(-σ-1)*(J:ℝ) = (J:ℝ)^(-σ) := by
    rw [← Real.rpow_add_one hjpos.ne']; congr 1; ring
  have hpow : ((J:ℝ)^(-σ))^2 = (J:ℝ)^(-2*σ) := by
    rw [← Real.rpow_mul_natCast hjpos.le]; congr 1; push_cast; ring
  calc
    _ ≤ _ := h
    _ ≤ 2*(((J:ℝ)^(-σ))^2 + (J:ℝ)^2*(H*(J:ℝ)^(-σ-1))^2)*M := by gcongr
    _ = 2*(1+H^2)*(J:ℝ)^(-2*σ)*M := by
      rw [← hpow, ← hprod]
      ring

end TrackA35
