import OrbitalMasses.Arithmetic.TwistPolynomial
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

noncomputable section
namespace TrackA35
open Complex Real Finset MeasureTheory
open scoped Classical

/-- Uniform in the real part of the witness. Integration from zero gives constant 1/(1-σ). -/
theorem mobiusPolynomial_bound {q : ℕ} (χ : DirichletCharacter ℂ q) (X : ℕ)
    {σ : ℝ} (hσ : 0 < σ) (hσ' : σ < 1) {s : ℂ} (hs : σ ≤ s.re) :
    ‖mobiusPolynomial χ X s‖ ≤ (X:ℝ)^(1-σ) / (1-σ) := by
  have hn {n : ℕ} (h : 1 ≤ n) :
      ‖(ArithmeticFunction.moebius n : ℂ) * χ n / (n:ℂ)^s‖ ≤ (n:ℝ)^(-σ) := by
    have hμ : ‖(ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 := by
      rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs, ← Int.cast_abs]
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    have hn0 : 0 < (n:ℝ) := by exact_mod_cast h
    rw [norm_div, norm_mul, Complex.norm_natCast_cpow_of_pos h s]
    calc
      _ ≤ 1 / (n:ℝ)^s.re := by gcongr; simpa using mul_le_mul hμ (χ.norm_le_one _) (norm_nonneg _) zero_le_one
      _ = (n:ℝ)^(-s.re) := by simp [Real.rpow_neg hn0.le]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast h) (neg_le_neg hs)
  have hanti : AntitoneOn (fun x : ℝ ↦ x^(-σ)) (Set.Ioc (0:ℝ) (0+X)) :=
    fun _ hx _ _ h ↦ Real.rpow_le_rpow_of_nonpos hx.1 h (neg_nonpos.mpr hσ.le)
  have hInt : IntegrableOn (fun x : ℝ ↦ x^(-σ)) (Set.Icc (0:ℝ) (0+X)) := by
    rw [integrableOn_Icc_iff_integrableOn_Ioc]
    exact (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < -σ)).1
  have hsum := hanti.sum_le_integral_of_integrableOn hInt
  rw [integral_rpow (.inl (by linarith)), zero_add, show -σ+1=1-σ by ring,
    Real.zero_rpow (by linarith : 1-σ ≠ 0), sub_zero] at hsum
  calc
    ‖mobiusPolynomial χ X s‖ ≤ _ := norm_sum_le ..
    _ ≤ ∑ n ∈ Icc 1 X, (n:ℝ)^(-σ) := sum_le_sum fun n hn' ↦ hn (mem_Icc.mp hn').1
    _ ≤ _ := by
      rw [show Icc 1 X = Ico 1 (X+1) by ext; simp, sum_Ico_eq_sum_range]
      simpa [add_comm] using hsum

/-- A zero of the continued L-function yields an actual high-coefficient witness whenever the
explicit numerical price is at most one half. The character can be complex or imprimitive. -/
theorem detector_at_zero {q L X : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (hX : 1 ≤ X) (hXL : X ≤ L) {σ : ℝ} (hσ : 0 < σ) (hσ' : σ < 1)
    {s : ℂ} (hs : σ ≤ s.re) (hz : New.entireL χ s = 0)
    (hprice : (‖s‖ * (4 * Real.sqrt q * (1+Real.log q)) * (L:ℝ)^(-s.re) / s.re)
      * ((X:ℝ)^(1-σ)/(1-σ)) ≤ 1/2) :
    1/2 ≤ ‖∑ n ∈ Ioc X (L*X), χ n * detectorCoeff L X n / (n:ℂ)^s‖ := by
  apply sharp_detector_witness χ hX hXL
  rw [norm_mul]
  have hp := partialL_at_zero χ hχ (hX.trans hXL) (hσ.trans_le hs) hz
  exact (mul_le_mul hp
    (mobiusPolynomial_bound χ X hσ hσ' hs) (norm_nonneg _) ((norm_nonneg _).trans hp)).trans hprice

end TrackA35
