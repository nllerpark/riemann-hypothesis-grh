import OrbitalMasses.Arithmetic.TwistPV
import Mathlib.NumberTheory.LSeries.Dirichlet

noncomputable section
namespace TrackA35
open Complex Finset
open scoped Classical

private def sharp (L : ℕ) (f : ℕ → ℂ) (n : ℕ) : ℂ := if n ≤ L then f n else 0

def mobiusPolynomial {q : ℕ} (χ : DirichletCharacter ℂ q) (X : ℕ) (s : ℂ) : ℂ :=
  ∑ n ∈ Icc 1 X, (ArithmeticFunction.moebius n : ℂ) * χ n / (n : ℂ)^s

def detectorCoeff (L X n : ℕ) : ℂ :=
  ∑ p ∈ n.divisorsAntidiagonal, if p.1 ≤ L ∧ p.2 ≤ X then (ArithmeticFunction.moebius p.2 : ℂ) else 0

/-- The initial coefficients of the sharp product are exactly the convolution unit. -/
theorem detectorCoeff_low {L X n : ℕ} (hn : n ≤ X) (hX : X ≤ L) :
    detectorCoeff L X n = if n = 1 then 1 else 0 := by
  calc
    detectorCoeff L X n = ∑ p ∈ n.divisorsAntidiagonal, (ArithmeticFunction.moebius p.2 : ℂ) := by
      refine sum_congr rfl fun p hp ↦ ite_eq_left ⟨?_,?_⟩
      · exact (Nat.divisor_le (Nat.fst_mem_divisors_of_mem_antidiagonal hp)).trans (hn.trans hX)
      · exact (Nat.divisor_le (Nat.snd_mem_divisors_of_mem_antidiagonal hp)).trans hn
    _ = ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℂ) := by
      rw [← Nat.map_div_left_divisors, Finset.sum_map]; rfl
    _ = (1 : ArithmeticFunction ℂ) n := by
      rw [← ArithmeticFunction.coe_zeta_mul_coe_moebius (R := ℂ), ArithmeticFunction.coe_zeta_mul_apply]
      rfl
    _ = _ := ArithmeticFunction.one_apply

theorem detectorCoeff_high {L X n : ℕ} (hn : L*X < n) : detectorCoeff L X n = 0 := by
  refine sum_eq_zero fun p hp ↦ ite_eq_right fun h ↦ ?_
  exact hn.not_ge ((Nat.mem_divisorsAntidiagonal.mp hp).1 ▸ Nat.mul_le_mul h.1 h.2)

/-- This bound holds for every coefficient, including non-squarefree indices. -/
theorem norm_detectorCoeff (L X n : ℕ) : ‖detectorCoeff L X n‖ ≤ n.divisors.card := by
  calc
    ‖detectorCoeff L X n‖ ≤ ∑ p ∈ n.divisorsAntidiagonal,
        ‖if p.1 ≤ L ∧ p.2 ≤ X then (ArithmeticFunction.moebius p.2 : ℂ) else 0‖ := norm_sum_le ..
    _ ≤ ∑ _ ∈ n.divisorsAntidiagonal, (1:ℝ) := by
      refine sum_le_sum fun p _ ↦ ?_
      split
      · rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs, ← Int.cast_abs]
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one
      · simp
    _ = _ := by rw [← Nat.map_div_left_divisors]; simp

private theorem term_vanishes {L : ℕ} (f : ℕ → ℂ) (s : ℂ) {n : ℕ} (hn : n ∉ Icc 1 L) :
    LSeries.term (sharp L f) s n = 0 := by
  by_cases h : n = 0
  · simp [h]
  · have h' : ¬n ≤ L := fun hnL ↦ hn (mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr h, hnL⟩)
    simp [LSeries.term, sharp, h, h']

private theorem sharp_eq (L : ℕ) (f : ℕ → ℂ) (s : ℂ) :
    LSeries (sharp L f) s = ∑ n ∈ Icc 1 L, f n / (n:ℂ)^s := by
  unfold LSeries
  rw [tsum_eq_sum (fun n (hn : n ∉ Icc 1 L) ↦ term_vanishes f s hn)]
  exact sum_congr rfl fun n hn ↦ by
    rw [LSeries.term_of_ne_zero (Nat.one_le_iff_ne_zero.mp (mem_Icc.mp hn).1)]
    simp [sharp, (mem_Icc.mp hn).2]

/-- Exact Möbius cancellation in the finite product of two actual complex Dirichlet polynomials. -/
theorem sharp_detector_product {q L X : ℕ} (χ : DirichletCharacter ℂ q)
    (hX : 1 ≤ X) (hXL : X ≤ L) (s : ℂ) :
    partialL χ L s * mobiusPolynomial χ X s =
    1 + ∑ n ∈ Ioc X (L*X), χ n * detectorCoeff L X n / (n : ℂ)^s := by
  let f (n : ℕ) : ℂ := χ n
  let g (n : ℕ) : ℂ := (ArithmeticFunction.moebius n : ℂ) * χ n
  have hf : LSeriesSummable (sharp L f) s := summable_of_ne_finset_zero (s := Icc 1 L)
    fun _ hn ↦ term_vanishes f s hn
  have hg : LSeriesSummable (sharp X g) s := summable_of_ne_finset_zero (s := Icc 1 X)
    fun _ hn ↦ term_vanishes g s hn
  have hconv : LSeries.convolution (sharp L f) (sharp X g) =
      sharp (L*X) (fun n ↦ χ n * detectorCoeff L X n) := by
    funext n
    rw [LSeries.convolution_def]
    change (∑ p ∈ n.divisorsAntidiagonal, sharp L f p.1 * sharp X g p.2) = _
    have hsum : (∑ p ∈ n.divisorsAntidiagonal, sharp L f p.1 * sharp X g p.2)
        = χ n * detectorCoeff L X n := by
      unfold detectorCoeff
      rw [mul_sum]
      refine sum_congr rfl fun p hp ↦ ?_
      rw [← (Nat.mem_divisorsAntidiagonal.mp hp).1, Nat.cast_mul, map_mul]
      by_cases hi : p.1 ≤ L <;> by_cases hj : p.2 ≤ X <;> (simp [sharp, hi, hj, f, g]; try ring)
    rw [hsum]
    by_cases hn : n ≤ L*X
    · simp [sharp, hn]
    · simp [sharp, hn, detectorCoeff_high (Nat.lt_of_not_ge hn)]
  change (∑ n ∈ Icc 1 L, f n / (n:ℂ)^s) * (∑ n ∈ Icc 1 X, g n / (n:ℂ)^s) = _
  rw [← sharp_eq, ← sharp_eq, ← LSeries_convolution' hf hg, hconv, sharp_eq]
  let A (n : ℕ) : ℂ := χ n * detectorCoeff L X n / (n : ℂ)^s
  have hm : X ≤ L*X := by simpa using Nat.mul_le_mul_right X (hX.trans hXL)
  have hset : Icc 1 (L*X) = Icc 1 X ∪ Ioc X (L*X) := by ext n; simp; omega
  have hd : Disjoint (Icc 1 X) (Ioc X (L*X)) := by
    rw [disjoint_left]; intro n h₁ h₂; exact (mem_Ioc.mp h₂).1.not_ge (mem_Icc.mp h₁).2
  change (∑ n ∈ Icc 1 (L*X), A n) = 1 + ∑ n ∈ Ioc X (L*X), A n
  rw [hset,sum_union hd]
  congr 1
  rw [sum_eq_single 1]
  · simp [A, detectorCoeff_low hX hXL]
  · intro n hn h
    simp [A, detectorCoeff_low (mem_Icc.mp hn).2 hXL, h]
  · simp [hX]

/-- The surviving high coefficients give a uniform half-unit witness at each small product. -/
theorem sharp_detector_witness {q L X : ℕ} (χ : DirichletCharacter ℂ q)
    (hX : 1 ≤ X) (hXL : X ≤ L) (s : ℂ)
    (hsmall : ‖partialL χ L s * mobiusPolynomial χ X s‖ ≤ 1/2) :
    1/2 ≤ ‖∑ n ∈ Ioc X (L*X), χ n * detectorCoeff L X n / (n : ℂ)^s‖ := by
  let P := partialL χ L s * mobiusPolynomial χ X s
  let U := ∑ n ∈ Ioc X (L*X), χ n * detectorCoeff L X n / (n : ℂ)^s
  have hPU : P - U = 1 := by dsimp [P,U]; rw [sharp_detector_product χ hX hXL]; ring
  have htr := norm_sub_le P U
  rw [hPU, norm_one] at htr
  change ‖P‖ ≤ _ at hsmall
  change _ ≤ ‖U‖
  linarith

end TrackA35
