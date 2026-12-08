import OrbitalMasses.Arithmetic.MellinCut
import OrbitalMasses.Arithmetic.TwistPolynomial

noncomputable section
namespace TrackA43.Channels
open Complex MeasureTheory New TrackA35
open scoped BigOperators

def head (L : ℕ) (n : ℕ) : ℂ := if n ≤ L then 1 else 0

def window (L X : ℕ) (A : ℝ) (n : ℕ) : ℂ :=
  if n ∈ Finset.Ioc X (L*X) then detectorCoeff L X n / (A:ℂ) else 0

theorem head_bound (L n : ℕ) : ‖head L n‖ ≤ 1 := by
  unfold head; split <;> simp

theorem window_bound {L X : ℕ} {A : ℝ} (hA : 0<A)
    (hb : ∀ n ∈ Finset.Ioc X (L*X), (n.divisors.card:ℝ) ≤ A) (n : ℕ) :
    ‖window L X A n‖ ≤ 1 := by
  unfold window
  split
  · rename_i h
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hA]
    exact (div_le_one hA).mpr ((norm_detectorCoeff ..).trans (hb n h))
  · simp

/-- Subtraction is performed before the absolute value on the high Mellin interval. -/
theorem split_head (j : Fin 2) {c : ℕ → ℂ} (hc : ∀ n, ‖c n‖ ≤ 1)
    (L : ℕ) {u : ℝ} (hu : 0 < u) :
    thetaSeries j c u - thetaSeries j (fun n => head L n*c n) u =
      thetaSeries j (fun n => (1-head L n)*c n) u := by
  have hh : ∀ n, ‖head L n*c n‖ ≤ 1 := fun n => by
    rw [norm_mul]; simpa using mul_le_mul (head_bound L n) (hc n) (norm_nonneg _) zero_le_one
  simp only [thetaSeries,gaussianTheta,← mul_sub]
  congr 1
  rw [← Summable.tsum_sub (summable_and_norm_gaussianTheta_le (j:=j) hc hu).1
    (summable_and_norm_gaussianTheta_le (j:=j) hh hu).1]
  apply tsum_congr
  intro n
  ring

theorem head_poly {q : ℕ} (χ : DirichletCharacter ℂ q) (L : ℕ) (s : ℂ) :
    (∑ n ∈ Finset.Icc 1 L, head L n*χ n/(n:ℂ)^s) = partialL χ L s := by
  apply Finset.sum_congr rfl
  intro n hn
  simp [head,(Finset.mem_Icc.mp hn).2]

theorem window_poly {q : ℕ} (χ : DirichletCharacter ℂ q) {L X : ℕ} (hX : 1≤X)
    {A : ℝ} (hA : 0<A) (s : ℂ) :
    (A:ℂ)*(∑ n ∈ Finset.Icc 1 (L*X), window L X A n*χ n/(n:ℂ)^s) =
       ∑ n ∈ Finset.Ioc X (L*X), χ n*detectorCoeff L X n/(n:ℂ)^s := by
  have hnz : (A:ℂ) ≠ 0 := ofReal_ne_zero.mpr hA.ne'
  rw [Finset.mul_sum]
  have hsub : Finset.Ioc X (L*X) ⊆ Finset.Icc 1 (L*X) := fun n hn =>
    Finset.mem_Icc.mpr ⟨hX.trans (Finset.mem_Ioc.mp hn).1.le,(Finset.mem_Ioc.mp hn).2⟩
  rw [← Finset.sum_subset hsub (fun n _ h => by simp [window,h])]
  exact Finset.sum_congr rfl fun n hn => by
    simp only [window,ite_eq_left hn]; field_simp

theorem mobius_bound {q : ℕ} (χ : DirichletCharacter ℂ q) (X : ℕ) {s : ℂ} (hs : 0 ≤ s.re) :
    ‖mobiusPolynomial χ X s‖ ≤ X := by
  apply (norm_sum_le ..).trans
  calc _ ≤ ∑ _n ∈ Finset.Icc 1 X, (1:ℝ) := by
          apply Finset.sum_le_sum
          intro n hn
          have h : 1 ≤ n := (Finset.mem_Icc.mp hn).1
          have hμ : ‖(ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 := by
            rw [← Complex.ofReal_intCast,Complex.norm_real,Real.norm_eq_abs,←Int.cast_abs]
            exact_mod_cast ArithmeticFunction.abs_moebius_le_one
          rw [norm_div,norm_mul,Complex.norm_natCast_cpow_of_pos h s]
          have hd : 1 ≤ (n:ℝ)^s.re := Real.one_le_rpow (by exact_mod_cast h) hs
          exact (div_le_one (zero_lt_one.trans_le hd)).mpr
            ((mul_le_mul hμ (χ.norm_le_one _) (norm_nonneg _) zero_le_one).trans (by simpa using hd))
       _ = _ := by simp

end TrackA43.Channels
