import OrbitalMasses.Arithmetic.SharpChannels
import OrbitalMasses.Arithmetic.PrimeDiscard

noncomputable section
namespace TrackA43.Witness
open Complex MeasureTheory New TrackA35 TrackA43.Channels TrackA43.PrimeDiscard

def multipliers (L X : ℕ) (A : ℝ) : Fin 3 → ℕ → ℂ := ![fun _ => 1, head L, window L X A]

theorem unit (L X : ℕ) {A : ℝ} (hA : 0<A)
    (hb : ∀ n ∈ Finset.Ioc X (L*X), (n.divisors.card:ℝ) ≤ A) :
    ∀ i n, ‖multipliers L X A i n‖ ≤ 1 := by
  intro i n
  fin_cases i
  · simp [multipliers]
  · exact head_bound L n
  · exact window_bound hA hb n

theorem each_price {L X q : ℕ} (χ : DirichletCharacter ℂ q) {A B T : ℝ} (hT : 0<T)
    (j : Fin 2)
    (budget : (∑ i, J j (fun n => multipliers L X A i n * χ n) T) ≤ B) :
    Cut.mass (thetaSeries j (fun n : ℕ => χ n)) T⁻¹ ≤ B ∧
    Cut.mass (thetaSeries j (fun n => head L n * χ n)) T⁻¹ ≤ B ∧
    Cut.mass (thetaSeries j (fun n => window L X A n * χ n)) T⁻¹ ≤ B := by
  have per (i : Fin 3) : J j (fun n => multipliers L X A i n * χ n) T ≤ B :=
    (Finset.single_le_sum (s:=Finset.univ) (f:=fun i => J j (fun n => multipliers L X A i n * χ n) T)
      (fun i _ => Cut.mass_nonneg _ (inv_nonneg.mpr hT.le)) (Finset.mem_univ i)).trans budget
  refine ⟨?_,per 1,per 2⟩
  simpa [multipliers,J,Cut.mass] using per 0

theorem gamma_price {q L X : ℕ} (χ : DirichletCharacter ℂ q) (j : Fin 2)
    {s : ℂ} (hs : 0 ≤ s.re) (hx : 1 ≤ X) (hxl : X ≤ L)
    {A l w : ℝ} (hA : 0 < A)
    (poly : ‖gaussianMellin j s * partialL χ L s‖ ≤ l)
    (band : ‖gaussianMellin j s *
      (∑ n ∈ Finset.Icc 1 (L*X),window L X A n * χ n / (n:ℂ)^s)‖ ≤ w) :
    ‖gaussianMellin j s‖ ≤ (X:ℝ)*l + A*w := by
  let sum₂ := ∑ n ∈ Finset.Icc 1 (L*X),window L X A n * χ n / (n:ℂ)^s
  have h := sharp_detector_product χ hx hxl s
  rw [←window_poly χ hx hA s] at h
  have identity : gaussianMellin j s =
      (gaussianMellin j s * partialL χ L s)*mobiusPolynomial χ X s -
        (A:ℂ)*(gaussianMellin j s*sum₂) := by
    dsimp only [sum₂]; linear_combination -(gaussianMellin j s)*h
  calc ‖gaussianMellin j s‖ ≤ ‖gaussianMellin j s * partialL χ L s‖*‖mobiusPolynomial χ X s‖ +
           A * ‖gaussianMellin j s*sum₂‖ := by
         conv_lhs => rw [identity]
         simpa [norm_mul,abs_of_pos hA] using norm_sub_le
           ((gaussianMellin j s * partialL χ L s)*mobiusPolynomial χ X s)
           ((A:ℂ)*(gaussianMellin j s*sum₂))
       _ ≤ l*X + A*w := add_le_add (mul_le_mul poly (mobius_bound χ X hs)
           (norm_nonneg _) ((norm_nonneg _).trans poly)) (mul_le_mul_of_nonneg_left band hA.le)
       _ = _ := by ring

end TrackA43.Witness
