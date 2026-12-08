import New.A30.Supply
import New.A30.Source

/-! From the individual finite Green label masses to the actual projected
Poincaré inequality. -/
noncomputable section
namespace New.Data
open scoped Classical
open Filling Matrix Complex Module InnerProductSpace EuclideanSpace Finset Fintype Polynomial Real
attribute [local instance low] Fintype.ofFinite

def singlePrimeBesselTrace {P : Parameters} (D : Data P) (i : Fin 2)
    (x : MonoidAlgebra ℂ (∀ w : D.filling.chosenPlaces i, GL D.RowIndex (ResField w.val))) : ℝ :=
  (∑ s, x.coeff s * LinearMap.trace ℂ _ (D.filling.besselTranslate (Pi.mulSingle i s))).re

theorem singlePrimeBesselTrace_one {P : Parameters} (D : Data P) (i : Fin 2) :
    D.singlePrimeBesselTrace i 1 = D.filling.sourceDim := by
  classical
  unfold singlePrimeBesselTrace
  rw [sum_eq_single 1]
  · simp only [MonoidAlgebra.coeff_one_one, one_mul, Pi.mulSingle_one, Filling.besselTranslate_one,
      LinearMap.trace_one, Complex.natCast_re]
    exact Filling.finrank_source_eq_sourceDim
  · intro s hs
    simp [MonoidAlgebra.one_def, hs]

theorem badTrace_eq_sub_sum_labelTrace {P : Parameters} (D : Data P) (i : Fin 2) :
    D.singlePrimeBesselTrace i (1-D.goodIdempotentAbove i) = D.filling.sourceDim -
      ∑ c ∈ goodTuples (k:=fun w : D.filling.chosenPlaces i ↦ ResField w.val) (P.q₂ D.towerExp)
        (card D.RowIndex), D.singlePrimeBesselTrace i (tupleIdem D.RowIndex c) := by
  classical
  rw [← D.singlePrimeBesselTrace_one i]
  simp only [singlePrimeBesselTrace, goodIdempotentAbove]
  simp only [MonoidAlgebra.coeff_sub, MonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply, Finsupp.sub_apply, sub_mul, sum_sub_distrib, sum_mul,
    Complex.sub_re, Complex.re_sum]
  congr 1
  rw [sum_comm]

theorem localTracePrice_of_goodLabelMass {P : Parameters} (D : Data P)
    (hm : ∀ (i : Fin 2) (c : (w : D.filling.chosenPlaces i) → (ResField w.val)[X]),
      c ∈ goodTuples (P.q₂ D.towerExp) (card D.RowIndex) →
        ((1 - (card D.RowIndex : ℝ)/D.levelPrime i)/(D.levelPrime i : ℝ)^(card D.RowIndex))^D.f
          * D.filling.sourceDim ≤ D.singlePrimeBesselTrace i (tupleIdem D.RowIndex c)) :
    D.LocalTracePrice := by
  have hmass (i : Fin 2) : D.singlePrimeBesselTrace i (1-D.goodIdempotentAbove i) ≤
      ((D.b^8)⁻¹/2) * D.filling.sourceDim := by
    classical
    let α : ℝ := (1 + P.q₂ D.towerExp + 2 * card D.RowIndex) / D.levelPrime i
    let good := goodTuples (k:=fun w : D.filling.chosenPlaces i ↦ ResField w.val)
      (P.q₂ D.towerExp) (card D.RowIndex)
    let weight := ((1 - (card D.RowIndex : ℝ)/D.levelPrime i)/(D.levelPrime i : ℝ)^(card D.RowIndex))^D.f
    have h_count : 1-D.f*α-Real.exp (-(9*D.logB)) ≤ (#good:ℝ)*weight :=
      goodTupleWeight_lower α (9 * D.logB) (card_resField_eq_levelPrime _ i)
        (card_chosenPlaces _ i) D.nat_lt_of_hasLogBound D.nat_lt_of_hasLogBound
        (show α≤1 from D.le_of_hasLogBound) le_rfl D.le_of_hasLogBound
    have h_price : D.f * α + Real.exp (-(9*D.logB)) ≤ (D.b^8)⁻¹ / 2 := by
      dsimp [α]; exact D.le_of_hasLogBound
    have hsum := card_nsmul_le_sum good (fun c ↦ D.singlePrimeBesselTrace i (tupleIdem D.RowIndex c))
      (weight * D.filling.sourceDim) (hm i)
    rw [nsmul_eq_mul, ← mul_assoc] at hsum
    have hc : 1-(D.b^8)⁻¹/2 ≤ (#good:ℝ)*weight := by linarith
    have hresult := (mul_le_mul_of_nonneg_right hc
      (show 0 ≤ (D.filling.sourceDim:ℝ) by positivity)).trans hsum
    rw [D.badTrace_eq_sub_sum_labelTrace i]
    change (D.filling.sourceDim:ℝ) - ∑ c ∈ good, _ ≤ _
    linarith only [hresult]
  intro i
  convert hmass i using 1
  unfold singlePrimeBesselTrace
  congr 3

/-- A class-averaged test on the whole Poincaré source is a finite unipotent
character sum when the other rational prime coordinate equals one. -/
theorem singlePrimeBesselTrace_eq_reducedChar {P : Parameters} (D : Data P) (i : Fin 2)
    (x : MonoidAlgebra ℂ (∀ w : D.filling.chosenPlaces i, GL D.RowIndex (ResField w.val))) :
    D.singlePrimeBesselTrace i x = (D.filling.sourceDim : ℝ) *
      (∑ s, x.coeff s * D.filling.reducedChar (Pi.mulSingle i s)).re := by
  unfold singlePrimeBesselTrace
  have hs (s : ∀ w : D.filling.chosenPlaces i, GL D.RowIndex (ResField w.val)) :
      LinearMap.trace ℂ _ (D.filling.besselTranslate (Pi.mulSingle i s)) =
        (D.filling.sourceDim:ℂ) * D.filling.reducedChar (Pi.mulSingle i s) :=
    D.filling.trace_besselTranslate_eq_mul_reducedChar (j:=i+1) (by simp)
  simp only [hs, mul_left_comm (x.coeff _), ← mul_sum]
  simp

set_option maxHeartbeats 600000 in
/-- The only nonnumerical premise here is a set of finite character sums of
the exact good labels. The classical mirabolic computation in the report
proves these bounds outside Lean. -/
theorem localTracePrice_of_reducedCharLabelMass {P : Parameters} (D : Data P)
    (hm : ∀ (i : Fin 2) (c : (w : D.filling.chosenPlaces i) → (ResField w.val)[X]),
      c ∈ goodTuples (P.q₂ D.towerExp) (card D.RowIndex) →
        ((1 - (card D.RowIndex : ℝ)/D.levelPrime i)/(D.levelPrime i : ℝ)^(card D.RowIndex))^D.f
          ≤ (∑ s, (tupleIdem D.RowIndex c).coeff s *
            D.filling.reducedChar (Pi.mulSingle i s)).re) : D.LocalTracePrice := by
  apply D.localTracePrice_of_goodLabelMass
  intro i c hc
  rw [D.singlePrimeBesselTrace_eq_reducedChar]
  rw [mul_comm (D.filling.sourceDim:ℝ)]
  exact mul_le_mul_of_nonneg_right (hm i c hc) (Nat.cast_nonneg _)

end New.Data
