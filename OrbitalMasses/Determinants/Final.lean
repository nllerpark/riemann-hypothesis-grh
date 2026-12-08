-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.Determinants.Source
import New.A31.FlagSixth
import New.A31.ZeroExclusion

noncomputable section
namespace TrackA34
open New Finset Fintype Real
open scoped Classical

/-- Replaces the finite conductor-shell branch at its actual final consumer.
The other conjunct retains the historical witnessed and exceptional mass bounds. -/
theorem rawSixth {P : Parameters} (D : Data P) :
    D.RawSupply ((2000001/1000000 : ℝ)/D.b^6) := by
  let := Fintype.ofFinite D.chosenGL
  have hd : D.localCountPrice ≤ 1 := by unfold Data.localCountPrice; exact D.le_of_hasLogBound
  have hs := (Real.sqrt_le_sqrt (show D.localCountPrice/2 ≤ 1 by linarith)).trans_eq Real.sqrt_one
  have htail : (2+4*√(D.localCountPrice/2))/D.b^15 ≤ 6/D.b^15 :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hcost : D.localCountPrice+6/D.b^15 ≤ (2000001/1000000 : ℝ)/D.b^6 := by
    unfold Data.localCountPrice
    exact D.le_of_hasLogBound
  exact ⟨D.projectedSource_half_count.mono ((add_le_add le_rfl htail).trans hcost),
    D.raw_second_sixth.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (add_le_add_right D.jointSixthPrice_le 1) (sq_nonneg _))
        (by positivity))⟩

theorem rawFive : TrackA31.RawFive := by
  intro P D
  let := Fintype.ofFinite D.chosenGL
  have h := rawSixth D
  have he : (2000001/1000000:ℝ)/D.b^6 ≤ 5/D.b^4 := D.le_of_hasLogBound
  exact ⟨h.1.mono he, h.2.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (add_le_add_right he 1) (sq_nonneg _)) (by positivity))⟩

/-- Closed historical arithmetic route with the finite source replacement. -/
theorem LFunction_ne_zero_of_half_lt_re : DirichletLNonvanishingRightOfHalf :=
  TrackA31.grh_of_raw_box_portfolio rawFive

theorem riemannHypothesis : RiemannHypothesis :=
  New.zeta_zeros_on_line LFunction_ne_zero_of_half_lt_re

theorem riemannZeta_eq_zero_re : RiemannZetaZerosOnLine := riemannHypothesis

theorem LFunction_eq_zero_re : DirichletLZerosOnLine :=
  New.zeros_on_line LFunction_ne_zero_of_half_lt_re

theorem LFunction_eq_zero_re_of_isPrimitive : PrimitiveDirichletLZerosOnLine :=
  fun N _ χ _ ↦ LFunction_eq_zero_re N χ

end TrackA34
