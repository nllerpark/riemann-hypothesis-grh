-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import New.A31.ShellLocal
import New.A31.SourcePrice

/-! Per-prime target price paid directly from the exact good tuple count. -/
noncomputable section
namespace New.Data
open Matrix Complex Finset Fintype NumberField Floors Polynomial Filling
open scoped Classical
attribute [local instance low] Fintype.ofFinite
variable {P : Parameters} (D : Data P)

/-- The chosen admissible datum has room for this exponent in the Green-label count. -/
def localCountPrice : ℝ := Real.exp (-((1236/125:ℝ)*D.logB))

def tupleCountLoss (i : Fin 2) (L : ℝ) : ℝ :=
  D.f*((1+P.q₂ D.towerExp+2*card D.RowIndex)/D.levelPrime i)+Real.exp (-L)

theorem tupleCountLoss_le (i : Fin 2) :
    D.tupleCountLoss i (10*D.logB) ≤ D.localCountPrice/4 := by
  unfold tupleCountLoss localCountPrice
  exact D.le_of_hasLogBound


/-- Sharpened unconditional regular Plancherel price using the real datum. -/
theorem regularBadShare_countPrice (i : Fin 2) :
    ((1-D.goodIdempotentAbove i).coeff 1).re ≤ D.localCountPrice/4 := by
  refine (re_coeff_one_sub_sum_tupleIdem_le (q:=D.levelPrime i) _ (10*D.logB)
    (card_resField_eq_levelPrime _ i) rfl (card_chosenPlaces _ i)
    D.nat_lt_of_hasLogBound D.nat_lt_of_hasLogBound
    (show (1+P.q₂ D.towerExp+2*card D.RowIndex:ℝ)/D.levelPrime i ≤ 1 from D.le_of_hasLogBound)
    le_rfl D.le_of_hasLogBound).trans (D.tupleCountLoss_le i)


end New.Data
