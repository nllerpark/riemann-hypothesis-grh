-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import New.Reduction.Data.Sizes

namespace New.Data
variable {P : Parameters} (D : Data P)

/-- Per missing target dimension: norm cost of good projection, definite lifted auxiliary
form and height of the inverse twisting scalar squared. -/
noncomputable def completionHeight : ℝ := D.x^99 + D.x^75 * D.b + D.b

theorem completionHeight_pos : 0 < D.completionHeight := by
  unfold completionHeight
  positivity


end New.Data
