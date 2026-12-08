-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Group.AddChar
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic

namespace TrackA35.CN

open Finset

/-- The exact normalizing constant P_k/P_{k+l} of the Schur multiplier. -/
noncomputable def schurPrice (q : ℝ) (k l : ℕ) : ℝ :=
  (∏ j ∈ range l, (1 - q⁻¹^(k+1+j)))⁻¹

end TrackA35.CN
