-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic

noncomputable section
open Finset
namespace TrackA36.Cycle
variable {I V : Type*} [Fintype I] [Fintype V] [DecidableEq V]

def divergence (left right : I → V) (x : I → ℝ) (v : V) :=
  (∑ i, if left i = v then x i else 0) - ∑ i, if right i = v then x i else 0

section Probes
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
open scoped InnerProductSpace

end Probes
end TrackA36.Cycle
