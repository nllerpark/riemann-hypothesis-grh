-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.GeneralizedRiemannHypothesis

/-!
# The Riemann Hypothesis

Public theorem declarations for the Riemann Hypothesis, deduced from the
Generalized Riemann Hypothesis for Dirichlet L-functions at modulus `1`.

The primary declaration `OrbitalMasses.riemannHypothesis` has type
`RiemannHypothesis` from Mathlib (`Mathlib.NumberTheory.LSeries.RiemannZeta`).
-/

namespace OrbitalMasses

/-- **The Riemann Hypothesis**, as stated in Mathlib (`RiemannHypothesis`). -/
theorem riemannHypothesis : RiemannHypothesis :=
  OrbitalMasses.Nonvanishing.rh


end OrbitalMasses
