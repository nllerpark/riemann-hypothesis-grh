-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.Nonvanishing.SingleOrbitEndpoint

/-!
# Generalized Riemann Hypothesis for Dirichlet L-Functions

Public theorem declarations for the nonvanishing of Dirichlet L-functions in the
open half-plane `Re(s) > 1/2` and the resulting critical-line statement in the
open critical strip `0 < Re(s) < 1`.

These statements use Mathlib's `DirichletCharacter.LFunction` via the terminal
predicates in `Statements`.
-/

namespace OrbitalMasses


/-- **Generalized Riemann Hypothesis.**
For every positive modulus `N`, every Dirichlet character `χ` modulo `N`, and every
complex number `s` with `0 < s.re < 1`, if `DirichletCharacter.LFunction χ s = 0`,
then `s.re = 1 / 2`. -/
theorem generalizedRiemannHypothesis : DirichletLZerosOnLine :=
  OrbitalMasses.Nonvanishing.grh


end OrbitalMasses
