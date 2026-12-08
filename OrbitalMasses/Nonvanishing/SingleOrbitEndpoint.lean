-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.Nonvanishing.CoverEndpoint
import OrbitalMasses.OrbitalGeometry.SingleOrbitShells

/-!
# Single-Orbit Priced Cover and Dirichlet L-Function Nonvanishing

Constructs the priced denominator cover for each admissible Hermitian datum from
the single-orbit valuation-tuple shell estimates, and deduces right-half-plane
nonvanishing of Dirichlet L-functions, the Generalized Riemann Hypothesis, and
the Riemann Hypothesis.
-/

noncomputable section
namespace OrbitalMasses.Nonvanishing
open New New.Filling New.Floors New.Floors.IntegralPlace
open scoped Classical ENNReal
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1600000

/-- For every admissible Hermitian datum, the single-orbit local orbital mass supply
yields a priced denominator cover. -/
theorem priced_cover (P : Parameters) (D : Data P) :
    @Filling.A43Cover.Priced _ _ _ _ _ D.filling
      (TrackA35.Cumulative.Rebuilt.TrackA34.Repriced.New.Data.instIsAdmissibleEFilling D) := by
  let _ := TrackA35.Cumulative.Rebuilt.TrackA34.Repriced.New.Data.instIsAdmissibleEFilling D
  exact Filling.A43Cover.of_exact_complement
    (TrackA43.Auxiliary.exact_complement D (OrbitalMasses.SingleOrbit.local_supply D))


/-- Generalized Riemann Hypothesis for all Dirichlet L-functions in the critical strip. -/
theorem grh : DirichletLZerosOnLine :=
  TrackA43.CoverEndpoint.grh priced_cover

/-- The Riemann Hypothesis, as stated in Mathlib (`RiemannHypothesis`). -/
theorem rh : RiemannHypothesis :=
  TrackA43.CoverEndpoint.rh priced_cover

end OrbitalMasses.Nonvanishing
