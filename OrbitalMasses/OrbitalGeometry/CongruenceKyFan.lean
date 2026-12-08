-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.OrbitalGeometry.CongruenceGraph

noncomputable section
open New Module Finset LinearMap Real
open scoped Classical InnerProductSpace
namespace TrackA36.KyFan

variable {S T : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
  [NormedAddCommGroup T] [InnerProductSpace ℂ T] [FiniteDimensional ℂ T]

private abbrev vals (A : S →ₗ[ℂ] T) := A.isSymmetric_adjoint_comp_self.eigenvalues rfl

/-- The trace of the negative part of the normalized Gram operator minus the identity. -/
def lowerLoss (A : S →ₗ[ℂ] T) : ℝ := ∑ i, max (1-vals A i) 0

attribute [local instance 2000] TrackA35.Cumulative.Rebuilt.TrackA34.Repriced.New.Data.instIsAdmissibleEFilling


end TrackA36.KyFan
