-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.OrbitalGeometry.CumulativeMass

noncomputable section
open New Finset Module Complex LinearMap
open scoped InnerProductSpace
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 800000
namespace TrackA36.Orbit

variable {S T : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
  [NormedAddCommGroup T] [InnerProductSpace ℂ T] [FiniteDimensional ℂ T]
variable {G : Type} [Group G] [Fintype G]

/-- Unnormalized sum of orbit frame operators in Hilbert–Schmidt coordinates. -/
def orbitSum (ρ : Representation ℂ G T) (A : S →ₗ[ℂ] T) :=
  ∑ s : G, hilbertSchmidtVector ((ρ s ∘ₗ A) ∘ₗ (ρ s ∘ₗ A).adjoint)

namespace Actual
open TrackA35.Cumulative.Rebuilt.TrackA34.Repriced.New.Data
attribute [local instance 2000] TrackA35.Cumulative.Rebuilt.TrackA34.Repriced.New.Data.instIsAdmissibleEFilling
attribute [local instance low] Fintype.ofFinite
variable {P : Parameters} (D : Data P)
local instance : Fintype D.chosenGL := Fintype.ofFinite _

def jointFrame := orbitSum (D.principalRep (D.spaceY 0)) (scaledPoincare D)
def goodProjector := hilbertSchmidtVector (orthoProj D.targetForms)
def goodTrace := (⟪goodProjector D,jointFrame D⟫_ℂ).re
def residual := jointFrame D - ((goodTrace D / D.targetDim):ℝ) • goodProjector D

end Actual
end TrackA36.Orbit
