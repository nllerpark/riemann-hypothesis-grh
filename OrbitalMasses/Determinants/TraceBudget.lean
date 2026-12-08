-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.OrbitalGeometry.Orbit

noncomputable section
open New Finset Module LinearMap
open scoped InnerProductSpace
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 800000
namespace TrackA36.TraceBudget
variable {S T : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
  [NormedAddCommGroup T] [InnerProductSpace ℂ T] [FiniteDimensional ℂ T]
variable {G : Type} [Group G] [Fintype G]


open Orbit.Actual TrackA35.Cumulative.Rebuilt.TrackA34.Repriced.New.Data
attribute [local instance 2000] TrackA35.Cumulative.Rebuilt.TrackA34.Repriced.New.Data.instIsAdmissibleEFilling
attribute [local instance low] Fintype.ofFinite
variable {P : Parameters} (D : Data P)
local instance : Fintype D.chosenGL := Fintype.ofFinite _

end TrackA36.TraceBudget
