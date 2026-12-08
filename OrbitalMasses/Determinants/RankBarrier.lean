-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.Determinants.Dimension
import OrbitalMasses.Determinants.TraceBudget

noncomputable section
open scoped Classical InnerProductSpace
open New Finset Fintype Module LinearMap TrackA39 TrackA38.Region
open TrackA35.Cumulative.Rebuilt.TrackA34.Repriced.New.Data
open TrackA36.Orbit.Actual TrackA40.Dimension
namespace TrackA40.RankBarrier
attribute [local instance 2000] TrackA35.Cumulative.Rebuilt.TrackA34.Repriced.New.Data.instIsAdmissibleEFilling
attribute [local instance low] Fintype.ofFinite
variable {P : Parameters} (D : Data P)
local instance : Fintype D.chosenGL := Fintype.ofFinite _

end TrackA40.RankBarrier
