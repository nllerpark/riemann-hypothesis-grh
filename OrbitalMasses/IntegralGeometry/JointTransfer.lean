-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.OrbitalGeometry.Orbit
import OrbitalMasses.OrbitalGeometry.Cycle
import OrbitalMasses.OrbitalGeometry.CongruenceKyFan

noncomputable section
open New Finset Module LinearMap
open scoped InnerProductSpace
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 800000
namespace TrackA36.Joint
variable {I V H : Type*} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H]


open TrackA35.Cumulative.Rebuilt.TrackA34.Repriced.New.Data
open TrackA36.Orbit.Actual
attribute [local instance 2000] TrackA35.Cumulative.Rebuilt.TrackA34.Repriced.New.Data.instIsAdmissibleEFilling
attribute [local instance low] Fintype.ofFinite
variable {P : Parameters} (D : Data P)
local instance : Fintype D.chosenGL := Fintype.ofFinite _

abbrev FrameSpace := PiLp 2 fun _ : Fin (finrank ℂ (D.principalForms (D.spaceY 0))) ↦
   D.principalForms (D.spaceY 0)


end TrackA36.Joint
