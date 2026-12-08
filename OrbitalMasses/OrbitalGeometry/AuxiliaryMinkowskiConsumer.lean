-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.OrbitalGeometry.CumulativeMass

/-! Actual histogram composition with an exact square-root budget. The old
fixed Young allocation is retained as a consequence. All arithmetic premises
remain explicit, and the current cumulative mass instance is selected. -/
noncomputable section
open scoped Classical
namespace New.Data
open Finset Fintype Matrix Filling Real InnerProductSpace Module
attribute [local instance low] Fintype.ofFinite
attribute [local instance 2000] TrackA35.Cumulative.Rebuilt.TrackA34.Repriced.New.Data.instIsAdmissibleEFilling
variable {P : Parameters} (D : Data P)

end New.Data
