-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.Arithmetic.Exceptional
import OrbitalMasses.Arithmetic.JointDirectionCardinal

noncomputable section
open scoped Classical
namespace TrackA38.ContrastHaar
open New Fintype Finset Matrix MulAction NumberField
attribute [local instance low] Fintype.ofFinite
attribute [local instance 2000] TrackA35.Cumulative.Rebuilt.TrackA34.Repriced.New.Data.instIsAdmissibleEFilling
set_option maxHeartbeats 3000000
variable {n m F : Type} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
  [Field F] [Fintype F] [DecidableEq F]

variable {P : Parameters} (D : Data P)


end TrackA38.ContrastHaar
