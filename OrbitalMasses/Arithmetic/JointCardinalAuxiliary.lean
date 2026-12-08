-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.FourierAnalysis.JointVarianceAuxiliary
import OrbitalMasses.Determinants.JointUniformCoefficient
noncomputable section
open scoped Classical
namespace New.Data
open Matrix Finset NumberField Module
attribute [local instance low] Fintype.ofFinite
attribute [local instance 2000] TrackA35.Cumulative.Rebuilt.TrackA34.Repriced.New.Data.instIsAdmissibleEFilling
set_option synthInstance.maxHeartbeats 800000
variable {P : Parameters} (D : Data P)
local notation "β" => TrackA35.Cumulative.Rebuilt.TrackA34.Repriced.New.Data.residueWeight D
local notation "L" => TrackA35.Cumulative.Rebuilt.TrackA34.Repriced.New.Data.scaledPoincare D
variable (w₀ : D.filling.chosenPlaces 0) (w₁ : D.filling.chosenPlaces 1)

end New.Data
