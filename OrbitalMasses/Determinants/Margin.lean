-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.FourierAnalysis.Spectral

noncomputable section
open scoped Classical
open New Finset TrackA39
open TrackA35.Cumulative.Rebuilt.TrackA34.Repriced.New.Data
namespace TrackA40.Margin
attribute [local instance 2000] TrackA35.Cumulative.Rebuilt.TrackA34.Repriced.New.Data.instIsAdmissibleEFilling
attribute [local instance low] Fintype.ofFinite
variable {P : Parameters} (D : Data P)
def budget := capacity D (operatingLoss D) * D.filling.mainSecondMoment

end TrackA40.Margin
