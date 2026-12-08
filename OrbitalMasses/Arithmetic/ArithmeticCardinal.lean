-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.Arithmetic.Arithmetic
import OrbitalMasses.OrbitalGeometry.ContrastAllPlaces

noncomputable section
open scoped Classical

namespace TrackA38.CardinalEndpoint
open New Finset Fintype TrackA36.Histogram
open TrackA35.Cumulative.Rebuilt.TrackA34.Repriced.New.Data
attribute [local instance 2000] TrackA35.Cumulative.Rebuilt.TrackA34.Repriced.New.Data.instIsAdmissibleEFilling
attribute [local instance low] Fintype.ofFinite
variable {P : Parameters} (D : Data P)

end TrackA38.CardinalEndpoint
