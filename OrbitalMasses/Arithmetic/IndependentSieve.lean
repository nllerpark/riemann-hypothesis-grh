-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.OrbitalGeometry.RelativeOrbitalSupply
import OrbitalMasses.OrbitalGeometry.OrbitalRelative

noncomputable section
namespace TrackA42.Orbital
open New New.Filling NumberField Matrix Finset Fintype Floors Subgroup IntegralPlace MeasureTheory PlaceData
open Valued WithZero
open scoped Classical ENNReal
set_option maxHeartbeats 3000000
attribute [local instance low] Fintype.ofFinite

variable {E : Type} {𝔰 : Shape} [Field E] [CMType E] {S : Filling E 𝔰}
  {T : Finset (FinPlace E)} [T.StarStable] [P : IntegralPlace (LocProd T)]
  {F : PlaceData (Fin (𝔰.k-(6*𝔰.ϱ+13))) (S.latticeMiddle (LocProd T)) (𝔰.ϱ+1+2*𝔰.ϱ+5)}

end TrackA42.Orbital
