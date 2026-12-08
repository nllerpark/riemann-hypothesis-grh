-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.Arithmetic.Arithmetic
import OrbitalMasses.Determinants.CenteredPriceConsumer
import OrbitalMasses.Determinants.ActualUniformGeometric

noncomputable section
open scoped Classical
namespace TrackA39.Energy
open New Finset Fintype TrackA36.Histogram TrackA38
open TrackA35.Cumulative.Rebuilt.TrackA34.Repriced.New.Data
attribute [local instance 2000] TrackA35.Cumulative.Rebuilt.TrackA34.Repriced.New.Data.instIsAdmissibleEFilling
attribute [local instance low] Fintype.ofFinite
variable {P : Parameters} (D : Data P)
local notation "β" => residueWeight D
variable (w₀ : D.filling.chosenPlaces 0) (w₁ : D.filling.chosenPlaces 1)

def common (l : Fin D.shape.n) : ℝ :=
  D.cumulativePairIncidenceCost 0 w₀ l+D.cumulativePairIncidenceCost 1 w₁ l+D.jointVarianceMarginal w₀ w₁ l

def cap (b : ℝ) (l : Fin D.shape.n) : ℝ :=
  D.jointVarianceUniformCoefficient w₀ w₁ l*((card (PrimeGroup D 0):ℝ)*(card (PrimeGroup D 1):ℝ))*(2*b)+
  Contrast.mixedAt D w₀ w₁ (fun x y ↦ max (pairWeight D x y-b) 0) l

def exceptional (c : ℝ) : ℝ :=
  Arithmetic.witnessed D+c*(Exceptional.singularCount D:ℝ)+Exceptional.tail D c

end TrackA39.Energy
