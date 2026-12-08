-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.Determinants.CenteredIdentityPrice
import OrbitalMasses.FourierAnalysis.JointVarianceConsumer
noncomputable section
open scoped Classical InnerProductSpace
namespace New.Data
open Matrix Finset NumberField Module LinearMap
open TrackA36.Histogram TrackA36.FixerContrast TrackA36.FixerPrice A32.JointVariance A32.CenteredIdentity
attribute [local instance low] Fintype.ofFinite
attribute [local instance 2000] TrackA35.Cumulative.Rebuilt.TrackA34.Repriced.New.Data.instIsAdmissibleEFilling
set_option synthInstance.maxHeartbeats 800000
variable {P : Parameters} (D : Data P)
local notation "β" => TrackA35.Cumulative.Rebuilt.TrackA34.Repriced.New.Data.residueWeight D

/-- Exact Gram kernel of the cumulative Poincare source, with real inner product
obtained by restricting the complex Hilbert--Schmidt scalar field. -/
theorem centered_actual_gram (x x' : PrimeGroup D 0) (y y' : PrimeGroup D 1) :
    (inner ℂ (actualVec D ((split D).symm (x,y)))
      (actualVec D ((split D).symm (x',y')))).re=pairWeight D (x⁻¹*x') (y⁻¹*y') := by
  rw [actualVec,actualVec,inner_hilbertSchmidtVector_translate D.inner_levelRepresentation]
  unfold pairWeight
  have h : ((x⁻¹*x',y⁻¹*y') : PrimeGroup D 0 × PrimeGroup D 1)=(x,y)⁻¹*(x',y') := rfl
  change β (((split D).symm (x,y))⁻¹*(split D).symm (x',y')) = _
  apply congrArg β
  rw [h,map_mul (split D).symm,map_inv (split D).symm]

variable (w₀ : D.filling.chosenPlaces 0) (w₁ : D.filling.chosenPlaces 1) (l : Fin D.shape.n)

end New.Data
