-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.FourierAnalysis.ActualVarianceDirections
noncomputable section
open scoped Classical
namespace New.Data
open Matrix Finset NumberField
open TrackA36.Histogram TrackA36.FixerContrast A32.JointVariance
attribute [local instance low] Fintype.ofFinite
attribute [local instance 2000] TrackA35.Cumulative.Rebuilt.TrackA34.Repriced.New.Data.instIsAdmissibleEFilling
set_option synthInstance.maxHeartbeats 800000
variable {P : Parameters} (D : Data P)
local notation "β" => TrackA35.Cumulative.Rebuilt.TrackA34.Repriced.New.Data.residueWeight D
variable (w₀ : D.filling.chosenPlaces 0) (w₁ : D.filling.chosenPlaces 1) (l : Fin D.shape.n)

def jointOrientationUniform (dual : Bool) : ℝ :=
  inventoryUniform (D.jointPrimeDirection 0 w₀ l dual) (D.jointPrimeDirection 1 w₁ l dual)

def jointOrientationMarginal (dual : Bool) : ℝ :=
  inventoryMarginal (D.jointPrimeDirection 0 w₀ l dual) (D.jointPrimeDirection 1 w₁ l dual) (pairWeight D)

def jointOrientationMixed (dual : Bool) : ℝ :=
  inventoryMixed (D.jointPrimeDirection 0 w₀ l dual) (D.jointPrimeDirection 1 w₁ l dual) (pairWeight D)


theorem jointOrientation_decomposition (dual : Bool) :
    D.jointOrientationHistogram w₀ w₁ l dual=
      D.jointOrientationUniform w₀ w₁ l dual*uniformMean (pairWeight D)+
      D.jointOrientationMarginal w₀ w₁ l dual+D.jointOrientationMixed w₀ w₁ l dual := by
  exact (pair_count_eq_rectangles _ _ _).trans (inventory_decomposition _ _ _)


def jointVarianceUniformCoefficient : ℝ :=
  D.jointHistogramScale w₀ w₁*(D.jointOrientationUniform w₀ w₁ l false+
    D.jointOrientationUniform w₀ w₁ l true)*
    (Fintype.card (PrimeGroup D 0) : ℝ)⁻¹*(Fintype.card (PrimeGroup D 1) : ℝ)⁻¹

def jointVarianceMarginal : ℝ :=
  D.jointHistogramScale w₀ w₁*(D.jointOrientationMarginal w₀ w₁ l false+
    D.jointOrientationMarginal w₀ w₁ l true)

def jointVarianceMixed : ℝ :=
  D.jointHistogramScale w₀ w₁*(D.jointOrientationMixed w₀ w₁ l false+
    D.jointOrientationMixed w₀ w₁ l true)


omit w₀ w₁ l in
theorem joint_pair_uniformMean :
    uniformMean (pairWeight D)=
      (Fintype.card (PrimeGroup D 0) : ℝ)⁻¹*(Fintype.card (PrimeGroup D 1) : ℝ)⁻¹*
        (∑ s : D.filling.ResidueGL,β s) := by
  have hs : (∑ x : PrimeGroup D 0,∑ y : PrimeGroup D 1,pairWeight D x y)=
      ∑ s : D.filling.ResidueGL,β s := by
    rw [←Fintype.sum_prod_type (f:=fun z : PrimeGroup D 0 × PrimeGroup D 1 ↦ pairWeight D z.1 z.2)]
    exact (split D).symm.toEquiv.sum_comp β
  simp only [uniformMean,avg,smul_eq_mul,←mul_sum]
  rw [hs]
  ring

/-- Exact uniform/marginal/mixed decomposition of the frozen J cost.
No marginal-product bound or factorization of the source is asserted. -/
theorem cumulativeJointFixerCost_eq_variance :
    D.cumulativeJointFixerCost w₀ w₁ l=
      D.jointVarianceUniformCoefficient w₀ w₁ l*(∑ s : D.filling.ResidueGL,β s)+
      D.jointVarianceMarginal w₀ w₁ l+D.jointVarianceMixed w₀ w₁ l := by
  rw [D.cumulativeJointFixerCost_eq_histograms]
  simp_rw [D.jointOrientation_decomposition,D.joint_pair_uniformMean]
  unfold jointVarianceUniformCoefficient jointVarianceMarginal jointVarianceMixed
  ring

end New.Data
