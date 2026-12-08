-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.FourierAnalysis.ActualVarianceDecomposition
noncomputable section
open scoped Classical
namespace New.Data
open Matrix Finset NumberField Module
open A32.NonzeroConsumer
attribute [local instance low] Fintype.ofFinite
attribute [local instance 2000] TrackA35.Cumulative.Rebuilt.TrackA34.Repriced.New.Data.instIsAdmissibleEFilling
set_option synthInstance.maxHeartbeats 800000
variable {P : Parameters} (D : Data P)
local notation "β" => TrackA35.Cumulative.Rebuilt.TrackA34.Repriced.New.Data.residueWeight D
local notation "L" => TrackA35.Cumulative.Rebuilt.TrackA34.Repriced.New.Data.scaledPoincare D
variable (w₀ : D.filling.chosenPlaces 0) (w₁ : D.filling.chosenPlaces 1)

/-- Exact remaining coefficient after absorbing only the uniform part of C01. -/
def jointVarianceCoefficient : ℝ := D.cumulativeJointKernelDenom-
  ∑ l : Fin D.shape.n,D.cumulativeJointKernelFactor l*(1+D.jointVarianceUniformCoefficient w₀ w₁ l)

def jointVarianceMeasuredPrice : ℝ :=
  ∑ l : Fin D.shape.n,D.cumulativeJointKernelFactor l*
    (D.cumulativePairIncidenceCost 0 w₀ l+D.cumulativePairIncidenceCost 1 w₁ l+
      D.jointVarianceMarginal w₀ w₁ l+D.jointVarianceMixed w₀ w₁ l)


/-- Positivity reduces to an exact uniform-volume connector, rather than an
additional arithmetic estimate. The connector itself is kept explicit. -/
theorem a32_joint_variance_coefficient_pos_of_uniform_le_one
    (hU : ∀ l : Fin D.shape.n,D.jointVarianceUniformCoefficient w₀ w₁ l ≤ 1) :
    0 < D.jointVarianceCoefficient w₀ w₁ := by
  have hp₀ : 1 ≤ (D.levelPrime 0 : ℝ) := by exact_mod_cast (D.levelPrime_prime 0).one_le
  have hp₁ : 1 ≤ (D.levelPrime 1 : ℝ) := by exact_mod_cast (D.levelPrime_prime 1).one_le
  have hs : (∑ l : Fin D.shape.n,D.cumulativeJointKernelFactor l*
      (1+D.jointVarianceUniformCoefficient w₀ w₁ l)) ≤
      2*(∑ l : Fin D.shape.n,D.cumulativeJointKernelFactor l) := by
    rw [mul_sum]
    apply sum_le_sum
    intro l _
    have hg : 0 ≤ D.cumulativeJointKernelFactor l :=
      mul_nonneg (factor_nonneg hp₀ l.val) (factor_nonneg hp₁ l.val)
    nlinarith only [mul_le_mul_of_nonneg_left (hU l) hg]
  have hn : (D.shape.n : ℝ) ≤ D.b := D.filling.succ_le_b
  have hp : 2*D.b < (D.levelPrime 0 : ℝ) := D.lt_of_hasLogBound
  have hp₂ : (2 : ℝ) ≤ D.levelPrime 1 := by exact_mod_cast (D.levelPrime_prime 1).two_le
  have hd : (D.levelPrime 0 : ℝ)-1 ≤ D.cumulativeJointKernelDenom := by
    dsimp [cumulativeJointKernelDenom]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hp₀) (show 0 ≤ (D.levelPrime 1 : ℝ)-2 by linarith)]
  dsimp only [jointVarianceCoefficient]
  linarith [D.a32_joint_factor_sum_le]

end New.Data
