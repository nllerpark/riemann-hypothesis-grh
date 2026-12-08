-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.Arithmetic.JointCardinalAuxiliary
import OrbitalMasses.IntegralGeometry.NonzeroTotal
noncomputable section
open scoped Classical
namespace New.Data
open Matrix Finset NumberField A32.NonzeroConsumer A32.UniformCardinal
attribute [local instance low] Fintype.ofFinite
attribute [local instance 2000] TrackA35.Cumulative.Rebuilt.TrackA34.Repriced.New.Data.instIsAdmissibleEFilling
set_option synthInstance.maxHeartbeats 800000
variable {P : Parameters} (D : Data P)


theorem jointKernelFactor_mem_unit_interval (l : Fin D.shape.n) :
    D.cumulativeJointKernelFactor l ∈ Set.Icc (0:ℝ) 1 := by
  have h₀ : 1 ≤ (D.levelPrime 0:ℝ) := by exact_mod_cast (D.levelPrime_prime 0).one_le
  have h₁ : 1 ≤ (D.levelPrime 1:ℝ) := by exact_mod_cast (D.levelPrime_prime 1).one_le
  have hp₀ : 0 < (D.levelPrime 0:ℝ) := by linarith
  have hp₁ : 0 < (D.levelPrime 1:ℝ) := by linarith
  constructor
  · exact mul_nonneg (factor_nonneg h₀ l.val) (factor_nonneg h₁ l.val)
  · exact (mul_le_mul_of_nonneg_left (factor_le_one hp₁ l.val)
      (factor_nonneg h₀ l.val)).trans (by simpa using factor_le_one hp₀ l.val)

end New.Data
