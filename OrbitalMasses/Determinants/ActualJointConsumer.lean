-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.OrbitalGeometry.ActualJointIncidence
noncomputable section
open scoped Classical
namespace New.Data
open Matrix Complex Finset Fintype Filling NumberField Real
open A32.JointKernel A32.NonzeroConsumer
attribute [local instance low] Fintype.ofFinite
attribute [local instance 2000] TrackA35.Cumulative.Rebuilt.TrackA34.Repriced.New.Data.instIsAdmissibleEFilling
variable {P : Parameters} (D : Data P)
local notation "β" => TrackA35.Cumulative.Rebuilt.TrackA34.Repriced.New.Data.residueWeight D
local notation "L" => TrackA35.Cumulative.Rebuilt.TrackA34.Repriced.New.Data.scaledPoincare D
local notation "C" => TrackA35.Cumulative.Rebuilt.TrackA35.Sparse.New.Data.rootDirectionCost D

def cumulativeJointKernelFactor (l : Fin D.shape.n) : ℝ :=
  factor (D.levelPrime 0 : ℝ) l.val*factor (D.levelPrime 1 : ℝ) l.val

def cumulativeJointKernelDenom : ℝ := ((D.levelPrime 0 : ℝ)-1)*((D.levelPrime 1 : ℝ)-1)

def cumulativeJointMinorCost (w₀ : D.filling.chosenPlaces 0) (w₁ : D.filling.chosenPlaces 1)
    (l : Fin D.shape.n) : ℝ := D.cumulativePairIncidenceCost 0 w₀ l+
      D.cumulativePairIncidenceCost 1 w₁ l+D.cumulativeJointFixerCost w₀ w₁ l


/-- Zero order contributes no joint self-mass charge. -/
theorem a32_joint_factor_sum_le :
    (∑ l : Fin D.shape.n,D.cumulativeJointKernelFactor l) ≤ (D.shape.n : ℝ)-1 := by
  have hp₀ : 1 ≤ (D.levelPrime 0 : ℝ) := by exact_mod_cast (D.levelPrime_prime 0).one_le
  have hp₀' : 0 < (D.levelPrime 0 : ℝ) := by linarith
  have hp₁ : 0 < (D.levelPrime 1 : ℝ) := by exact_mod_cast (D.levelPrime_prime 1).pos
  have hprod (l : Fin D.shape.n) : D.cumulativeJointKernelFactor l ≤ 1 := by
    dsimp [cumulativeJointKernelFactor]
    calc _ ≤ factor (D.levelPrime 0 : ℝ) l.val*1 :=
        mul_le_mul_of_nonneg_left (factor_le_one hp₁ l.val) (factor_nonneg hp₀ l.val)
      _ ≤ 1 := by simpa using factor_le_one hp₀' l.val
  change (∑ l : Fin (D.shape.ϱ+1),D.cumulativeJointKernelFactor l) ≤ ((D.shape.ϱ+1 : ℕ) : ℝ)-1
  rw [Fin.sum_univ_succ]
  have hz : D.cumulativeJointKernelFactor 0=0 := by simp [cumulativeJointKernelFactor]
  rw [hz,zero_add]
  calc _ ≤ ∑ _l : Fin D.shape.ϱ,(1 : ℝ) := Finset.sum_le_sum fun l _ => hprod l.succ
    _ = _ := by simp

end New.Data
