-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.OrbitalGeometry.CumulativePairIncidence
import OrbitalMasses.OrbitalGeometry.AuxiliaryMinkowskiConsumer
noncomputable section
open scoped Classical
namespace A32.NonzeroConsumer

def factor (p : ℝ) (l : ℕ) : ℝ := (p^l-1)/p^l

@[simp] theorem factor_zero (p : ℝ) : factor p 0 = 0 := by simp [factor]

theorem factor_nonneg {p : ℝ} (hp : 1 ≤ p) (l : ℕ) : 0 ≤ factor p l := by
  exact div_nonneg (sub_nonneg.mpr (one_le_pow₀ hp)) (by positivity)

theorem factor_le_one {p : ℝ} (hp : 0 < p) (l : ℕ) : factor p l ≤ 1 := by
  apply (div_le_one (by positivity : 0 < p^l)).mpr
  linarith
end A32.NonzeroConsumer

namespace New.Data
open Matrix Complex Finset Fintype Filling NumberField Real
open A32.NonzeroConsumer
attribute [local instance low] Fintype.ofFinite
attribute [local instance 2000] TrackA35.Cumulative.Rebuilt.TrackA34.Repriced.New.Data.instIsAdmissibleEFilling
variable {P : Parameters} (D : Data P)
local notation "β" => TrackA35.Cumulative.Rebuilt.TrackA34.Repriced.New.Data.residueWeight D
local notation "C" => TrackA35.Cumulative.Rebuilt.TrackA35.Sparse.New.Data.rootDirectionCost D

end New.Data
