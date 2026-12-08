-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.OrbitalGeometry.RegionTerminal

noncomputable section
namespace TrackA38.Region
open Portfolio.SPADESHS Module LinearMap Submodule Finset Real
set_option maxHeartbeats 1800000

/-- Exponent in the finite terminal overshoot relative to the permitted missing share. -/
def gamma : ℝ := 14999999999/10000000000

theorem component_bounds {a m v : ℝ} (ha : 0≤a) (ha1 : a<1) (hm : 0≤ m)
    (hv : v≤1/2) (h : deficit a m ≤ v) : 0≤deficit a m ∧ a≤2*v ∧ m≤2*v := by
  have hp : 0<1+m := by linarith
  have heq : (1-deficit a m)*(1+m)=(1-a)^2 := by dsimp [deficit]; field_simp; ring
  have hle : a ≤ deficit a m := by
    rw [deficit,le_sub_comm,div_le_iff₀ hp]
    nlinarith only [mul_nonneg (show 0≤1-a by linarith) (show 0≤ m+a by linarith)]
  have hsq : (1-a)^2≤1 := by nlinarith only [mul_nonneg ha (show 0≤2-a by linarith)]
  have hprod := mul_le_mul_of_nonneg_right (sub_le_sub_left h 1) hp.le
  refine ⟨ha.trans hle,by linarith,?_⟩
  nlinarith only [heq,hsq,hprod,mul_nonneg hm (show 0≤1/2-v by linarith)]

variable {I V W : Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
  [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W] [Nontrivial V]


end TrackA38.Region
