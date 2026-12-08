-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.OrbitalGeometry.RegionComparison

noncomputable section
namespace TrackA39.Region
open TrackA38.Region
open New
set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.instances false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 800000
open TrackA35.Cumulative.Rebuilt.TrackA34.Repriced.New.Data
attribute [local instance 2000] TrackA35.Cumulative.Rebuilt.TrackA34.Repriced.New.Data.instIsAdmissibleEFilling
open Module Finset LinearMap Submodule Real Filling Fintype Function MonoidAlgebra Representation
open scoped Classical
variable {P : Parameters} (D : Data P)

structure Feasible (a m : ℝ) : Prop where
  loss_nonneg : 0≤a
  loss_lt_one : a<1
  moment_nonneg : 0≤ m
  budget : deficit a m + (D.x^63)⁻¹*overshoot D.logX+2*ramification D ≤ (D.x^63)⁻¹

end TrackA39.Region
