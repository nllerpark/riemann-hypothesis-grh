-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.IntegralGeometry.JointTransfer
import OrbitalMasses.OrbitalGeometry.OrbitalMass
import OrbitalMasses.Arithmetic.DensityAsymptotic

noncomputable section
open New Finset Module LinearMap
open scoped InnerProductSpace
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 800000
namespace TrackA36.Endpoints
open TrackA35.Cumulative.Rebuilt.TrackA34.Repriced.New.Data Orbit.Actual
attribute [local instance 2000] TrackA35.Cumulative.Rebuilt.TrackA34.Repriced.New.Data.instIsAdmissibleEFilling
attribute [local instance low] Fintype.ofFinite
variable {P : Parameters} (D : Data P)
local instance : Fintype D.chosenGL := Fintype.ofFinite _

/-- Consecutive finite labels suffice for every finite charge graph. The full
cost is checked at the actual projected trace and at the cumulative source scale. -/
structure JointEvidence where
  target_pos : 0<D.targetDim
  edges : ℕ
  vertices : ℕ
  probes : Fin edges → Joint.FrameSpace D
  prices : Fin edges → ℝ
  pos : ∀ i,0<prices i
  gram : ∀ i j, (inner ℂ (probes i) (probes j)).re = if i=j then prices i else 0
  left : Fin edges → Fin vertices
  right : Fin edges → Fin vertices
  flow : Fin edges → ℝ
  tree : Finset (Fin edges)
  potential : Fin vertices → ℝ
  near : KyFan.lowerLoss ((D.principalRep (D.spaceY 0)).asAlgebraHom D.e₀ ∘ₗ scaledPoincare D)
    ≤ (D.x^63)⁻¹/4 * (finrank ℂ (EuclideanSpace ℂ (D.filling.Classes × D.filling.BesselCoord)):ℝ)
  sameMargins : Cycle.divergence left right (fun i ↦ (inner ℂ (probes i) (residual D)).re) =
    Cycle.divergence left right flow
  support : ∀ i ∉ tree, flow i=0
  integrate : ∀ i ∈ tree, (inner ℂ (probes i) (residual D)).re=prices i*(potential (left i)-potential (right i))
  budget : let x := fun i ↦ (inner ℂ (probes i) (residual D)).re
           goodTrace D^2 + D.targetDim*((∑ i ∈ tree,flow i^2/prices i) +
             (∑ i ∈ treeᶜ,(x i-prices i*(potential (left i)-potential (right i)))^2/prices i) +
             ‖residual D-∑ i,(x i/prices i) • probes i‖^2) ≤
             (Fintype.card D.chosenGL:ℝ)^2*((1+(D.x^63)⁻¹/4)*D.filling.sourceDim^2)


abbrev PublishedSieve := ∀ e : ℝ, 0<e → ∃ C : ℝ, 0≤C ∧ Density.primeQuadraticSieve e C

end TrackA36.Endpoints
