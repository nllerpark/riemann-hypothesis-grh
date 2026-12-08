-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.OrbitalGeometry.FixerPrice
import OrbitalMasses.OrbitalGeometry.FixerContrast

noncomputable section
open Finset New Module LinearMap Matrix NumberField
open scoped Classical
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 800000
namespace TrackA36.Histogram
attribute [local instance low] Fintype.ofFinite
attribute [local instance 2000] TrackA35.Cumulative.Rebuilt.TrackA34.Repriced.New.Data.instIsAdmissibleEFilling
open TrackA35.Cumulative.Rebuilt.TrackA34.Repriced.New.Data
variable {P : Parameters} (D : Data P)
local instance : Fintype D.filling.ResidueGL := Fintype.ofFinite _
variable {I J : Type} [Fintype I] [Fintype J]

/-- Fixing an image direction, in the direct or contragredient representation
at a chosen ramified place; the other coordinates are unrestricted. -/
def direction (i : Fin 2) (w : D.filling.chosenPlaces i) (dual : Bool)
    (z : D.shape.BesselIndex → ResField w.val) : Subgroup D.filling.ResidueGL :=
  let π : D.filling.ResidueGL →* GL D.shape.BesselIndex (ResField w.val) :=
    MonoidHom.mk' (fun s ↦ s i w) (by simp)
  (MulAction.stabilizer (GL D.shape.BesselIndex (ResField w.val)) z).comap
    (if dual then invTransposeGL.toMonoidHom.comp π else π)

theorem mem_direction (i : Fin 2) (w : D.filling.chosenPlaces i) (dual : Bool)
    (z : D.shape.BesselIndex → ResField w.val) (s : D.filling.ResidueGL) :
    s ∈ direction D i w dual z ↔ z = (if dual then invTransposeGL (s i w) else s i w) • z := by
  cases dual <;> simp [direction,MulAction.mem_stabilizer_iff,eq_comm]

def count {G : Type} [Group G] (U : I → Subgroup G) (s : G) : ℝ :=
  ∑ a, if s∈U a then 1 else 0

abbrev PrimeGroup (i : Fin 2) := ∀ w : D.filling.chosenPlaces i, GL D.shape.BesselIndex (ResField w.val)

def split : D.filling.ResidueGL ≃* (PrimeGroup D 0 × PrimeGroup D 1) :=
  { piFinTwoEquiv (PrimeGroup D) with map_mul' := fun _ _ ↦ rfl }

def pairWeight (x : PrimeGroup D 0) (y : PrimeGroup D 1) :=
  residueWeight D ((split D).symm (x,y))


end TrackA36.Histogram
