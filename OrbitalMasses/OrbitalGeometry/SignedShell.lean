-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.OrbitalGeometry.AuxiliaryOrbital

noncomputable section
namespace TrackA44.Shell
open New New.Filling New.Floors New.Floors.IntegralPlace
open MeasureTheory Matrix NumberField SemilocalField
open scoped Classical ENNReal Pointwise
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 950000
variable {E : Type} [Field E] [CMType E] {s : Shape} (S : Filling E s)
  {T : Finset (FinPlace E)} [T.StarStable] [P : IntegralPlace (LocProd T)]
  {F : PlaceData (Fin (s.k-(6*s.ϱ+13))) (S.latticeMiddle (LocProd T)) (s.ϱ+1+2*s.ϱ+5)}

theorem away_level (h : S.IsFillingData T F)
    (away : ∀ w ∈ T, w ∉ S.chosenPlacesAndConj) :
    F.congruenceSubgroup = S.integralGroupAt T := by
  apply le_antisymm unitaryLevel_le_unitaryLevel_one
  intro y hy
  have invM := S.inv_ideleM_mem_integralOff (T:=S.chosenPlacesAndConj)
    (fun i w ↦ ⟨mem_chosenPlacesAndConj.2 ⟨i,w,w.prop,Or.inl rfl⟩,
      mem_chosenPlacesAndConj.2 ⟨i,w,w.prop,Or.inr rfl⟩⟩)
  have unit : F.levelUnit⁻¹.val ∈ (O : Subring (LocProd T)) := by
    rw [h.levelUnit_eq,mem_O_locProd]
    intro i
    exact (mem_integralOff _).1 invM i.val (away _ i.prop)
  have hi := (mem_unitaryLevel_def.1 hy).1
  apply mem_unitaryLevel_def.2
  exact ⟨hi,fun i j ↦ mul_mem unit (sub_mem (hi.isIntMatrix i j) (IsIntMatrix.one i j))⟩

end TrackA44.Shell
