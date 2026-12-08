-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.Determinants.StructuralActualNormalizedHook
import OrbitalMasses.Determinants.StructuralActualHookIndex
import OrbitalMasses.FourierAnalysis.StructuralLeftTowerPhase

/-! Exact recovered source sums in the ordered hook coordinates used by the
constructed finite recursion. -/
noncomputable section
namespace New.Filling
open NumberField Matrix Floors Finset A32.StructuralCharacters
open scoped Classical BigOperators
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰)
variable {K : Type} [Field K]

theorem a32HookIndex_spine (a : Fin (𝔰.ϱ+1)) :
    hookIndexEquiv (κ := 𝔰.κ) 𝔰.ϱ (leftSpine (Sum.inr (0 : Fin (𝔰.ϱ+1))) 𝔰.ϱ a) =
      𝔰.besselFrame a := by
  refine Fin.lastCases ?_ (fun b => ?_) a
  · simp [leftSpine,Shape.besselFrame,Shape.z,hookIndexEquiv]
  · simp [leftSpine,Shape.besselFrame,hookIndexEquiv]

theorem a32LeftRoot_ordered (s : GL 𝔰.BesselIndex K) :
    a32LeftRoot s = ∑ a : Fin 𝔰.ϱ,
      (hookGLReindex 𝔰.ϱ s).val
        (leftSpine (Sum.inr (0 : Fin (𝔰.ϱ+1))) 𝔰.ϱ a.castSucc)
        (leftSpine (Sum.inr (0 : Fin (𝔰.ϱ+1))) 𝔰.ϱ a.succ) := by
  unfold a32LeftRoot
  simp_rw [hookGLReindex_entry,a32HookIndex_spine]

def a32RightCoefficient (j : Fin 𝔰.ϱ) : K := if j.val=0 then -(S.N : K) else 1

theorem a32NormalizedRightRoot_ordered (s : GL 𝔰.BesselIndex K) :
    S.a32NormalizedRightRoot s = ∑ j : Fin 𝔰.ϱ,
      S.a32RightCoefficient j * (hookGLReindex 𝔰.ϱ s).val
        (Sum.inl (Sum.inr j.castSucc)) (Sum.inl (Sum.inr j.succ)) := by
  unfold a32NormalizedRightRoot
  apply Fintype.sum_equiv Fin.revPerm
  intro a
  simp only [Fin.revPerm_apply]
  rw [hookGLReindex_entry,hookIndex_right]
  simp only [Fin.rev_rev]
  by_cases ha : a.val+1 < 𝔰.ϱ
  · rw [dite_eq_left ha]
    have hr : a.rev.val ≠ 0 := by simp only [Fin.val_rev]; omega
    rw [a32RightCoefficient,ite_eq_right hr,one_mul]
    let b : Fin 𝔰.ϱ := ⟨a.rev.val-1,by have := a.rev.isLt; omega⟩
    have hb : a.rev.castSucc = b.succ := Fin.ext (by simp only [Fin.val_castSucc,Fin.val_succ]; dsimp [b]; omega)
    have hbr : b.rev = (⟨a.val+1,ha⟩ : Fin 𝔰.ϱ) := by
      apply Fin.ext
      simp only [Fin.val_rev]
      dsimp [b]
      omega
    rw [hb,hookIndex_right,hbr]
  · rw [dite_eq_right ha]
    have hr : a.rev.val=0 := by simp only [Fin.val_rev]; omega
    have hz : a.rev.castSucc = (0 : Fin (𝔰.ϱ+1)) := Fin.ext hr
    rw [a32RightCoefficient,ite_eq_left hr,hz]
    rfl

theorem a32RightCoefficient_ne_zero (i : Fin 2) (w : S.chosenPlaces i) (j : Fin 𝔰.ϱ) :
    S.a32RightCoefficient (K := ResField w.val) j ≠ 0 := by
  unfold a32RightCoefficient
  split_ifs
  · simpa using S.centerNorm_residue_ne_zero i w
  · exact one_ne_zero

end New.Filling
