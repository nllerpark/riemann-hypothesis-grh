-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import Lib.General.Groups.BesselGroups

/-! Exact free-entry parameterization of the recovered block-unitriangular
subgroup, with invertibility proved from its triangular diagonal. -/
noncomputable section
namespace A32.StructuralCounting
open Matrix
variable {K I : Type*} [CommRing K] [Fintype I] [DecidableEq I]

abbrev UpperEntry (level : I → ℕ) := {p : I × I // level p.1 < level p.2}

def upperEntryMatrix (level : I → ℕ) (x : UpperEntry level → K) : Matrix I I K :=
  fun i j => if h : level i < level j then x ⟨(i,j),h⟩ else (1 : Matrix I I K) i j

omit [Fintype I] in
theorem upperEntryMatrix_lower (level : I → ℕ) (x : UpperEntry level → K)
    (i j : I) (h : level j ≤ level i) :
    upperEntryMatrix level x i j = (1 : Matrix I I K) i j := by
  simp [upperEntryMatrix, not_lt.mpr h]

theorem upperEntryMatrix_det (level : I → ℕ) (x : UpperEntry level → K) :
    (upperEntryMatrix level x).det = 1 := by
  exact New.det_eq_one_of_unitriangular (upperEntryMatrix_lower level x)

def unitriangularEntryEquiv (level : I → ℕ) :
    New.unitriangular level K ≃ (UpperEntry level → K) where
  toFun u p := u.val p.val.1 p.val.2
  invFun x :=
    ⟨GeneralLinearGroup.mk'' (upperEntryMatrix level x)
      (by rw [upperEntryMatrix_det]; exact isUnit_one),
      upperEntryMatrix_lower level x⟩
  left_inv u := by
    apply Subtype.ext
    apply Units.ext
    ext i j
    change upperEntryMatrix level (fun p => u.val p.val.1 p.val.2) i j = u.val i j
    by_cases h : level i < level j
    · simp [upperEntryMatrix,h]
    · rw [upperEntryMatrix_lower level _ i j (le_of_not_gt h)]
      exact (u.property i j (le_of_not_gt h)).symm
  right_inv x := by
    funext p
    change upperEntryMatrix level x p.val.1 p.val.2 = x p
    simp [upperEntryMatrix,p.property]

theorem card_unitriangular [Finite K] (level : I → ℕ) :
    Nat.card (New.unitriangular level K) = Nat.card K ^ Nat.card (UpperEntry level) := by
  rw [Nat.card_congr (unitriangularEntryEquiv level), Nat.card_fun]

end A32.StructuralCounting
