-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.Determinants.StructuralActualHookIndex

/-! Actual full-hook unitriangular subgroup and cardinality transport. -/
noncomputable section
namespace A32.StructuralCharacters
open Matrix New
open scoped Classical
variable {κ : Type} {K : Type*} [Fintype κ] [DecidableEq κ] [CommRing K]

def hookUnitriangularEquiv (h : ℕ) :
    New.unitriangular (BesselIndex.level (ϱ := h) (μ := κ ⊕ Unit)) K ≃*
      New.unitriangular (leftBlockLevel (n := h) (hookBaseLevel (κ := κ) (h := h))) K where
  toFun g := ⟨hookGLReindex h g.val,(hookGLReindex_mem_iff h g.val).mpr g.property⟩
  invFun g := ⟨(hookGLReindex h).symm g.val,by
    apply (hookGLReindex_mem_iff h _).mp
    rw [MulEquiv.apply_symm_apply]
    exact g.property⟩
  left_inv g := by apply Subtype.ext; exact MulEquiv.symm_apply_apply _ _
  right_inv g := by apply Subtype.ext; exact MulEquiv.apply_symm_apply _ _
  map_mul' g h' := Subtype.ext (map_mul (hookGLReindex h) g.val h'.val)

theorem hookUnitriangular_card (h : ℕ) :
    Nat.card (New.unitriangular (leftBlockLevel (n := h) (hookBaseLevel (κ := κ) (h := h))) K) =
      Nat.card (New.unitriangular (BesselIndex.level (ϱ := h) (μ := κ ⊕ Unit)) K) :=
  Nat.card_congr (hookUnitriangularEquiv h).symm.toEquiv

end A32.StructuralCharacters
