-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import Mathlib

/-! Concrete affine extension-orbit geometry for the right-hand Fourier
recursion. All maps are explicit upper-block linear automorphisms. -/
noncomputable section
namespace A32.StructuralAffine
variable {K W ι Y : Type*} [Field K] [AddCommGroup W] [Module K W]
variable [AddCommGroup Y] [Module K Y]


/-- All upper block matrices with identity on W and arbitrary invertible right
block, realized without choosing a basis of W. -/
def upperBlock (A : Y →ₗ[K] W) (d : Y ≃ₗ[K] Y) :
    (W × Y) ≃ₗ[K] (W × Y) where
  toFun p := (p.1 + A p.2, d p.2)
  invFun p := (p.1 - A (d.symm p.2), d.symm p.2)
  left_inv p := by simp
  right_inv p := by simp
  map_add' p q := by
    ext <;> simp [map_add]
    abel
  map_smul' c p := by ext <;> simp [map_smul, smul_add]

@[simp] theorem upperBlock_apply (A : Y →ₗ[K] W)
    (d : Y ≃ₗ[K] Y) (x : W) (y : Y) :
    upperBlock A d (x,y) = (x+A y,d y) := rfl


variable [DecidableEq ι]

end A32.StructuralAffine
