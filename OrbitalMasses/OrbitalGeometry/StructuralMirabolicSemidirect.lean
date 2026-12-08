-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.OrbitalGeometry.StructuralMirabolicCard

/-! Genuine mirabolic semidirect coordinates. The normal row is normalized as
A*d^-1, so the complement action is exactly the contragredient action a↦a*d^-1. -/
noncomputable section
namespace A32.StructuralAffine
variable {K Z : Type*} [Field K] [AddCommGroup Z] [Module K Z]

def dualActionAdd (d : Z ≃ₗ[K] Z) : (Z →ₗ[K] K) ≃+ (Z →ₗ[K] K) where
  toFun a := a.comp d.symm.toLinearMap
  invFun a := a.comp d.toLinearMap
  left_inv a := by ext z; simp
  right_inv a := by ext z; simp
  map_add' a b := by ext z; simp

def dualAction : (Z ≃ₗ[K] Z) →* MulAut (Multiplicative (Z →ₗ[K] K)) where
  toFun d := AddEquiv.toMultiplicative (dualActionAdd d)
  map_one' := by
    apply MulEquiv.ext
    intro a
    change a.toAdd.comp (1 : Z ≃ₗ[K] Z).symm.toLinearMap = a.toAdd
    ext z
    rfl
  map_mul' d e := by
    apply MulEquiv.ext
    intro a
    change a.toAdd.comp (d*e).symm.toLinearMap =
      (a.toAdd.comp e.symm.toLinearMap).comp d.symm.toLinearMap
    ext z
    rfl

def mirabolicCoordinates :
    ((Multiplicative (Z →ₗ[K] K)) ⋊[dualAction] (Z ≃ₗ[K] Z)) ≃
      (Z →ₗ[K] K) × (Z ≃ₗ[K] Z) where
  toFun p := (p.left.toAdd.comp p.right.toLinearMap,p.right)
  invFun p := ⟨Multiplicative.ofAdd (p.1.comp p.2.symm.toLinearMap),p.2⟩
  left_inv p := by
    apply SemidirectProduct.ext
    · change (p.left.toAdd.comp p.right.toLinearMap).comp p.right.symm.toLinearMap = p.left.toAdd
      ext z
      simp
    · rfl
  right_inv p := by
    apply Prod.ext
    · ext z
      simp
    · rfl

/-- The concrete vector-mirabolic group is the semidirect product used by the
finite Fourier theorem. This is an actual multiplicative equivalence. -/
def mirabolicSemidirectEquiv :
    ((Multiplicative (Z →ₗ[K] K)) ⋊[dualAction] (Z ≃ₗ[K] Z)) ≃*
      vectorMirabolic (K := K) (Z := Z) where
  toEquiv := mirabolicCoordinates.trans vectorMirabolicEquiv.symm
  map_mul' p q := by
    apply Subtype.ext
    apply LinearEquiv.ext
    rintro ⟨a,z⟩
    change (a + (p.left.toAdd + q.left.toAdd.comp p.right.symm.toLinearMap)
        (p.right (q.right z)), p.right (q.right z)) =
      (a + q.left.toAdd (q.right z) + p.left.toAdd (p.right (q.right z)),
        p.right (q.right z))
    simp only [LinearMap.add_apply,LinearMap.comp_apply,LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply]
    congr 1
    abel

end A32.StructuralAffine
