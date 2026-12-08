-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.Arithmetic.StructuralRowCharacters

/-! The concrete contragredient row action of GL and exact transport of all
primitive additive row characters to the ordinary column action. -/
noncomputable section
namespace A32.StructuralCharacters
open Matrix
open scoped Classical
variable {K I : Type*} [CommRing K] [Fintype I] [DecidableEq I]

def rowActionAdd (g : GL I K) : (I → K) ≃+ (I → K) where
  toFun x := x ᵥ* g⁻¹.val
  invFun x := x ᵥ* g.val
  left_inv x := by dsimp only; rw [vecMul_vecMul,g.inv_mul,vecMul_one]
  right_inv x := by dsimp only; rw [vecMul_vecMul,g.mul_inv,vecMul_one]
  map_add' x y := add_vecMul _ x y

def matrixRowAction : GL I K →* MulAut (Multiplicative (I → K)) where
  toFun g := AddEquiv.toMultiplicative (rowActionAdd g)
  map_one' := by
    apply MulEquiv.ext
    intro x
    change x.toAdd ᵥ* ((1 : GL I K)⁻¹).val = x.toAdd
    simp
  map_mul' g h := by
    apply MulEquiv.ext
    intro x
    change x.toAdd ᵥ* ((g*h)⁻¹).val = (x.toAdd ᵥ* h⁻¹.val) ᵥ* g⁻¹.val
    rw [_root_.mul_inv_rev,Units.val_mul,vecMul_vecMul]

/-- Exact convention: row action is x↦x*g^-1, hence contragredient character
transport is ψ_v↦ψ_(g*v), with NO inverse on the column parameter. -/
theorem matrixRow_transport (ψ : AddChar K ℂ) (g : GL I K) (v : I → K) :
    (dotChar ψ v).compAddMonoidHom (rowActionAdd g).symm.toAddMonoidHom =
      dotChar ψ (g.val *ᵥ v) := by
  ext x
  change dotChar ψ v (x ᵥ* g.val) = dotChar ψ (g.val *ᵥ v) x
  exact (dotChar_matrix_pairing ψ g.val v x).symm

end A32.StructuralCharacters
