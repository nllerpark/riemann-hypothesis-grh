-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.OrbitalGeometry.StructuralMirabolicSemidirect
import OrbitalMasses.IntegralGeometry.StructuralMatrixRowAction

/-! Coordinate-row and abstract-dual versions of the actual mirabolic
semidirect product are multiplicatively equivalent with the exact same action. -/
noncomputable section
namespace A32.StructuralCharacters
open Matrix A32.StructuralAffine
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I] [DecidableEq I]

def matrixColumnEquiv : GL I K ≃* ((I → K) ≃ₗ[K] (I → K)) :=
  GeneralLinearGroup.toLin.trans (LinearMap.GeneralLinearGroup.generalLinearEquiv K (I → K))

def rowDualEquiv : Multiplicative (I → K) ≃* Multiplicative ((I → K) →ₗ[K] K) :=
  AddEquiv.toMultiplicative (dotProductEquiv K I).toAddEquiv

theorem rowDual_action (g : GL I K) :
    (matrixRowAction g).trans rowDualEquiv =
      rowDualEquiv.trans (dualAction (matrixColumnEquiv g)) := by
  apply MulEquiv.ext
  intro a
  change dotProductEquiv K I (a.toAdd ᵥ* g⁻¹.val) =
    (dotProductEquiv K I a.toAdd).comp (matrixColumnEquiv g).symm.toLinearMap
  have hs : (matrixColumnEquiv g).symm = matrixColumnEquiv g⁻¹ := by
    exact (map_inv matrixColumnEquiv g).symm
  rw [hs]
  apply LinearMap.ext
  intro x
  change (a.toAdd ᵥ* g⁻¹.val) ⬝ᵥ x = a.toAdd ⬝ᵥ (g⁻¹.val *ᵥ x)
  exact (Matrix.dotProduct_mulVec _ _ _).symm

/-- Coordinate rows act by x↦x*g^-1, exactly as in the checked finite Fourier
extension orbit; no abstract dual-coordinate identification is postulated. -/
def matrixMirabolicSemidirectEquiv :
    ((Multiplicative (I → K)) ⋊[matrixRowAction] GL I K) ≃*
      vectorMirabolic (K := K) (Z := I → K) :=
  (SemidirectProduct.congr (rowDualEquiv (K := K) (I := I)) matrixColumnEquiv (rowDual_action (K := K) (I := I))).trans
    mirabolicSemidirectEquiv

end A32.StructuralCharacters
