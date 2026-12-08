-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.IntegralGeometry.StructuralLeftReassembly
import OrbitalMasses.Arithmetic.StructuralRightNextCharacter
import OrbitalMasses.Arithmetic.AnalyticFullRowCharacter

/-! Actual full-row/upper-unitriangular group equivalence for the left chain. -/
set_option maxHeartbeats 800000
noncomputable section
namespace A32.StructuralCharacters
open Matrix A32.StructuralAffine A32.AnalyticMatrixLittleGroup
open A32.AnalyticFullRowCharacter
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I] [DecidableEq I]
variable {n : ℕ}

abbrev LeftRowH (base : I → ℕ) := fullRowH (V := I ⊕ Fin n → K)
  (L := GL (I ⊕ Fin n) K) matrixRowAction (New.unitriangular (leftBlockLevel base) K)

def leftToMirabolic (base : I → ℕ)
    (g : New.unitriangular (leftBlockLevel (n := n+1) base) K) :
    vectorMirabolic (K := K) (Z := I ⊕ Fin n → K) :=
  ⟨matrixCoordinateEquiv (rightCoordinateEquiv n) g.val,by
    apply (coordinate_mem_mirabolic_iff (rightCoordinateEquiv n)
      (Pi.single (Sum.inr 0) 1) 1 one_ne_zero rightCoordinate_single_first g.val).mpr
    exact unitriangular_minimal_vector (leftBlockLevel base) g (Sum.inr 0) rfl 1⟩

theorem leftToMirabolic_reconstruct (base : I → ℕ)
    (g : New.unitriangular (leftBlockLevel (n := n+1) base) K) :
    rightReassemblyGL ((matrixMirabolicSemidirectEquiv (K := K) (I := I ⊕ Fin n)).symm (leftToMirabolic base g)) = g.val := by
  let m := matrixMirabolicSemidirectEquiv (K := K) (I := I ⊕ Fin n)
  let e := matrixCoordinateEquiv (rightCoordinateEquiv (K := K) (I := I) n)
  have hh : (m (m.symm (leftToMirabolic base g))).val = (leftToMirabolic base g).val :=
    congrArg Subtype.val (m.apply_symm_apply (leftToMirabolic base g))
  change e.symm ((m (m.symm (leftToMirabolic base g))).val) = g.val
  rw [hh]
  change e.symm (e g.val) = g.val
  exact e.symm_apply_apply g.val

/-- The actual subgroup isomorphism, including surjectivity and both inverse
identities. Thus no full-row subgroup identification is left as a premise. -/
def leftUnitriangularEquiv (base : I → ℕ) :
    LeftRowH (K := K) (I := I) (n := n) base ≃*
      New.unitriangular (leftBlockLevel (n := n+1) base) K where
  toFun p := ⟨rightReassemblyGL p.val,(leftReassembly_mem_iff base p.val).mpr p.property⟩
  invFun g := ⟨(matrixMirabolicSemidirectEquiv (K := K) (I := I ⊕ Fin n)).symm (leftToMirabolic base g),by
    apply (leftReassembly_mem_iff base _).mp
    rw [leftToMirabolic_reconstruct]
    exact g.property⟩
  left_inv p := by
    apply Subtype.ext
    apply (matrixMirabolicSemidirectEquiv (K := K) (I := I ⊕ Fin n)).injective
    let m := matrixMirabolicSemidirectEquiv (K := K) (I := I ⊕ Fin n)
    change m (m.symm (leftToMirabolic base ⟨rightReassemblyGL p.val,_⟩)) = m p.val
    rw [m.apply_symm_apply]
    apply Subtype.ext
    let e := matrixCoordinateEquiv (rightCoordinateEquiv (K := K) (I := I) n)
    change e (e.symm (m p.val).val) = (m p.val).val
    exact e.apply_symm_apply (m p.val).val
  right_inv g := Subtype.ext (leftToMirabolic_reconstruct base g)
  map_mul' p q := Subtype.ext (rightReassemblyGL_mul p.val q.val)

end A32.StructuralCharacters
