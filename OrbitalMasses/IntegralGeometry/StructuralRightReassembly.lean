-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.Arithmetic.StructuralRightChainCharacter
import OrbitalMasses.IntegralGeometry.AnalyticMatrixLittleGroup

/-! Explicit matrix entries after one right-step coordinate reassembly. -/
noncomputable section
namespace A32.StructuralCharacters
open Matrix A32.StructuralAffine A32.AnalyticMatrixLittleGroup
open scoped Classical BigOperators
variable {K I : Type*} [Field K] [Fintype I] [DecidableEq I]
variable {n : ℕ}

def rightEmbed : I ⊕ Fin n → I ⊕ Fin (n+1) := Sum.map id Fin.succ

def rightReassemblyGL
    (p : Multiplicative (I ⊕ Fin n → K) ⋊[matrixRowAction] GL (I ⊕ Fin n) K) :
    GL (I ⊕ Fin (n+1)) K :=
  (matrixCoordinateEquiv (rightCoordinateEquiv n)).symm (matrixMirabolicSemidirectEquiv p).val

theorem rightReassembly_coords
    (p : Multiplicative (I ⊕ Fin n → K) ⋊[matrixRowAction] GL (I ⊕ Fin n) K)
    (x : I ⊕ Fin (n+1) → K) :
    rightCoordinateEquiv n ((rightReassemblyGL p).val *ᵥ x) =
      ((rightCoordinateEquiv n x).1 + p.left.toAdd ⬝ᵥ (p.right.val *ᵥ (rightCoordinateEquiv n x).2),
        p.right.val *ᵥ (rightCoordinateEquiv n x).2) := by
  have h := congrArg (fun f : (K × (I ⊕ Fin n → K)) ≃ₗ[K] (K × (I ⊕ Fin n → K)) =>
    f (rightCoordinateEquiv n x))
    ((matrixCoordinateEquiv (rightCoordinateEquiv n)).apply_symm_apply
      (matrixMirabolicSemidirectEquiv p).val)
  change rightCoordinateEquiv n ((rightReassemblyGL p).val *ᵥ
    ((rightCoordinateEquiv n).symm (rightCoordinateEquiv n x))) = _ at h
  rw [LinearEquiv.symm_apply_apply] at h
  exact h

omit [Fintype I] in
theorem rightCoordinate_single_embed (i : I ⊕ Fin n) :
    rightCoordinateEquiv n (Pi.single (rightEmbed i) (1 : K)) = (0,Pi.single i 1) := by
  apply Prod.ext
  · cases i <;> simp [rightCoordinateEquiv,rightEmbed]
  · funext j
    cases i <;> cases j <;> simp [rightCoordinateEquiv,rightEmbed,Pi.single_apply]

omit [Fintype I] in
theorem rightCoordinate_single_first :
    rightCoordinateEquiv (K := K) (I := I) n (Pi.single (Sum.inr 0) 1) = (1,0) := by
  apply Prod.ext
  · simp [rightCoordinateEquiv]
  · funext j
    cases j <;> simp [rightCoordinateEquiv]

theorem rightReassembly_first_entry
    (p : Multiplicative (I ⊕ Fin n → K) ⋊[matrixRowAction] GL (I ⊕ Fin n) K)
    (j : I ⊕ Fin n) :
    (rightReassemblyGL p).val (Sum.inr 0) (rightEmbed j) =
      (p.left.toAdd ᵥ* p.right.val) j := by
  have h := congrArg Prod.fst (rightReassembly_coords p (Pi.single (rightEmbed j) 1))
  rw [rightCoordinate_single_embed] at h
  simpa [rightCoordinateEquiv,Matrix.mulVec_single_one,Matrix.vecMul_apply] using h

theorem rightReassembly_tail_entry
    (p : Multiplicative (I ⊕ Fin n → K) ⋊[matrixRowAction] GL (I ⊕ Fin n) K)
    (i j : I ⊕ Fin n) :
    (rightReassemblyGL p).val (rightEmbed i) (rightEmbed j) = p.right.val i j := by
  have h := congrArg (fun x : K × (I ⊕ Fin n → K) => x.2 i)
    (rightReassembly_coords p (Pi.single (rightEmbed j) 1))
  rw [rightCoordinate_single_embed] at h
  cases i <;> simpa [rightCoordinateEquiv,rightEmbed,Matrix.mulVec_single_one] using h

theorem rightReassembly_first_column
    (p : Multiplicative (I ⊕ Fin n → K) ⋊[matrixRowAction] GL (I ⊕ Fin n) K)
    (i : I ⊕ Fin (n+1)) :
    (rightReassemblyGL p).val i (Sum.inr 0) = (1 : Matrix (I ⊕ Fin (n+1)) (I ⊕ Fin (n+1)) K) i (Sum.inr 0) := by
  have h := rightReassembly_coords p (Pi.single (Sum.inr 0) 1)
  rw [rightCoordinate_single_first] at h
  have hh : (rightReassemblyGL p).val *ᵥ Pi.single (Sum.inr 0) 1 = Pi.single (Sum.inr 0) 1 := by
    apply (rightCoordinateEquiv n).injective
    rw [h,rightCoordinate_single_first]
    simp
  have hi := congrFun hh i
  simpa [Matrix.mulVec_single_one,Matrix.one_apply,Pi.single_apply,eq_comm] using hi

end A32.StructuralCharacters
