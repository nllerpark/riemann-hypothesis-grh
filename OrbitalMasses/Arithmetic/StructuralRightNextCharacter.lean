-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.IntegralGeometry.StructuralRightNextSubgroup

/-! Exact inherited phase under actual right-step subgroup reassembly. -/
noncomputable section
namespace A32.StructuralCharacters
open Matrix A32.StructuralAffine A32.AnalyticMatrixLittleGroup
open scoped Classical BigOperators
variable {K I : Type*} [Field K] [Fintype I] [DecidableEq I]
variable {n : ℕ}

theorem rightReassemblyGL_mul
    (p q : Multiplicative (I ⊕ Fin n → K) ⋊[matrixRowAction] GL (I ⊕ Fin n) K) :
    rightReassemblyGL (p*q) = rightReassemblyGL p * rightReassemblyGL q := by
  simp [rightReassemblyGL,map_mul]

def rightReassemblyB : rightStepH (K := K) (I := I) (n := n) →*
    RightStepB (K := K) (I := I) (n := n+1) where
  toFun p := ⟨rightReassemblyGL p.val,(rightReassembly_mem_iff p.val).mpr p.property⟩
  map_one' := by
    apply Subtype.ext
    simp [rightReassemblyGL]
  map_mul' p q := Subtype.ext (rightReassemblyGL_mul p.val q.val)

theorem rightReassembly_first_phase (p : rightStepH (K := K) (I := I) (n := n)) :
    (rightReassemblyB p).val (Sum.inr 0) (Sum.inr 1) = p.val.left.toAdd (Sum.inr 0) := by
  have h := rightReassembly_first_entry p.val (Sum.inr 0)
  change (rightReassemblyB p).val (Sum.inr 0) (Sum.inr 1) =
    (p.val.left.toAdd ᵥ* p.val.right.val) (Sum.inr 0) at h
  rw [h]
  have hr := rightBlock_row_first p.val.right⁻¹ (inv_mem p.property.1) p.val.left.toAdd p.property.2
  change (p.val.left.toAdd ᵥ* (p.val.right⁻¹)⁻¹.val) (Sum.inr 0) = _ at hr
  simpa using hr

theorem rightReassembly_chain_phase (c : Fin (n+1) → K)
    (p : rightStepH (K := K) (I := I) (n := n)) :
    (rightChainRoot c (rightReassemblyB p)).toAdd =
      c 0*p.val.left.toAdd (Sum.inr 0) +
      (rightChainRoot (fun a : Fin n => c a.succ) (rightStepProjection p)).toAdd := by
  rw [rightChainRoot_succ,rightReassembly_first_phase]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  congr 1
  exact rightReassembly_tail_entry p.val (Sum.inr a.castSucc) (Sum.inr a.succ)

/-- The inherited character is exactly the next constrained-row character,
including its first coefficient; the tail coefficients are preserved. -/
theorem rightReassembly_character (ψ : AddChar K ℂ) (c : Fin (n+1) → K)
    (p : rightStepH (K := K) (I := I) (n := n)) :
    rightChainCharacter ψ c (rightReassemblyB p) =
      rightStepCharacter ψ (c 0) (rightChainCharacter ψ (fun a : Fin n => c a.succ)) p := by
  apply Units.ext
  change ψ ((rightChainRoot c (rightReassemblyB p)).toAdd) = _
  rw [rightReassembly_chain_phase,AddChar.map_add_eq_mul,rightStepCharacter_apply]
  rfl

end A32.StructuralCharacters
