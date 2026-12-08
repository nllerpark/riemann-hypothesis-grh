-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.Arithmetic.StructuralRightNextCharacter
import OrbitalMasses.FourierAnalysis.StructuralRightFourierStep

/-! Genuine group equivalences identifying the canonical Fourier output with
the next concrete row-stage subgroup. -/
noncomputable section
namespace A32.StructuralCharacters
open Matrix A32.StructuralAffine A32.AnalyticMatrixLittleGroup
open A32.AnalyticFourierIntertwiners A32.AnalyticInducedFourierFiber
open A32.AnalyticIntersectionStep
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I] [DecidableEq I]
variable {n : ℕ}

def rightIterationAmbientEquiv (ψ : AddChar K ℂ) (hψ : ψ.IsPrimitive)
    (c : K) (hc : c ≠ 0) :
    RightStepAmbient (K := K) (I := I) (n := n) ≃*
      littleGroup matrixRowAction (rightStepReference (I := I) (n := n+1) ψ c) :=
  matrixMirabolicSemidirectEquiv.trans (rightLittleGroupEquiv (n+1) ψ hψ c hc).symm

theorem rightIterationAmbient_val (ψ : AddChar K ℂ) (hψ : ψ.IsPrimitive)
    (c : K) (hc : c ≠ 0) (p : RightStepAmbient (K := K) (I := I) (n := n)) :
    (rightIterationAmbientEquiv ψ hψ c hc p).val = rightReassemblyGL p := rfl

theorem rightIteration_mem_iff (ψ : AddChar K ℂ) (hψ : ψ.IsPrimitive)
    (c : K) (hc : c ≠ 0) (p : RightStepAmbient (K := K) (I := I) (n := n)) :
    rightIterationAmbientEquiv ψ hψ c hc p ∈
      nextSubgroup matrixRowAction (rightStepH (K := K) (I := I) (n := n+1))
        (rightStepReference ψ c) ↔ p ∈ rightStepH := by
  change (rightIterationAmbientEquiv ψ hψ c hc p).val ∈
    inducingComplement matrixRowAction (rightStepH (K := K) (I := I) (n := n+1)) ↔ _
  change (rightIterationAmbientEquiv ψ hψ c hc p).val ∈
    (rightStepH (K := K) (I := I) (n := n+1)).comap SemidirectProduct.inr ↔ _
  rw [rightStepH_complement,rightIterationAmbient_val]
  exact rightReassembly_mem_iff p

def rightIterationSubgroupEquiv (ψ : AddChar K ℂ) (hψ : ψ.IsPrimitive)
    (c : K) (hc : c ≠ 0) :
    rightStepH (K := K) (I := I) (n := n) ≃*
      nextSubgroup matrixRowAction (rightStepH (K := K) (I := I) (n := n+1))
        (rightStepReference ψ c) where
  toFun p := ⟨rightIterationAmbientEquiv ψ hψ c hc p.val,
    (rightIteration_mem_iff ψ hψ c hc p.val).mpr p.property⟩
  invFun p := ⟨(rightIterationAmbientEquiv ψ hψ c hc).symm p.val,by
    apply (rightIteration_mem_iff ψ hψ c hc _).mp
    rw [MulEquiv.apply_symm_apply]
    exact p.property⟩
  left_inv p := by apply Subtype.ext; exact MulEquiv.symm_apply_apply _ _
  right_inv p := by apply Subtype.ext; exact MulEquiv.apply_symm_apply _ _
  map_mul' p q := Subtype.ext (map_mul (rightIterationAmbientEquiv ψ hψ c hc) p.val q.val)

end A32.StructuralCharacters
