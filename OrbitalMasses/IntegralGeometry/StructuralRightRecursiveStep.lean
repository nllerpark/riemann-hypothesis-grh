-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.IntegralGeometry.StructuralRightIterationGroup

/-! A concrete coefficient-preserving right-stage End reduction. -/
set_option maxHeartbeats 800000
noncomputable section
namespace A32.StructuralCharacters
open Matrix A32.StructuralAffine A32.AnalyticMatrixLittleGroup
open A32.AnalyticFourierIntertwiners A32.AnalyticInducedFourierFiber
open A32.AnalyticFourierInducedSupport A32.AnalyticLittleGroupStep
open A32.AnalyticIntersectionStep A32.AnalyticCoinductionTransport
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I] [DecidableEq I]
variable {n : ℕ}

theorem rightIteration_character (ψ : AddChar K ℂ) (hψ : ψ.IsPrimitive)
    (d : K) (hd : d ≠ 0) (c : Fin (n+1) → K) :
    (nextCharacter (V := RightStepRows (K := K) (I := I) (n := n+1)) (L := GL (I ⊕ Fin (n+2)) K) matrixRowAction (rightStepH (K := K) (I := I) (n := n+1))
      (rightStepCharacter ψ d (rightChainCharacter ψ c)) (rightStepReference ψ d)).comp
      (rightIterationSubgroupEquiv ψ hψ d hd).toMonoidHom =
    rightStepCharacter ψ (c 0) (rightChainCharacter ψ (fun a : Fin n => c a.succ)) := by
  apply MonoidHom.ext
  intro p
  change rightStepCharacter ψ d (rightChainCharacter ψ c)
    ⟨SemidirectProduct.inr (rightReassemblyB p).val,_⟩ = _
  rw [rightStepCharacter_section]
  exact rightReassembly_character ψ c p

def rightStageCharacter (ψ : AddChar K ℂ) (c : Fin (n+1) → K) :
    rightStepH (K := K) (I := I) (n := n) →* ℂˣ :=
  rightStepCharacter ψ (c 0) (rightChainCharacter ψ (fun a : Fin n => c a.succ))

variable [Fintype K]

abbrev rightStageRepresentation (ψ : AddChar K ℂ) (c : Fin (n+1) → K) :=
  fullInducedRepresentation (V := RightStepRows (K := K) (I := I) (n := n))
    (L := GL (I ⊕ Fin (n+1)) K) matrixRowAction rightStepH (rightStageCharacter ψ c)

/-- This is the exact recursive statement on the concrete row family, with
neither an abstract category hypothesis nor an assumed inherited character. -/
def rightRecursiveEndEquiv (ψ : AddChar K ℂ) (hψ : ψ.IsPrimitive)
    (c : Fin (n+2) → K) (hc : c 0 ≠ 0) :
    (rightStageRepresentation (I := I) ψ c).IntertwiningMap (rightStageRepresentation (I := I) ψ c) ≃ₗ[ℂ]
      (rightStageRepresentation (I := I) ψ (fun a : Fin (n+1) => c a.succ)).IntertwiningMap
        (rightStageRepresentation (I := I) ψ (fun a : Fin (n+1) => c a.succ)) := by
  let η := rightChainCharacter (I := I) ψ (fun a : Fin (n+1) => c a.succ)
  let χ := rightStepCharacter ψ (c 0) η
  let H := rightStepH (K := K) (I := I) (n := n+1)
  let ξ := rightStepReference (I := I) (n := n+1) ψ (c 0)
  let a := rightIterationSubgroupEquiv (I := I) (n := n) ψ hψ (c 0) hc
  let e := rightIterationAmbientEquiv (I := I) (n := n) ψ hψ (c 0) hc
  let f := coindEndEquiv a e (rightStepH (K := K) (I := I) (n := n)).subtype
    (nextSubgroup (V := RightStepRows (K := K) (I := I) (n := n+1)) (L := GL (I ⊕ Fin (n+2)) K) matrixRowAction H ξ).subtype (fun _ => rfl)
    (nextCharacter (V := RightStepRows (K := K) (I := I) (n := n+1)) (L := GL (I ⊕ Fin (n+2)) K) matrixRowAction H χ ξ)
  have hh : (nextCharacter (V := RightStepRows (K := K) (I := I) (n := n+1)) (L := GL (I ⊕ Fin (n+2)) K) matrixRowAction H χ ξ).comp a.toMonoidHom =
      rightStageCharacter (I := I) ψ (fun a : Fin (n+1) => c a.succ) :=
    rightIteration_character ψ hψ (c 0) hc (fun a : Fin (n+1) => c a.succ)
  rw [hh] at f
  exact (concreteRightStepEndEquiv ψ hψ (c 0) hc η).trans f

theorem rightRecursiveEnd_finrank (ψ : AddChar K ℂ) (hψ : ψ.IsPrimitive)
    (c : Fin (n+2) → K) (hc : c 0 ≠ 0) :
    Module.finrank ℂ ((rightStageRepresentation (I := I) ψ c).IntertwiningMap
      (rightStageRepresentation (I := I) ψ c)) =
    Module.finrank ℂ ((rightStageRepresentation (I := I) ψ (fun a : Fin (n+1) => c a.succ)).IntertwiningMap
      (rightStageRepresentation (I := I) ψ (fun a : Fin (n+1) => c a.succ))) :=
  (rightRecursiveEndEquiv ψ hψ c hc).finrank_eq

end A32.StructuralCharacters
