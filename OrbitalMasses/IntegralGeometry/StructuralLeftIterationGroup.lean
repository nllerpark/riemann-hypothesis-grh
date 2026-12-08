-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.Arithmetic.StructuralLeftCharacter

/-! Actual group and subgroup identifications for a full left Fourier step. -/
noncomputable section
namespace A32.StructuralCharacters
open Matrix A32.StructuralAffine A32.AnalyticMatrixLittleGroup
open A32.AnalyticFullRowCharacter A32.AnalyticFourierIntertwiners
open A32.AnalyticIntersectionStep
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I] [DecidableEq I]
variable {n : ℕ}

omit [Fintype I] in
theorem rightCoordinate_single_first_scalar (c : K) :
    rightCoordinateEquiv (K := K) (I := I) n (Pi.single (Sum.inr 0) c) = (c,0) := by
  apply Prod.ext
  · simp [rightCoordinateEquiv]
  · funext j
    cases j <;> simp [rightCoordinateEquiv]

def leftIterationAmbientEquiv (ψ : AddChar K ℂ) (hψ : ψ.IsPrimitive)
    (c : K) (hc : c ≠ 0) :
    (Multiplicative (I ⊕ Fin n → K) ⋊[matrixRowAction] GL (I ⊕ Fin n) K) ≃*
      littleGroup matrixRowAction (dotChar ψ (Pi.single (Sum.inr (0 : Fin (n+1))) c : I ⊕ Fin (n+1) → K)) :=
  (matrixMirabolicSemidirectEquiv (K := K) (I := I ⊕ Fin n)).trans
    (littleGroupMirabolicEquiv ψ hψ (rightCoordinateEquiv n)
      (Pi.single (Sum.inr 0) c) c hc (rightCoordinate_single_first_scalar c)).symm

theorem leftIterationAmbient_val (ψ : AddChar K ℂ) (hψ : ψ.IsPrimitive)
    (c : K) (hc : c ≠ 0)
    (p : Multiplicative (I ⊕ Fin n → K) ⋊[matrixRowAction] GL (I ⊕ Fin n) K) :
    (leftIterationAmbientEquiv ψ hψ c hc p).val = rightReassemblyGL p := rfl

theorem leftIteration_mem_iff (base : I → ℕ) (ψ : AddChar K ℂ) (hψ : ψ.IsPrimitive)
    (c : K) (hc : c ≠ 0)
    (p : Multiplicative (I ⊕ Fin n → K) ⋊[matrixRowAction] GL (I ⊕ Fin n) K) :
    leftIterationAmbientEquiv ψ hψ c hc p ∈
      nextSubgroup (V := I ⊕ Fin (n+1) → K) (L := GL (I ⊕ Fin (n+1)) K)
        matrixRowAction (LeftRowH (K := K) (n := n+1) base)
        (dotChar ψ (Pi.single (Sum.inr (0 : Fin (n+1))) c : I ⊕ Fin (n+1) → K)) ↔
    p ∈ LeftRowH (K := K) (n := n) base := by
  change (leftIterationAmbientEquiv ψ hψ c hc p).val ∈
      New.unitriangular (leftBlockLevel (n := n+1) base) K ↔
    p.right ∈ New.unitriangular (leftBlockLevel (n := n) base) K
  rw [leftIterationAmbient_val]
  exact leftReassembly_mem_iff base p

def leftIterationSubgroupEquiv (base : I → ℕ) (ψ : AddChar K ℂ) (hψ : ψ.IsPrimitive)
    (c : K) (hc : c ≠ 0) :
    LeftRowH (K := K) (n := n) base ≃*
      nextSubgroup (V := I ⊕ Fin (n+1) → K) (L := GL (I ⊕ Fin (n+1)) K)
        matrixRowAction (LeftRowH (K := K) (n := n+1) base)
        (dotChar ψ (Pi.single (Sum.inr (0 : Fin (n+1))) c : I ⊕ Fin (n+1) → K)) where
  toFun p := ⟨leftIterationAmbientEquiv ψ hψ c hc p.val,
    (leftIteration_mem_iff base ψ hψ c hc p.val).mpr p.property⟩
  invFun p := ⟨(leftIterationAmbientEquiv ψ hψ c hc).symm p.val,by
    apply (leftIteration_mem_iff base ψ hψ c hc _).mp
    rw [MulEquiv.apply_symm_apply]
    exact p.property⟩
  left_inv p := by apply Subtype.ext; exact MulEquiv.symm_apply_apply _ _
  right_inv p := by apply Subtype.ext; exact MulEquiv.apply_symm_apply _ _
  map_mul' p q := Subtype.ext (map_mul (leftIterationAmbientEquiv ψ hψ c hc) p.val q.val)

end A32.StructuralCharacters
