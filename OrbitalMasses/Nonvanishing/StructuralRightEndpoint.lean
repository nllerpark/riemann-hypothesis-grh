-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.IntegralGeometry.StructuralRightIterationGroup

/-! The final right Fourier step reaches the actual trivial inducing subgroup. -/
noncomputable section
namespace A32.StructuralCharacters
open Matrix A32.StructuralAffine A32.AnalyticMatrixLittleGroup
open A32.AnalyticFourierIntertwiners A32.AnalyticInducedFourierFiber
open A32.AnalyticFourierInducedSupport A32.AnalyticLittleGroupStep
open A32.AnalyticIntersectionStep A32.AnalyticRegularEndpoint
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I] [DecidableEq I]

theorem rightBase_next_bot (ψ : AddChar K ℂ) (hψ : ψ.IsPrimitive) (c : K) (hc : c ≠ 0) :
    nextSubgroup (V := RightStepRows (K := K) (I := I) (n := 0))
      (L := GL (I ⊕ Fin 1) K) matrixRowAction rightStepH (rightStepReference ψ c) = ⊥ := by
  apply le_antisymm ?_ bot_le
  intro g hg
  apply Subgroup.mem_bot.mpr
  have hB : g.val ∈ RightStepB (K := K) (I := I) (n := 0) := by
    have h : g.val ∈ (rightStepH (K := K) (I := I) (n := 0)).comap SemidirectProduct.inr := hg
    rwa [rightStepH_complement] at h
  have hv := (mem_littleGroup_iff ψ hψ
    (Sum.elim (0 : I → K) (Pi.single (0 : Fin 1) c)) g.val).mp g.property
  have href : Sum.elim (0 : I → K) (Pi.single (0 : Fin 1) c) =
      Pi.single (Sum.inr 0) c := by
    funext i
    cases i <;> simp [Pi.single_apply]
  rw [href,Matrix.mulVec_single] at hv
  apply Subtype.ext
  apply Units.ext
  ext i j
  cases j with
  | inl j => exact hB i (Sum.inl j) (by change 0 ≤ rightBlockLevel i; omega)
  | inr j =>
    have hj : j=0 := Subsingleton.elim _ _
    subst j
    apply mul_right_cancel₀ hc
    have hi := congrFun hv i
    change g.val.val i (Sum.inr 0)*c = (Pi.single (Sum.inr (0 : Fin 1)) c : I ⊕ Fin 1 → K) i at hi
    simpa [Matrix.one_apply,Pi.single_apply,eq_comm,ite_mul] using hi

variable [Fintype K]

/-- The regular endpoint is obtained from the concrete character and subgroup;
its cardinality is that of the final mirabolic, with no dimension premise. -/
theorem rightBaseEnd_finrank (ψ : AddChar K ℂ) (hψ : ψ.IsPrimitive)
    (c : K) (hc : c ≠ 0) (η : RightStepB (K := K) (I := I) (n := 0) →* ℂˣ) :
    Module.finrank ℂ
      ((fullInducedRepresentation (V := RightStepRows (K := K) (I := I) (n := 0))
        (L := GL (I ⊕ Fin 1) K) matrixRowAction rightStepH (rightStepCharacter ψ c η)).IntertwiningMap
        (fullInducedRepresentation (V := RightStepRows (K := K) (I := I) (n := 0))
          (L := GL (I ⊕ Fin 1) K) matrixRowAction rightStepH (rightStepCharacter ψ c η))) =
      Nat.card (vectorMirabolic (K := K) (Z := I ⊕ Fin 0 → K)) := by
  rw [concreteRightStepEnd_finrank ψ hψ c hc η]
  let G := littleGroup matrixRowAction (rightStepReference (I := I) (n := 0) ψ c)
  have hreg (H : Subgroup G) (χ : H →* ℂˣ) (hH : H=⊥) :
      Module.finrank ℂ ((Representation.coind H.subtype (scalarRepresentation χ)).IntertwiningMap
        (Representation.coind H.subtype (scalarRepresentation χ))) = Fintype.card G := by
    subst H
    exact regularEndpoint_finrank G χ
  calc
    _ = Fintype.card G := hreg _ _ (rightBase_next_bot ψ hψ c hc)
    _ = Nat.card G := Nat.card_eq_fintype_card.symm
    _ = _ := Nat.card_congr (rightLittleGroupEquiv (I := I) 0 ψ hψ c hc).toEquiv

end A32.StructuralCharacters
