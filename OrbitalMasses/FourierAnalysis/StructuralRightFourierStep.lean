-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.Arithmetic.StructuralRightStepCharacter
import OrbitalMasses.IntegralGeometry.AnalyticIntersectionStep

/-! A complete concrete right Fourier step: actual upper-block subgroup,
actual character, actual extension orbit, and actual induced endomorphisms. -/
set_option maxHeartbeats 800000
noncomputable section
namespace A32.StructuralCharacters
open Matrix Finset
open scoped Classical BigOperators
open A32.AnalyticFourierOrbit A32.AnalyticInducedFourierFiber
open A32.AnalyticLittleGroupStep A32.AnalyticIntersectionStep
variable {K I : Type*} [Field K] [Fintype K] [Fintype I] [DecidableEq I]
variable {n : ℕ}

omit [Fintype K] in
theorem rightStep_split :
    SplitCondition (V := RightStepRows (K := K) (I := I) (n := n)) matrixRowAction (rightStepH (K := K) (I := I) (n := n)) :=
  rightStepH_split

omit [Fintype K] in
theorem rightStep_extends (ψ : AddChar K ℂ) (c : K)
    (η : RightStepB (K := K) (I := I) (n := n) →* ℂˣ) :
    ExtendsNormal matrixRowAction rightStepH (rightStepCharacter ψ c η) (rightStepReference ψ c) := by
  intro a ha
  rw [rightStepCharacter_normal,rightStepReference_apply]

theorem rightStep_extension_orbit (ψ : AddChar K ℂ) (hψ : ψ.IsPrimitive)
    (c : K) (hc : c ≠ 0) (η : RightStepB (K := K) (I := I) (n := n) →* ℂˣ)
    (ω : AddChar (RightStepRows (K := K) (I := I) (n := n)) ℂ)
    (hω : ExtendsNormal matrixRowAction rightStepH (rightStepCharacter ψ c η) ω) :
    ∃ b : inducingComplement matrixRowAction (rightStepH (K := K) (I := I) (n := n)),
      transportCharacter (additiveAction matrixRowAction b.val) (rightStepReference ψ c) = ω := by
  have hext (y : Fin (n+1) → K) : ω (Sum.elim 0 y) = dotChar ψ (Pi.single 0 c) y := by
    have ha : SemidirectProduct.inl (Multiplicative.ofAdd (Sum.elim (0 : I → K) y)) ∈ rightStepH :=
      rightStepH_inl_iff _ |>.mpr (fun _ => rfl)
    have hw := hω (Sum.elim 0 y) ha
    rw [rightStepCharacter_normal] at hw
    rw [← hw]
    simp [dotChar,Pi.single_apply,ite_mul]
  obtain ⟨b,hb⟩ := actual_extension_transitive ψ hψ (0 : Fin (n+1)) c hc ω hext
  refine ⟨⟨b.val,⟨b.property,fun _ => rfl⟩⟩,?_⟩
  exact hb

/-- No abstract category or support hypothesis remains in this concrete step.
Only finite field primitivity and nonzero first phase are required. -/
def concreteRightStepEndEquiv (ψ : AddChar K ℂ) (hψ : ψ.IsPrimitive)
    (c : K) (hc : c ≠ 0) (η : RightStepB (K := K) (I := I) (n := n) →* ℂˣ) :
    (fullInducedRepresentation (V := RightStepRows (K := K) (I := I) (n := n)) (L := GL (I ⊕ Fin (n+1)) K) matrixRowAction rightStepH (rightStepCharacter ψ c η)).IntertwiningMap
      (fullInducedRepresentation (V := RightStepRows (K := K) (I := I) (n := n)) (L := GL (I ⊕ Fin (n+1)) K) matrixRowAction rightStepH (rightStepCharacter ψ c η)) ≃ₗ[ℂ]
    (nextRepresentation (V := RightStepRows (K := K) (I := I) (n := n)) (L := GL (I ⊕ Fin (n+1)) K) matrixRowAction rightStepH (rightStepCharacter ψ c η)
      (rightStepReference ψ c)).IntertwiningMap
      (nextRepresentation (V := RightStepRows (K := K) (I := I) (n := n)) (L := GL (I ⊕ Fin (n+1)) K) matrixRowAction rightStepH (rightStepCharacter ψ c η)
        (rightStepReference ψ c)) :=
  canonicalOneStepEndEquiv _ _ _ _ rightStep_split (rightStep_extends ψ c η)
    (rightStep_extension_orbit ψ hψ c hc η)

theorem concreteRightStepEnd_finrank (ψ : AddChar K ℂ) (hψ : ψ.IsPrimitive)
    (c : K) (hc : c ≠ 0) (η : RightStepB (K := K) (I := I) (n := n) →* ℂˣ) :
    Module.finrank ℂ
      ((fullInducedRepresentation (V := RightStepRows (K := K) (I := I) (n := n)) (L := GL (I ⊕ Fin (n+1)) K) matrixRowAction rightStepH (rightStepCharacter ψ c η)).IntertwiningMap
        (fullInducedRepresentation (V := RightStepRows (K := K) (I := I) (n := n)) (L := GL (I ⊕ Fin (n+1)) K) matrixRowAction rightStepH (rightStepCharacter ψ c η))) =
    Module.finrank ℂ
      ((nextRepresentation (V := RightStepRows (K := K) (I := I) (n := n)) (L := GL (I ⊕ Fin (n+1)) K) matrixRowAction rightStepH (rightStepCharacter ψ c η)
        (rightStepReference ψ c)).IntertwiningMap
        (nextRepresentation (V := RightStepRows (K := K) (I := I) (n := n)) (L := GL (I ⊕ Fin (n+1)) K) matrixRowAction rightStepH (rightStepCharacter ψ c η)
          (rightStepReference ψ c))) :=
  (concreteRightStepEndEquiv ψ hψ c hc η).finrank_eq

end A32.StructuralCharacters
