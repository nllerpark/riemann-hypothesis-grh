-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.IntegralGeometry.StructuralRightStepGroup

/-! The concrete right-step character. Its normal phase is an ACTUAL group
homomorphism because the allowed complement fixes the first right-row value. -/
noncomputable section
namespace A32.StructuralCharacters
open Matrix Finset
open scoped Classical BigOperators
variable {K I : Type*} [Field K] [Fintype I] [DecidableEq I]
variable {n : ℕ}

abbrev RightStepB := New.unitriangular (rightBlockLevel (I := I) (n := n+1)) K

def rightStepProjection : rightStepH (K := K) (I := I) (n := n) →* RightStepB (K := K) (I := I) (n := n) where
  toFun p := ⟨p.val.right,p.property.1⟩
  map_one' := rfl
  map_mul' _ _ := rfl

def rightStepPhase (c : K) : rightStepH (K := K) (I := I) (n := n) →* Multiplicative K where
  toFun p := Multiplicative.ofAdd (c*p.val.left.toAdd (Sum.inr 0))
  map_one' := by simp
  map_mul' a b := by
    change c*(a.val.left.toAdd (Sum.inr 0) +
      rowActionAdd a.val.right b.val.left.toAdd (Sum.inr 0)) =
      c*a.val.left.toAdd (Sum.inr 0)+c*b.val.left.toAdd (Sum.inr 0)
    rw [rightBlock_row_first a.val.right a.property.1 _ b.property.2,mul_add]

def rightStepCharacter (ψ : AddChar K ℂ) (c : K) (η : RightStepB (K := K) (I := I) (n := n) →* ℂˣ) :
    rightStepH (K := K) (I := I) (n := n) →* ℂˣ :=
  (ψ.toMonoidHom.toHomUnits.comp (rightStepPhase c)) * (η.comp rightStepProjection)

theorem rightStepCharacter_apply (ψ : AddChar K ℂ) (c : K)
    (η : RightStepB (K := K) (I := I) (n := n) →* ℂˣ) (p : rightStepH) :
    (rightStepCharacter ψ c η p : ℂ) =
      ψ (c*p.val.left.toAdd (Sum.inr 0)) * (η (rightStepProjection p) : ℂ) := rfl

theorem rightStepCharacter_normal (ψ : AddChar K ℂ) (c : K)
    (η : RightStepB (K := K) (I := I) (n := n) →* ℂˣ)
    (a : RightStepRows (K := K) (I := I) (n := n))
    (ha : SemidirectProduct.inl (Multiplicative.ofAdd a) ∈ rightStepH) :
    (rightStepCharacter ψ c η ⟨SemidirectProduct.inl (Multiplicative.ofAdd a),ha⟩ : ℂ) =
      ψ (c*a (Sum.inr 0)) := by
  rw [rightStepCharacter_apply]
  have h : rightStepProjection ⟨SemidirectProduct.inl (Multiplicative.ofAdd a),ha⟩ =
      (1 : RightStepB (K := K) (I := I) (n := n)) := rfl
  rw [h,map_one,Units.val_one,mul_one]
  rfl

theorem rightStepCharacter_section (ψ : AddChar K ℂ) (c : K)
    (η : RightStepB (K := K) (I := I) (n := n) →* ℂˣ) (b : RightStepB) :
    rightStepCharacter ψ c η ⟨SemidirectProduct.inr b.val,⟨b.property,fun _ => rfl⟩⟩ = η b := by
  apply Units.ext
  rw [rightStepCharacter_apply]
  change ψ (c*0) * (η b : ℂ) = _
  simp

abbrev rightStepReference (ψ : AddChar K ℂ) (c : K) :
    AddChar (RightStepRows (K := K) (I := I) (n := n)) ℂ :=
  dotChar ψ (Sum.elim 0 (Pi.single (0 : Fin (n+1)) c))

theorem rightStepReference_apply (ψ : AddChar K ℂ) (c : K)
    (a : RightStepRows (K := K) (I := I) (n := n)) :
    rightStepReference ψ c a = ψ (c*a (Sum.inr 0)) := by
  simp [rightStepReference,dotChar,Pi.single_apply,ite_mul]

end A32.StructuralCharacters
