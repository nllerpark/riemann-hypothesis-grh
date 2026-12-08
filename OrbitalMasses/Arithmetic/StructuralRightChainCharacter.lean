-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.Arithmetic.StructuralRightStepCharacter
import OrbitalMasses.IntegralGeometry.StructuralUnitriangularCard

/-! Actual multiplicative characters on the right-step complement, preserving
all adjacent coefficients. No representation estimate is assumed. -/
noncomputable section
namespace A32.StructuralCharacters
open Matrix Finset
open scoped Classical BigOperators
variable {K I : Type*} [Field K] [Fintype I] [DecidableEq I]
variable {n : ℕ}

theorem unitriangular_adjacent_mul {J : Type*} [Fintype J] [DecidableEq J]
    (level : J → ℕ) (g h : New.unitriangular level K)
    (a b : J) (hab : level b=level a+1) :
    (g*h).val a b = g.val a b+h.val a b := by
  have hne : a ≠ b := by intro he; subst b; omega
  have hsum : ∑ j, g.val a j*h.val j b = g.val a a*h.val a b+g.val a b*h.val b b := by
    apply Fintype.sum_eq_add a b hne
    intro j ⟨hja,hjb⟩
    by_cases hj : level j ≤ level a
    · rw [g.property a j hj]
      simp [Ne.symm hja]
    · have hh : level b ≤ level j := by omega
      rw [h.property j b hh]
      simp [hjb]
  change (∑ j, g.val a j*h.val j b) = _
  rw [hsum,g.property a a le_rfl,h.property b b le_rfl]
  simp [add_comm]

def rightChainRoot (c : Fin n → K) : RightStepB (K := K) (I := I) (n := n) →* Multiplicative K where
  toFun g := Multiplicative.ofAdd (∑ a : Fin n, c a*g.val (Sum.inr a.castSucc) (Sum.inr a.succ))
  map_one' := by
    change (∑ a : Fin n, c a*(1 : Matrix (I ⊕ Fin (n+1)) (I ⊕ Fin (n+1)) K)
      (Sum.inr a.castSucc) (Sum.inr a.succ)) = 0
    apply Finset.sum_eq_zero
    intro a _
    have ha : a.castSucc ≠ a.succ := by intro h; have := congrArg Fin.val h; simp at this
    simp [ha]
  map_mul' g h := by
    change (∑ a : Fin n, c a*(g*h).val (Sum.inr a.castSucc) (Sum.inr a.succ)) = _+_
    have hm (a : Fin n) : (g*h).val (Sum.inr a.castSucc) (Sum.inr a.succ) =
        g.val (Sum.inr a.castSucc) (Sum.inr a.succ)+h.val (Sum.inr a.castSucc) (Sum.inr a.succ) := by
      apply unitriangular_adjacent_mul
      rfl
    simp_rw [hm,mul_add]
    exact Finset.sum_add_distrib

def rightChainCharacter (ψ : AddChar K ℂ) (c : Fin n → K) :
    RightStepB (K := K) (I := I) (n := n) →* ℂˣ :=
  ψ.toMonoidHom.toHomUnits.comp (rightChainRoot c)


theorem rightChainRoot_succ (c : Fin (n+1) → K)
    (g : RightStepB (K := K) (I := I) (n := n+1)) :
    (rightChainRoot c g).toAdd = c 0*g.val (Sum.inr 0) (Sum.inr 1) +
      ∑ a : Fin n, c a.succ*g.val (Sum.inr a.castSucc.succ) (Sum.inr a.succ.succ) := by
  change (∑ a : Fin (n+1), c a*g.val (Sum.inr a.castSucc) (Sum.inr a.succ)) = _
  rw [Fin.sum_univ_succ]
  rfl

end A32.StructuralCharacters
