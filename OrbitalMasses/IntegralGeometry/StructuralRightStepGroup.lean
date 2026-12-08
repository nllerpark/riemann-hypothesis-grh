-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.OrbitalGeometry.StructuralConcreteExtensionOrbit

/-! The concrete right-step inducing subgroup in genuine mirabolic row
coordinates, including its normal intersection and zero-row split section. -/
noncomputable section
namespace A32.StructuralCharacters
open Matrix Finset
open scoped Classical BigOperators
variable {K I : Type*} [Field K] [Fintype I] [DecidableEq I]
variable {n : ℕ}

abbrev RightStepRows := I ⊕ Fin (n+1) → K
abbrev RightStepAmbient := Multiplicative (RightStepRows (K := K) (I := I) (n := n)) ⋊[matrixRowAction]
  GL (I ⊕ Fin (n+1)) K

theorem rightBlock_row_left (g : GL (I ⊕ Fin (n+1)) K)
    (hg : g ∈ New.unitriangular (rightBlockLevel (I := I)) K)
    (a : RightStepRows (K := K) (I := I) (n := n)) (i : I) :
    rowActionAdd g a (Sum.inl i) = a (Sum.inl i) := by
  have hcol (x : I ⊕ Fin (n+1)) : g⁻¹.val x (Sum.inl i) = (1 : Matrix (I ⊕ Fin (n+1)) (I ⊕ Fin (n+1)) K) x (Sum.inl i) := by
    apply (inv_mem hg : g⁻¹ ∈ New.unitriangular (rightBlockLevel (I := I)) K)
    change 0 ≤ rightBlockLevel x
    exact Nat.zero_le _
  change (∑ x, a x*g⁻¹.val x (Sum.inl i)) = _
  simp_rw [hcol]
  simp [Matrix.one_apply]

theorem rightBlock_row_first (g : GL (I ⊕ Fin (n+1)) K)
    (hg : g ∈ New.unitriangular (rightBlockLevel (I := I)) K)
    (a : RightStepRows (K := K) (I := I) (n := n)) (ha : ∀ i, a (Sum.inl i)=0) :
    rowActionAdd g a (Sum.inr 0) = a (Sum.inr 0) := by
  have hcol (j : Fin (n+1)) : g⁻¹.val (Sum.inr j) (Sum.inr 0) =
      (1 : Matrix (I ⊕ Fin (n+1)) (I ⊕ Fin (n+1)) K) (Sum.inr j) (Sum.inr 0) := by
    apply (inv_mem hg : g⁻¹ ∈ New.unitriangular (rightBlockLevel (I := I)) K)
    change 1 ≤ j.val+1
    omega
  change (∑ x, a x*g⁻¹.val x (Sum.inr 0)) = _
  rw [Fintype.sum_sum_type]
  simp [ha,hcol,Matrix.one_apply]

def rightStepH : Subgroup (RightStepAmbient (K := K) (I := I) (n := n)) where
  carrier := {p | p.right ∈ New.unitriangular (rightBlockLevel (I := I)) K ∧
    ∀ i, p.left.toAdd (Sum.inl i)=0}
  one_mem' := ⟨one_mem _,fun _ => rfl⟩
  mul_mem' {a b} ha hb := by
    refine ⟨mul_mem ha.1 hb.1,fun i => ?_⟩
    change a.left.toAdd (Sum.inl i) + rowActionAdd a.right b.left.toAdd (Sum.inl i) = 0
    rw [ha.2 i,rightBlock_row_left a.right ha.1,hb.2 i,add_zero]
  inv_mem' {a} ha := by
    refine ⟨inv_mem ha.1,fun i => ?_⟩
    change rowActionAdd a.right⁻¹ (-a.left.toAdd) (Sum.inl i) = 0
    rw [rightBlock_row_left a.right⁻¹ (inv_mem ha.1)]
    simp [ha.2 i]

theorem rightStepH_inl_iff (a : RightStepRows (K := K) (I := I) (n := n)) :
    SemidirectProduct.inl (Multiplicative.ofAdd a) ∈ rightStepH ↔
      ∀ i, a (Sum.inl i)=0 := by
  change ((1 : GL (I ⊕ Fin (n+1)) K) ∈ New.unitriangular rightBlockLevel K ∧ _) ↔ _
  simp

theorem rightStepH_complement :
    (rightStepH (K := K) (I := I) (n := n)).comap SemidirectProduct.inr =
      New.unitriangular (rightBlockLevel (I := I) (n := n+1)) K := by
  ext g
  constructor
  · intro hg
    exact hg.1
  · intro hg
    exact ⟨hg,fun _ => rfl⟩

theorem rightStepH_split (p : rightStepH (K := K) (I := I) (n := n)) :
    SemidirectProduct.inr p.val.right ∈ rightStepH :=
  ⟨p.property.1,fun _ => rfl⟩

end A32.StructuralCharacters
