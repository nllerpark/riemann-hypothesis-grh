-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.IntegralGeometry.StructuralRightNextSubgroup

/-! Concrete full-row geometry for removing the left chain of a hook. The
base levels are arbitrary; each new left coordinate is a strict minimum. -/
noncomputable section
namespace A32.StructuralCharacters
open Matrix A32.AnalyticMatrixLittleGroup
open scoped Classical BigOperators
variable {K I : Type*} [Field K] [Fintype I] [DecidableEq I]
variable {n : ℕ}

def leftBlockLevel (base : I → ℕ) : I ⊕ Fin n → ℕ :=
  Sum.elim (fun i => n+base i) (fun a => a.val)

omit [Fintype I] [DecidableEq I] in
theorem leftBlockLevel_embed (base : I → ℕ) (i : I ⊕ Fin n) :
    leftBlockLevel base (rightEmbed i) = leftBlockLevel base i+1 := by
  cases i with
  | inl i => change n+1+base i = n+base i+1; omega
  | inr i => rfl

/-- Every column in the minimum block is fixed pointwise by the actual
unitriangular group, including a distinguished vector in a larger middle block. -/
theorem unitriangular_minimal_column {J : Type*} [Fintype J] [DecidableEq J]
    (lev : J → ℕ) (g : New.unitriangular lev K) (j : J) (hj : lev j=0) (i : J) :
    g.val i j = (1 : Matrix J J K) i j := by
  exact g.property i j (by change lev j ≤ lev i; rw [hj]; exact Nat.zero_le _)

theorem unitriangular_minimal_vector {J : Type*} [Fintype J] [DecidableEq J]
    (lev : J → ℕ) (g : New.unitriangular lev K) (j : J) (hj : lev j=0) (c : K) :
    g.val.val *ᵥ Pi.single j c = Pi.single j c := by
  ext i
  change (fun a : J => g.val i a) ⬝ᵥ (Pi.single j c : J → K) = _
  rw [dotProduct_single]
  rw [unitriangular_minimal_column lev g j hj]
  simp [Matrix.one_apply,Pi.single_apply,eq_comm,ite_mul]

theorem unitriangular_minimal_row {J : Type*} [Fintype J] [DecidableEq J]
    (lev : J → ℕ) (g : New.unitriangular lev K) (j : J) (hj : lev j=0) (a : J → K) :
    (a ᵥ* g.val.val) j = a j := by
  change (∑ i, a i*g.val i j)=_
  simp_rw [unitriangular_minimal_column lev g j hj]
  simp [Matrix.one_apply]

/-- No normal-row constraint remains at a left step: the literal old
unitriangular subgroup is exactly the full normal row times the next complement. -/
theorem leftReassembly_mem_iff (base : I → ℕ)
    (p : Multiplicative (I ⊕ Fin n → K) ⋊[matrixRowAction] GL (I ⊕ Fin n) K) :
    rightReassemblyGL p ∈ New.unitriangular (leftBlockLevel (n := n+1) base) K ↔
      p.right ∈ New.unitriangular (leftBlockLevel (n := n) base) K := by
  constructor
  · intro hp i j hij
    have h := hp (rightEmbed i) (rightEmbed j) (by simpa only [leftBlockLevel_embed,Nat.add_le_add_iff_right] using hij)
    rw [rightReassembly_tail_entry] at h
    simpa only [Matrix.one_apply,rightEmbed_injective.eq_iff] using h
  · intro hd i j hij
    rcases rightIndex_cases i with rfl | ⟨a,rfl⟩
    · rcases rightIndex_cases j with rfl | ⟨b,rfl⟩
      · exact rightReassembly_first_column p _
      · rw [leftBlockLevel_embed] at hij
        change leftBlockLevel base b+1 ≤ 0 at hij
        omega
    · rcases rightIndex_cases j with rfl | ⟨b,rfl⟩
      · exact rightReassembly_first_column p _
      · rw [rightReassembly_tail_entry]
        have h := hd a b (by simpa only [leftBlockLevel_embed,Nat.add_le_add_iff_right] using hij)
        simpa only [Matrix.one_apply,rightEmbed_injective.eq_iff] using h

end A32.StructuralCharacters
