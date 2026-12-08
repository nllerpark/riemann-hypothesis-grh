-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.IntegralGeometry.StructuralRightReassembly

/-! The literal right-step output subgroup is the next right-step input,
proved from matrix entries, including the normalized-versus-raw row. -/
noncomputable section
namespace A32.StructuralCharacters
open Matrix A32.StructuralAffine A32.AnalyticMatrixLittleGroup
open scoped Classical BigOperators
variable {K I : Type*} [Field K] [Fintype I] [DecidableEq I]
variable {n : ℕ}

omit [Fintype I] [DecidableEq I] in
theorem rightEmbed_injective : Function.Injective (rightEmbed (I := I) (n := n)) := by
  intro i j hij
  cases i <;> cases j <;> simp_all [rightEmbed]

omit [Fintype I] [DecidableEq I] in
theorem rightEmbed_level_le (i j : I ⊕ Fin n) :
    rightBlockLevel (rightEmbed i) ≤ rightBlockLevel (rightEmbed j) ↔
      rightBlockLevel i ≤ rightBlockLevel j := by
  cases i <;> cases j <;> simp [rightEmbed,rightBlockLevel]

omit [Fintype I] [DecidableEq I] in
theorem rightIndex_cases (i : I ⊕ Fin (n+1)) :
    i=Sum.inr 0 ∨ ∃ j : I ⊕ Fin n, i=rightEmbed j := by
  cases i with
  | inl i => exact Or.inr ⟨Sum.inl i,rfl⟩
  | inr j => cases j using Fin.cases with
    | zero => exact Or.inl rfl
    | succ j => exact Or.inr ⟨Sum.inr j,rfl⟩

/-- Exact subgroup recursion: after moving the first chain coordinate to the
new distinguished vector, the old complement becomes the next constrained
row subgroup. This includes the converse direction. -/
theorem rightReassembly_mem_iff (p : RightStepAmbient (K := K) (I := I) (n := n)) :
    rightReassemblyGL p ∈ RightStepB (K := K) (I := I) (n := n+1) ↔ p ∈ rightStepH := by
  constructor
  · intro hp
    have hd : p.right ∈ RightStepB (K := K) (I := I) (n := n) := by
      intro i j hij
      have h := hp (rightEmbed i) (rightEmbed j) ((rightEmbed_level_le j i).mpr hij)
      rw [rightReassembly_tail_entry] at h
      simpa only [Matrix.one_apply,rightEmbed_injective.eq_iff] using h
    refine ⟨hd,fun i => ?_⟩
    have h := hp (Sum.inr 0) (Sum.inl i) (by change 0 ≤ 1; omega)
    have hr := rightReassembly_first_entry p (Sum.inl i)
    change (rightReassemblyGL p).val (Sum.inr 0) (Sum.inl i) = _ at hr
    rw [hr] at h
    have ha := rightBlock_row_left p.right⁻¹ (inv_mem hd) p.left.toAdd i
    change (p.left.toAdd ᵥ* (p.right⁻¹)⁻¹.val) (Sum.inl i) = p.left.toAdd (Sum.inl i) at ha
    rw [inv_inv] at ha
    rw [ha] at h
    simpa using h
  · rintro ⟨hd,ha⟩ i j hij
    rcases rightIndex_cases i with rfl | ⟨a,rfl⟩
    · rcases rightIndex_cases j with rfl | ⟨b,rfl⟩
      · exact rightReassembly_first_column p _
      · cases b with
        | inl b =>
          rw [rightReassembly_first_entry]
          have hr := rightBlock_row_left p.right⁻¹ (inv_mem hd) p.left.toAdd b
          change (p.left.toAdd ᵥ* (p.right⁻¹)⁻¹.val) (Sum.inl b) = p.left.toAdd (Sum.inl b) at hr
          rw [inv_inv] at hr
          rw [hr,ha b]
          rfl
        | inr b =>
          change b.val+2 ≤ 1 at hij
          omega
    · rcases rightIndex_cases j with rfl | ⟨b,rfl⟩
      · exact rightReassembly_first_column p _
      · rw [rightReassembly_tail_entry]
        have h := hd a b ((rightEmbed_level_le b a).mp hij)
        simpa only [Matrix.one_apply,rightEmbed_injective.eq_iff] using h

end A32.StructuralCharacters
