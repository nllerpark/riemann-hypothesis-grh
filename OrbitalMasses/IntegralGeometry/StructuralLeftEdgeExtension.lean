-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.IntegralGeometry.StructuralLeftReassembly
import OrbitalMasses.Arithmetic.StructuralEdgeCharacter

/-! Exact coefficient-preserving character recursion when a new minimum
left-chain coordinate is adjoined to an arbitrary base block. -/
noncomputable section
namespace A32.StructuralCharacters
open Matrix A32.AnalyticMatrixLittleGroup
open scoped Classical BigOperators
variable {K I E : Type*} [Field K] [Fintype I] [DecidableEq I] [Fintype E]
variable {n : ℕ}

def leftEdgeSource (s : E → I ⊕ Fin n) : E ⊕ Unit → I ⊕ Fin (n+1) :=
  Sum.elim (fun e => rightEmbed (s e)) (fun _ => Sum.inr 0)

def leftEdgeTarget (t : E → I ⊕ Fin n) (j : I ⊕ Fin n) : E ⊕ Unit → I ⊕ Fin (n+1) :=
  Sum.elim (fun e => rightEmbed (t e)) (fun _ => rightEmbed j)

omit [Fintype I] [DecidableEq I] [Fintype E] in
theorem leftExtendedEdges_adjacent (base : I → ℕ) (s t : E → I ⊕ Fin n)
    (h : ∀ e, leftBlockLevel base (t e)=leftBlockLevel base (s e)+1)
    (j : I ⊕ Fin n) (hj : leftBlockLevel base j=0) :
    ∀ e, leftBlockLevel base (leftEdgeTarget t j e) =
      leftBlockLevel base (leftEdgeSource s e)+1 := by
  intro e
  cases e with
  | inl e =>
    change leftBlockLevel base (rightEmbed (t e)) = leftBlockLevel base (rightEmbed (s e))+1
    rw [leftBlockLevel_embed,leftBlockLevel_embed,h e]
  | inr e =>
    change leftBlockLevel base (rightEmbed j) = 0+1
    rw [leftBlockLevel_embed,hj]

/-- Exact phase recursion on ACTUAL matrices: every old edge is retained and
the new edge has its displayed coefficient. The raw top row normalizes without
error because the old complement fixes the selected minimum column. -/
theorem leftExtendedRoot_reassembly (base : I → ℕ) (s t : E → I ⊕ Fin n) (a : E → K)
    (h : ∀ e, leftBlockLevel base (t e)=leftBlockLevel base (s e)+1)
    (j : I ⊕ Fin n) (hj : leftBlockLevel base j=0) (c : K)
    (p : Multiplicative (I ⊕ Fin n → K) ⋊[matrixRowAction] GL (I ⊕ Fin n) K)
    (hp : p.right ∈ New.unitriangular (leftBlockLevel base) K) :
    (edgeRoot (leftBlockLevel base) (leftEdgeSource s) (leftEdgeTarget t j)
      (Sum.elim a (fun _ => c)) (leftExtendedEdges_adjacent base s t h j hj)
      ⟨rightReassemblyGL p,(leftReassembly_mem_iff base p).mpr hp⟩).toAdd =
    c*p.left.toAdd j + (edgeRoot (leftBlockLevel base) s t a h ⟨p.right,hp⟩).toAdd := by
  change (∑ e : E ⊕ Unit, (Sum.elim a (fun _ => c)) e *
      (rightReassemblyGL p).val (leftEdgeSource s e) (leftEdgeTarget t j e)) = _
  rw [Fintype.sum_sum_type]
  simp only [leftEdgeSource,leftEdgeTarget,Sum.elim_inl,Sum.elim_inr,Finset.univ_unique,Finset.sum_singleton]
  simp_rw [rightReassembly_tail_entry,rightReassembly_first_entry]
  rw [unitriangular_minimal_row (leftBlockLevel base) ⟨p.right,hp⟩ j hj]
  exact add_comm _ _

theorem leftExtendedCharacter_reassembly (ψ : AddChar K ℂ)
    (base : I → ℕ) (s t : E → I ⊕ Fin n) (a : E → K)
    (h : ∀ e, leftBlockLevel base (t e)=leftBlockLevel base (s e)+1)
    (j : I ⊕ Fin n) (hj : leftBlockLevel base j=0) (c : K)
    (p : Multiplicative (I ⊕ Fin n → K) ⋊[matrixRowAction] GL (I ⊕ Fin n) K)
    (hp : p.right ∈ New.unitriangular (leftBlockLevel base) K) :
    (edgeCharacter ψ (leftBlockLevel base) (leftEdgeSource s) (leftEdgeTarget t j)
      (Sum.elim a (fun _ => c)) (leftExtendedEdges_adjacent base s t h j hj)
      ⟨rightReassemblyGL p,(leftReassembly_mem_iff base p).mpr hp⟩ : ℂ) =
    ψ (c*p.left.toAdd j) * (edgeCharacter ψ (leftBlockLevel base) s t a h ⟨p.right,hp⟩ : ℂ) := by
  change ψ ((edgeRoot (leftBlockLevel base) (leftEdgeSource s) (leftEdgeTarget t j)
    (Sum.elim a (fun _ => c)) (leftExtendedEdges_adjacent base s t h j hj)
    ⟨rightReassemblyGL p,(leftReassembly_mem_iff base p).mpr hp⟩).toAdd) = _
  rw [leftExtendedRoot_reassembly base s t a h j hj c p hp,AddChar.map_add_eq_mul]
  rfl

end A32.StructuralCharacters
