-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.IntegralGeometry.StructuralLeftEdgeTower

/-! Closed matrix phase of the explicitly constructed left-edge tower. -/
noncomputable section
namespace A32.StructuralCharacters
open Matrix Finset
open scoped Classical BigOperators
variable {K I E : Type*} [Field K] [Fintype I] [DecidableEq I] [Fintype E]

def leftSpine (j : I) (n : ℕ) : Fin (n+1) → I ⊕ Fin n := Fin.snoc Sum.inr (Sum.inl j)

omit [Fintype I] [DecidableEq I] in
theorem leftHead_eq_spine (j : I) (n : ℕ) : leftHead j n = leftSpine j n 0 := by
  cases n with
  | zero => rfl
  | succ n =>
    change Sum.inr (0 : Fin (n+1)) = leftSpine j (n+1) (0 : Fin (n+1)).castSucc
    simp [leftSpine]

omit [Fintype I] [DecidableEq I] in
theorem leftSpine_embed (j : I) (n : ℕ) (a : Fin (n+1)) :
    rightEmbed (leftSpine j n a) = leftSpine j (n+1) a.succ := by
  refine Fin.lastCases ?_ (fun b => ?_) a
  · simp [leftSpine,rightEmbed]
  · change rightEmbed (leftSpine j n b.castSucc) = leftSpine j (n+1) b.succ.castSucc
    simp only [leftSpine,Fin.snoc_castSucc]
    rfl

omit [Fintype I] [DecidableEq I] in
/-- With unit left coefficients the recursive weighted-edge phase is exactly
the displayed left-chain sum plus the unchanged base phase, for ANY matrix. -/
theorem leftTowerPhase_uniform (s t : E → I) (a : E → K) (j : I) (n : ℕ)
    (M : Matrix (I ⊕ Fin n) (I ⊕ Fin n) K) :
    (∑ e : leftTowerEdges E n, leftTowerWeight a (fun _ => 1) n e *
      M (leftTowerSource s n e) (leftTowerTarget t j n e)) =
    (∑ e : E, a e*M (Sum.inl (s e)) (Sum.inl (t e))) +
      ∑ b : Fin n, M (leftSpine j n b.castSucc) (leftSpine j n b.succ) := by
  induction n with
  | zero =>
    simp [leftTowerEdges,leftTowerWeight,leftTowerSource,leftTowerTarget,Fin.sum_univ_zero]
    rfl
  | succ n ih =>
    change (∑ e : leftTowerEdges E n ⊕ Unit, (Sum.elim (leftTowerWeight a (fun _ => 1) n) (fun _ => 1)) e *
      M (leftEdgeSource (leftTowerSource s n) e) (leftEdgeTarget (leftTowerTarget t j n) (leftHead j n) e)) = _
    rw [Fintype.sum_sum_type]
    simp only [leftEdgeSource,leftEdgeTarget,Sum.elim_inl,Sum.elim_inr,Finset.univ_unique,Finset.sum_singleton,one_mul]
    have ht := ih (M.submatrix rightEmbed rightEmbed)
    change (∑ e, leftTowerWeight a (fun _ => 1) n e *
      M (rightEmbed (leftTowerSource s n e)) (rightEmbed (leftTowerTarget t j n e))) = _ at ht
    rw [ht]
    simp only [Matrix.submatrix_apply,rightEmbed,Sum.map_inl,id_eq]
    rw [Fin.sum_univ_succ]
    have hfirst : M (Sum.inr 0) (Sum.map id Fin.succ (leftHead j n)) =
        M (leftSpine j (n+1) (0 : Fin (n+1)).castSucc) (leftSpine j (n+1) (0 : Fin (n+1)).succ) := by
      rw [leftHead_eq_spine]
      change M (Sum.inr 0) (rightEmbed (leftSpine j n 0)) = _
      rw [leftSpine_embed]
      simp [leftSpine]
    rw [hfirst]
    have htail : (∑ b : Fin n, M (Sum.map id Fin.succ (leftSpine j n b.castSucc))
        (Sum.map id Fin.succ (leftSpine j n b.succ))) =
        ∑ b : Fin n, M (leftSpine j (n+1) b.succ.castSucc) (leftSpine j (n+1) b.succ.succ) := by
      apply Finset.sum_congr rfl
      intro b _
      change M (rightEmbed (leftSpine j n b.castSucc)) (rightEmbed (leftSpine j n b.succ)) = _
      rw [leftSpine_embed,leftSpine_embed]
      rfl
    rw [htail]
    abel

end A32.StructuralCharacters
