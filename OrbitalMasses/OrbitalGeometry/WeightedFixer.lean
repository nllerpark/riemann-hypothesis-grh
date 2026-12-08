-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import New.A30.AveragedIncidence

noncomputable section
namespace TrackA32
open New Finset Fintype Matrix Complex
open scoped Classical InnerProductSpace BigOperators

/-- Number of nonzero frame directions fixed by a specified group element. -/
def fixedDirections {V G : Type*} [Fintype V] [Zero V] (F : G → V → Prop) (g : G) : ℕ :=
  (univ.filter fun v ↦ v ≠ 0 ∧ F g v).card

def directionCost {V G : Type*} [Zero V] [Fintype G]
    (F : G → V → Prop) (w : G → ℝ) (v : V) : ℝ :=
  if v = 0 then 0 else ∑ g : G with F g v, w g

/-- Exact weighted flag incidence, retaining the actual arithmetic weight on each element. -/
theorem weighted_fixed_directions {V G : Type*} [Fintype V] [Zero V] [Fintype G]
    (F : G → V → Prop) (w : G → ℝ) :
    (𝔼 v : V, directionCost F w v) =
    (∑ g : G, (fixedDirections F g:ℝ)*w g)/card V := by
  classical
  unfold directionCost
  rw [Fintype.expect_eq_sum_div_card]
  congr 1
  calc
    _ = ∑ v : V, ∑ g : G, if v ≠ 0 ∧ F g v then w g else 0 := by
      apply Finset.sum_congr rfl
      intro v _
      by_cases hv : v = 0 <;> simp [hv, sum_filter]
    _ = _ := by
      rw [sum_comm]
      apply Finset.sum_congr rfl
      intro g _
      rw [← sum_filter]
      simp [fixedDirections]


/-- SPADES determinant incidence in terms of each element's two nonzero
fixed-direction counts. No pointwise stabilizer estimate is a premise. -/
theorem determinant_of_fixed_directions {G H k n m : Type*} [Group G] [Fintype G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Field k] [Fintype k] [DecidableEq k]
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (π : G →* GL n k) (A B : Matrix n m k) (w : G → ℝ) (hw : ∀ s, 0 ≤ w s)
    (u : G → H) (hu : ∀ a b, ⟪u a,u b⟫_ℂ = (w (a⁻¹*b):ℂ)) :
    let L := fun s (v : m → k) ↦ A *ᵥ v = π s • (A *ᵥ v)
    let R := fun s (v : m → k) ↦ B *ᵥ v = invTransposeGL (π s) • (B *ᵥ v)
    (card k:ℝ) * (∑ s : G with (Bᵀ * (π s).val * A).det = 0, w s) ≤
      2 * ∑ s, w s + Real.sqrt ((card k:ℝ)^card n) *
      ((∑ s, (fixedDirections L s:ℝ)*w s) + (∑ s, (fixedDirections R s:ℝ)*w s))/2 := by
  classical
  intro L R
  let cost (F : G → (m → k) → Prop) (v : m → k) : ℝ :=
    directionCost F w v
  have hcost (F : G → (m → k) → Prop) (v : m → k) : 0 ≤ cost F v := by
    dsimp [cost,directionCost]; split <;> first | exact le_rfl | exact sum_nonneg (fun s _ ↦ hw s)
  have h := New.card_mul_sum_det_eq_zero_le_averaged π A B hw hu (cost L) (cost R)
    (hcost L) (hcost R) (fun v hv ↦ by simp [cost,directionCost,L,hv])
    (fun v hv ↦ by simp [cost,directionCost,R,hv]) (Y:=((𝔼 v, cost L v)+(𝔼 v, cost R v))/2) (by linarith)
  apply h.trans_eq
  dsimp only [cost]
  rw [weighted_fixed_directions L w, weighted_fixed_directions R w, Fintype.card_fun, Nat.cast_pow]
  have hp : (card k:ℝ) ≠ 0 := by positivity
  field_simp

end TrackA32
