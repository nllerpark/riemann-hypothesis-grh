-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.OrbitalGeometry.NonzeroKernelIncidence
import OrbitalMasses.OrbitalGeometry.WeightedFixer
noncomputable section
namespace A32.ProductFieldFourier
open New TrackA32 Finset Fintype Matrix Complex
open scoped Classical InnerProductSpace BigOperators

/-- Convert actual weighted nonzero fixer counts to the restricted directional sum. -/
theorem sum_nonzero_directionCost {V G : Type*} [Fintype V] [DecidableEq V] [Zero V] [Fintype G]
    (F : G → V → Prop) (w : G → ℝ) :
    ∑ v : V with v ≠ 0,directionCost F w v = ∑ g : G,(fixedDirections F g : ℝ)*w g := by
  have h := weighted_fixed_directions F w
  rw [Fintype.expect_eq_sum_div_card] at h
  have he : ∑ v : V with v ≠ 0,directionCost F w v = ∑ v : V,directionCost F w v := by
    rw [sum_filter]
    apply Finset.sum_congr rfl
    intro v _
    by_cases hv : v=0 <;> simp [hv,directionCost]
  rw [he]
  exact (div_left_inj' (by positivity : (card V : ℝ) ≠ 0)).mp h

/-- Strong finite-level incidence preserving precisely the original two weighted histograms. -/
theorem determinant_of_nonzero_fixed_directions {G H k n m : Type*} [Group G] [Fintype G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Field k] [Fintype k] [DecidableEq k]
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (π : G →* GL n k) (A B : Matrix n m k) (w : G → ℝ) (hw : ∀ s,0 ≤ w s)
    (u : G → H) (hu : ∀ a b,⟪u a,u b⟫_ℂ = (w (a⁻¹*b) : ℂ)) :
    let L := fun s (v : m → k) => A *ᵥ v=π s • (A *ᵥ v)
    let R := fun s (v : m → k) => B *ᵥ v=invTransposeGL (π s) • (B *ᵥ v)
    ((card k : ℝ)-1) * (∑ s : G with (Bᵀ*(π s).val*A).det=0,w s) ≤
      ((card k : ℝ)^card m-1)/(card k : ℝ)^card m *
      (∑ s,w s + Real.sqrt ((card k : ℝ)^card n)/2 *
        ((∑ s,(fixedDirections L s : ℝ)*w s)+(∑ s,(fixedDirections R s : ℝ)*w s))) := by
  intro L R
  have h := sub_one_card_mul_sum_det_eq_zero_le π A B hw hu
    (directionCost L w) (directionCost R w)
    (fun v hv => by simp [directionCost,L,hv])
    (fun v hv => by simp [directionCost,R,hv])
  rw [sum_nonzero_directionCost L w,sum_nonzero_directionCost R w] at h
  exact h

end A32.ProductFieldFourier
