-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import Mathlib

/-! Adjacent-block inversion, used in the explicit Bessel phase calculation. -/
namespace A32.StructuralAdjacent
open scoped BigOperators
variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

/-- For two upper block-unitriangular inverse matrices, an immediately adjacent
block changes sign. Arbitrary entries farther above the diagonal do not enter. -/
theorem inverse_adjacent_entry (level : ι → ℕ) (u v : Matrix ι ι K)
    (huv : u*v=1)
    (hu : ∀ a b, level b ≤ level a → u a b = if a=b then 1 else 0)
    (hv : ∀ a b, level b ≤ level a → v a b = if a=b then 1 else 0)
    (a b : ι) (hab : level b=level a+1) : v a b = -u a b := by
  have hne : a ≠ b := by intro h; subst b; omega
  have hsum : ∑ j, u a j*v j b = u a a*v a b + u a b*v b b := by
    apply Fintype.sum_eq_add a b hne
    intro j ⟨hja,hjb⟩
    by_cases hj : level j ≤ level a
    · rw [hu a j hj]
      simp [Ne.symm hja]
    · have hh : level b ≤ level j := by omega
      rw [hv j b hh]
      simp [hjb]
  have hdiagU : u a a=1 := by simpa using hu a a le_rfl
  have hdiagV : v b b=1 := by simpa using hv b b le_rfl
  have hh := congrArg (fun m : Matrix ι ι K => m a b) huv
  rw [Matrix.mul_apply, hsum, hdiagU, hdiagV, one_mul, mul_one] at hh
  simp [hne] at hh
  exact eq_neg_of_add_eq_zero_left hh

end A32.StructuralAdjacent
