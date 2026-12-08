-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import Mathlib

/-! Finite conjugacy-overlap infrastructure. These are identities for actual
finite group averages, not assumed arithmetic estimates or a p-adic tail bound. -/
namespace A32.StructuralFinite
open scoped BigOperators

section Action
variable {H X : Type*} [Group H] [Fintype H] [Fintype X] [MulAction H X]


omit [Fintype H] in
theorem correlation_reindex (f : X → ℂ) (h k : H) :
    ∑ x : X, f (h • x) * star (f (k • x)) =
      ∑ x : X, f ((h * k⁻¹) • x) * star (f x) := by
  refine Fintype.sum_equiv (MulAction.toPerm k) _ _ ?_
  intro x
  simp only [MulAction.toPerm_apply]
  rw [← mul_smul, mul_assoc, inv_mul_cancel, mul_one]

end Action

section Conjugation
variable {G : Type*} [Group G] [Fintype G]

noncomputable def conjugacyAverage (Z : Subgroup G) [Fintype Z] (f : G → ℂ) (x : G) : ℂ :=
  (Fintype.card Z : ℂ)⁻¹ * ∑ z : Z, f (z.val * x * z.val⁻¹)


end Conjugation

section Character
variable {H : Type*} [Group H] [Fintype H]

end Character
end A32.StructuralFinite
