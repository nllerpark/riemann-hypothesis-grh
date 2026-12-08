-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.IntegralGeometry.StructuralPrefixKernelCount

/-! Exact weighted average of original nonzero kernel tests.
No positivity or independence of the weights is assumed. -/
noncomputable section
namespace A32.StructuralPrefix
open Finset Fintype
open scoped Classical BigOperators
variable {K : Type*} [Field K] [Fintype K] {l : ℕ}
variable {V : Type*} [AddCommGroup V] [Module K V]

theorem real_card_nonzero_kernel (F : (Fin l → K) →ₗ[K] V) :
    (#{v : Fin l → K | v ≠ 0 ∧ F v = 0} : ℝ) =
      (Fintype.card K : ℝ)^Module.finrank K (LinearMap.ker F) - 1 := by
  rw [← Fintype.card_subtype,← Nat.card_eq_fintype_card,card_nonzero_kernel]
  have hp : 1 ≤ Fintype.card K ^ Module.finrank K (LinearMap.ker F) :=
    one_le_pow₀ (Nat.one_le_iff_ne_zero.mpr Fintype.card_ne_zero)
  rw [Nat.cast_sub hp,Nat.cast_pow,Nat.cast_one]

theorem nonzero_kernel_constant_sum (F : (Fin l → K) →ₗ[K] V) (c : ℝ) :
    (∑ v : Fin l → K, if v ≠ 0 ∧ F v = 0 then c else 0) =
      ((Fintype.card K : ℝ)^Module.finrank K (LinearMap.ker F) - 1)*c := by
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,real_card_nonzero_kernel]

/-- The nonzero directional test average is exactly the kernel-count-weighted
sum. The denominator is q^l, not q^l−1: the zero test has value zero. -/
theorem nonzero_kernel_weighted_average {I : Type*} [Fintype I]
    (F : I → (Fin l → K) →ₗ[K] V) (Θ : I → ℝ) :
    (𝔼 v : Fin l → K, ∑ i : I with v ≠ 0 ∧ F i v = 0, Θ i) =
      (∑ i : I, ((Fintype.card K : ℝ)^Module.finrank K (LinearMap.ker (F i))-1)*Θ i) /
        (Fintype.card K : ℝ)^l := by
  simp only [Fintype.expect_eq_sum_div_card,Finset.sum_filter,Fintype.card_fun,
    Fintype.card_fin,Nat.cast_pow]
  rw [Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact nonzero_kernel_constant_sum (F i) (Θ i)

end A32.StructuralPrefix
