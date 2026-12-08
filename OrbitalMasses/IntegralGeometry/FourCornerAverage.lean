-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.FourierAnalysis.JointFourierMean
noncomputable section
namespace A32.JointKernel
open Finset Fintype
open scoped Classical BigOperators

theorem sum_zero_add_nonzero {V : Type*} [Fintype V] [DecidableEq V] [Zero V]
    (f : V → ℝ) : (∑ v : V,f v) = f 0+∑ v : V with v ≠ 0,f v := by
  have h := sum_filter_add_sum_filter_not univ (fun v : V => v=0) f
  have he : (univ.filter fun v : V => v=0) = {0} := by ext; simp
  rw [he,sum_singleton] at h
  exact h.symm

theorem sum_pair_four_corners {V₀ V₁ : Type*} [Fintype V₀] [Fintype V₁]
    [DecidableEq V₀] [DecidableEq V₁] [Zero V₀] [Zero V₁]
    (f : V₀ → V₁ → ℝ) :
    (∑ v₀ : V₀,∑ v₁ : V₁,f v₀ v₁) = f 0 0+
      (∑ v₁ : V₁ with v₁ ≠ 0,f 0 v₁)+
      (∑ v₀ : V₀ with v₀ ≠ 0,f v₀ 0)+
      (∑ v₀ : V₀ with v₀ ≠ 0,∑ v₁ : V₁ with v₁ ≠ 0,f v₀ v₁) := by
  rw [sum_zero_add_nonzero]
  simp_rw [sum_zero_add_nonzero]
  rw [sum_add_distrib]
  ring

/-- Exact accounting of the four v-axis sectors, with both y origins removed.
The two mixed arrays are joint costs; no factorization is a premise. -/
theorem four_corner_average_le {V₀ V₁ : Type*} [Fintype V₀] [Fintype V₁]
    [DecidableEq V₀] [DecidableEq V₁] [Zero V₀] [Zero V₁]
    (f : V₀ → V₁ → V₀ → V₁ → ℝ) (T r₀ r₁ r₀₁ : ℝ)
    (R₀ L₀ : V₀ → ℝ) (R₁ L₁ : V₁ → ℝ) (R₀₁ L₀₁ : V₀ → V₁ → ℝ)
    (h₀₀ : ∀ y₀ y₁,y₀ ≠ 0 → y₁ ≠ 0 → f y₀ y₁ 0 0 ≤ T)
    (h₁₀ : ∀ y₀ y₁ v₀,y₀ ≠ 0 → y₁ ≠ 0 → v₀ ≠ 0 →
      f y₀ y₁ v₀ 0 ≤ r₀/2*(R₀ y₀+L₀ v₀))
    (h₀₁ : ∀ y₀ y₁ v₁,y₀ ≠ 0 → y₁ ≠ 0 → v₁ ≠ 0 →
      f y₀ y₁ 0 v₁ ≤ r₁/2*(R₁ y₁+L₁ v₁))
    (h₁₁ : ∀ y₀ y₁ v₀ v₁,y₀ ≠ 0 → y₁ ≠ 0 → v₀ ≠ 0 → v₁ ≠ 0 →
      f y₀ y₁ v₀ v₁ ≤ r₀₁/2*(R₀₁ y₀ y₁+L₀₁ v₀ v₁)) :
    (∑ y₀ : V₀ with y₀ ≠ 0,∑ y₁ : V₁ with y₁ ≠ 0,
      𝔼 v₀ : V₀,𝔼 v₁ : V₁,f y₀ y₁ v₀ v₁) ≤
    ((#{v : V₀ | v ≠ 0} : ℝ)/card V₀)*((#{v : V₁ | v ≠ 0} : ℝ)/card V₁)*
      (T+r₀/2*((∑ y₀ : V₀ with y₀ ≠ 0,R₀ y₀)+(∑ v₀ : V₀ with v₀ ≠ 0,L₀ v₀))+
        r₁/2*((∑ y₁ : V₁ with y₁ ≠ 0,R₁ y₁)+(∑ v₁ : V₁ with v₁ ≠ 0,L₁ v₁))+
        r₀₁/2*((∑ y₀ : V₀ with y₀ ≠ 0,∑ y₁ : V₁ with y₁ ≠ 0,R₀₁ y₀ y₁)+
          (∑ v₀ : V₀ with v₀ ≠ 0,∑ v₁ : V₁ with v₁ ≠ 0,L₀₁ v₀ v₁))) := by
  have sum_bound (y₀ : V₀) (y₁ : V₁) (hy₀ : y₀ ≠ 0) (hy₁ : y₁ ≠ 0) :
      (∑ v₀ : V₀,∑ v₁ : V₁,f y₀ y₁ v₀ v₁) ≤
      T+(∑ v₁ : V₁ with v₁ ≠ 0,r₁/2*(R₁ y₁+L₁ v₁))+
        (∑ v₀ : V₀ with v₀ ≠ 0,r₀/2*(R₀ y₀+L₀ v₀))+
        (∑ v₀ : V₀ with v₀ ≠ 0,∑ v₁ : V₁ with v₁ ≠ 0,
          r₀₁/2*(R₀₁ y₀ y₁+L₀₁ v₀ v₁)) := by
    rw [sum_pair_four_corners]
    apply add_le_add
    · apply add_le_add
      · exact add_le_add (h₀₀ y₀ y₁ hy₀ hy₁)
          (Finset.sum_le_sum fun v₁ hv₁ => h₀₁ y₀ y₁ v₁ hy₀ hy₁ (mem_filter.mp hv₁).2)
      · exact Finset.sum_le_sum fun v₀ hv₀ => h₁₀ y₀ y₁ v₀ hy₀ hy₁ (mem_filter.mp hv₀).2
    · exact Finset.sum_le_sum fun v₀ hv₀ => Finset.sum_le_sum fun v₁ hv₁ =>
        h₁₁ y₀ y₁ v₀ v₁ hy₀ hy₁ (mem_filter.mp hv₀).2 (mem_filter.mp hv₁).2
  calc
    _ = ∑ y₀ : V₀ with y₀ ≠ 0,∑ y₁ : V₁ with y₁ ≠ 0,
        (∑ v₀ : V₀,∑ v₁ : V₁,f y₀ y₁ v₀ v₁)/((card V₁ : ℝ)*card V₀) := by
      simp only [Fintype.expect_eq_sum_div_card,←sum_div,div_div]
    _ ≤ ∑ y₀ : V₀ with y₀ ≠ 0,∑ y₁ : V₁ with y₁ ≠ 0,
        (T+(∑ v₁ : V₁ with v₁ ≠ 0,r₁/2*(R₁ y₁+L₁ v₁))+
          (∑ v₀ : V₀ with v₀ ≠ 0,r₀/2*(R₀ y₀+L₀ v₀))+
          (∑ v₀ : V₀ with v₀ ≠ 0,∑ v₁ : V₁ with v₁ ≠ 0,
            r₀₁/2*(R₀₁ y₀ y₁+L₀₁ v₀ v₁)))/((card V₁ : ℝ)*card V₀) := by
      apply Finset.sum_le_sum
      intro y₀ hy₀
      apply Finset.sum_le_sum
      intro y₁ hy₁
      exact div_le_div_of_nonneg_right (sum_bound y₀ y₁ (mem_filter.mp hy₀).2
        (mem_filter.mp hy₁).2) (by positivity)
    _ = _ := by
      simp only [←sum_div,mul_add,sum_add_distrib,sum_const,nsmul_eq_mul,←mul_sum]
      ring

end A32.JointKernel
