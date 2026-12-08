-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.IntegralGeometry.StructuralFiniteAverage

/-! Concrete counting-L² contraction of finite conjugation averaging.
The group average and every subgroup average act on functions on the SAME
ambient group. In particular no subgroup/ambient volume ratio is missing.
These identities apply to arbitrary complex functions, including characters
extended by zero. They do not assume an arithmetic energy estimate. -/
namespace A32.AnalyticConjugacyTransfer
open scoped BigOperators
open A32.StructuralFinite
attribute [local instance] Classical.propDecidable

section Mean
variable {I : Type*} [Fintype I] [Nonempty I]

/-- Finite probability averaging contracts squared norm by Cauchy–Schwarz. -/
theorem norm_mean_sq_le (v : I → ℂ) :
    ‖(Fintype.card I : ℂ)⁻¹ * ∑ i, v i‖ ^ 2 ≤
      (Fintype.card I : ℝ)⁻¹ * ∑ i, ‖v i‖ ^ 2 := by
  have hc : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hs : ‖∑ i, v i‖ ^ 2 ≤ (Fintype.card I : ℝ) * ∑ i, ‖v i‖ ^ 2 := by
    calc
      _ ≤ (∑ i, ‖v i‖) ^ 2 := by
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _
      _ ≤ _ := by simpa using (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => ‖v i‖))
  simp only [norm_mul, norm_inv, norm_natCast, mul_pow]
  calc
    _ ≤ ((Fintype.card I : ℝ)⁻¹)^2 *
        ((Fintype.card I : ℝ) * ∑ i, ‖v i‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hs (sq_nonneg _)
    _ = _ := by field_simp

end Mean

section Conjugation
variable {G : Type*} [Group G] [Fintype G]

/-- Unnormalized counting-L² energy on the ambient finite group. -/
noncomputable def countingEnergy (f : G → ℂ) : ℝ := ∑ x, ‖f x‖ ^ 2

/-- Probability-normalized conjugation average over the full group. -/
noncomputable def fullAverage (f : G → ℂ) (x : G) : ℂ :=
  (Fintype.card G : ℂ)⁻¹ * ∑ g : G, f (g*x*g⁻¹)

theorem fullAverage_eq_top (f : G → ℂ) :
    fullAverage f = conjugacyAverage (⊤ : Subgroup G) f := by
  classical
  have hc := Fintype.card_congr (Subgroup.topEquiv (G := G)).toEquiv
  funext x
  unfold fullAverage conjugacyAverage
  rw [hc]
  congr 1
  symm
  exact Fintype.sum_equiv (Subgroup.topEquiv (G := G)).toEquiv _ _ (fun _ => rfl)

/-- Actual subgroup conjugation averaging is a contraction on ambient counting-L². -/
theorem subgroup_energy_le (P : Subgroup G) [Fintype P] (f : G → ℂ) :
    countingEnergy (conjugacyAverage P f) ≤ countingEnergy f := by
  classical
  unfold countingEnergy
  calc
    _ ≤ ∑ x : G, (Fintype.card P : ℝ)⁻¹ *
        ∑ p : P, ‖f (p.val*x*p.val⁻¹)‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro x _
      exact norm_mean_sq_le (fun p : P => f (p.val*x*p.val⁻¹))
    _ = (Fintype.card P : ℝ)⁻¹ * ∑ p : P, ∑ x : G,
        ‖f (p.val*x*p.val⁻¹)‖ ^ 2 := by rw [← Finset.mul_sum, Finset.sum_comm]
    _ = (Fintype.card P : ℝ)⁻¹ * ∑ _p : P, ∑ x : G, ‖f x‖ ^ 2 := by
      congr 1
      apply Finset.sum_congr rfl
      intro p _
      exact Fintype.sum_equiv ((Equiv.mulLeft p.val).trans (Equiv.mulRight p.val⁻¹)) _ _ (fun _ => rfl)
    _ = _ := by
      have hc : (Fintype.card P : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
      simp [hc]

/-- Averaging by a subgroup before averaging by the full group changes nothing. -/
theorem fullAverage_subgroupAverage (P : Subgroup G) [Fintype P] (f : G → ℂ) :
    fullAverage (conjugacyAverage P f) = fullAverage f := by
  classical
  have hc : (Fintype.card P : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  funext x
  unfold fullAverage conjugacyAverage
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hs (p : P) :
      (∑ g : G, f (p.val*(g*x*g⁻¹)*p.val⁻¹)) = ∑ g : G, f (g*x*g⁻¹) := by
    refine Fintype.sum_equiv (Equiv.mulLeft p.val) _ _ ?_
    intro g
    congr 1
    change p.val*(g*x*g⁻¹)*p.val⁻¹ = (p.val*g)*x*(p.val*g)⁻¹
    group
  simp_rw [hs]
  simp [hc]

/-- The central energy is bounded by the energy obtained from any subgroup.
The inequality compares two actual finite averages, without an assumed
projection axiom or an assumed commutation relation. -/
theorem full_energy_le_subgroup (P : Subgroup G) [Fintype P] (f : G → ℂ) :
    countingEnergy (fullAverage f) ≤ countingEnergy (conjugacyAverage P f) := by
  rw [← fullAverage_subgroupAverage P f, fullAverage_eq_top]
  exact subgroup_energy_le (⊤ : Subgroup G) (conjugacyAverage P f)

/-- Zero extension from a subgroup; the norm is still on the full ambient group. -/
noncomputable def zeroExtension (U : Subgroup G) (χ : U → ℂ) (g : G) : ℂ :=
  if hg : g ∈ U then χ ⟨g,hg⟩ else 0


end Conjugation
end A32.AnalyticConjugacyTransfer
