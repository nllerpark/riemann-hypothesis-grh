-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.Determinants.StructuralHookUniform

/-! Uniform finite-place aggregation of the independently derived hook bound.
The application to actual residue characters is a separate identified bridge. -/
namespace A32.HookProductBudget
open scoped BigOperators

/-- A finite product with small nonnegative total increment has linear cost. -/
theorem product_error_le_twice_sum {ι : Type*} (s : Finset ι) (e : ι → ℝ)
    (he : ∀ i, 0 ≤ e i) (hs : (∑ i ∈ s, e i) ≤ 1/2) :
    (∏ i ∈ s, (1+e i)) - 1 ≤ 2 * ∑ i ∈ s, e i := by
  have h0 : 0 ≤ ∑ i ∈ s, e i := Finset.sum_nonneg fun i _ => he i
  have h1 : (∑ i ∈ s, e i) < 1 := by linarith
  have hp := (Real.prod_one_add_le_exp_sum s he).trans
    (Real.exp_bound_div_one_sub_of_interval h0 h1)
  have hd : 0 < 1 - ∑ i ∈ s, e i := by linarith
  have hq : 1/(1-∑ i ∈ s, e i) ≤ 1+2*∑ i ∈ s, e i := by
    apply (div_le_iff₀ hd).2
    nlinarith
  linarith


/-- At most 2b sites cover both level primes. Local 8b^-39 errors aggregate
to at most b^-36. No fixed-rank asymptotic is used. -/
theorem all_places_budget {ι : Type*} (s : Finset ι) (e : ι → ℝ)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1/1000)
    (he : ∀ i, 0 ≤ e i) (hlocal : ∀ i ∈ s, e i ≤ 8*t^39)
    (hcard : (s.card:ℝ)*t ≤ 2) :
    (∏ i ∈ s, (1+e i)) - 1 ≤ t^36 := by
  have htone : t ≤ 1 := by linarith
  have hsum : (∑ i ∈ s, e i) ≤ 16*t^38 := by
    have h := Finset.sum_le_sum hlocal
    simp only [Finset.sum_const, nsmul_eq_mul] at h
    have hc := mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ 8*t^38)
    have heq : t^39 = t^38*t := by ring
    rw [heq] at h
    nlinarith
  have hp : t^38 ≤ t := by simpa using (pow_le_pow_of_le_one ht htone (by norm_num : 1 ≤ 38))
  have hs : (∑ i ∈ s, e i) ≤ 1/2 := by nlinarith
  have hprod := product_error_le_twice_sum s e he hs
  have ht2 : 32*t^2 ≤ 1 := by nlinarith
  have hm := mul_le_mul_of_nonneg_right ht2 (by positivity : 0 ≤ t^36)
  have heq : t^38 = t^2*t^36 := by ring
  rw [heq] at hsum
  nlinarith

end A32.HookProductBudget
