-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.Determinants.HookProductBudget

/-! A sufficient actual finite-source budget needing only the elementary
mirabolic bound, rather than the stronger hook characteristic-map formula. -/
namespace A32.MirabolicSourceBudget
open scoped BigOperators

theorem local_mirabolic_budget {t τ e : ℝ} {k : ℕ}
    (ht : 0 ≤ t) (ht1 : t ≤ 1/1000) (hτ : 0 ≤ τ) (hτt : τ ≤ t^10)
    (hk : 3 ≤ k) (he : e ≤ 4*τ^(k+1)) : e ≤ 8*t^39 := by
  have htone : t ≤ 1 := by linarith
  have htp : t^10 ≤ t := by
    simpa using (pow_le_pow_of_le_one ht htone (by norm_num : 1 ≤ 10))
  have hτone : τ ≤ 1 := by linarith
  have hp : τ^(k+1) ≤ τ^4 := pow_le_pow_of_le_one hτ hτone (by omega)
  have h40 : τ^4 ≤ t^40 := by
    calc τ^4 ≤ (t^10)^4 := pow_le_pow_left₀ hτ hτt _
         _ = t^40 := by rw [← pow_mul]
  have h39 : t^40 ≤ t^39 := pow_le_pow_of_le_one ht htone (by norm_num)
  nlinarith [pow_nonneg ht 39]

/-- The full nonuniform finite-source product closes from elementary
mirabolic errors, uniformly across ranks and residue fields. -/
theorem all_places_mirabolic_budget {ι : Type*} (s : Finset ι)
    (e τ : ι → ℝ) (k : ι → ℕ) {t : ℝ}
    (ht : 0 ≤ t) (ht1 : t ≤ 1/1000) (he : ∀ i, 0 ≤ e i)
    (hτ : ∀ i ∈ s, 0 ≤ τ i) (hτt : ∀ i ∈ s, τ i ≤ t^10)
    (hk : ∀ i ∈ s, 3 ≤ k i) (hlocal : ∀ i ∈ s, e i ≤ 4*(τ i)^(k i+1))
    (hcard : (s.card:ℝ)*t ≤ 2) :
    (∏ i ∈ s, (1+e i)) - 1 ≤ t^36 := by
  apply A32.HookProductBudget.all_places_budget s e ht ht1 he
  · intro i hi
    exact local_mirabolic_budget ht ht1 (hτ i hi) (hτt i hi) (hk i hi) (hlocal i hi)
  · exact hcard


end A32.MirabolicSourceBudget
