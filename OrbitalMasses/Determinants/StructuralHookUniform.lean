-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.Determinants.StructuralHookBudget

/-! The explicit scalar closed form from the finite hook characteristic-map
calculation. The identification with a group character remains an external
written bridge; the bound below is about this exact expression. -/
namespace A32.StructuralHook
open scoped BigOperators

theorem pochhammer_tail {t : ℝ} (k L : ℕ) :
    pochhammer t (k+L) = pochhammer t k *
      ∏ j ∈ Finset.range L, (1-t^(k+j+1)) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Nat.add_succ, pochhammer, ih, Finset.prod_range_succ]
    ring

theorem geometric_tail_identity (t : ℝ) (k L : ℕ) :
    (1-t) * (∑ j ∈ Finset.range L, t^(k+j+1)) =
      t^(k+1)-t^(k+L+1) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    rw [show k + (L+1) + 1 = (k+L+1)+1 by omega, pow_succ]
    ring

theorem pochhammer_tail_lower {t : ℝ} (ht : 0 ≤ t) (ht1 : t < 1) (k L : ℕ) :
    pochhammer t k * (1 - t^(k+1)/(1-t) + t^(k+L+1)/(1-t)) ≤
      pochhammer t (k+L) := by
  have hprod := product_one_sub_lower (Finset.range L) (fun j => t^(k+j+1))
    (fun j _ => ⟨pow_nonneg ht _, le_of_lt (pow_lt_one₀ ht ht1 (by omega))⟩)
  have hgeom := geometric_tail_identity t k L
  have hne : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  have hsum : (∑ j ∈ Finset.range L, t^(k+j+1)) =
      (t^(k+1)-t^(k+L+1))/(1-t) := by
    apply (eq_div_iff hne).2
    simpa [mul_comm] using hgeom
  rw [hsum] at hprod
  rw [pochhammer_tail]
  convert mul_le_mul_of_nonneg_left hprod (le_of_lt (pochhammer_pos ht ht1 k)) using 1
  ring

theorem pochhammer_tail_half {t : ℝ} (ht : 0 ≤ t) (ht2 : t ≤ 1/2) {k : ℕ}
    (hk : 1 ≤ k) (L : ℕ) : pochhammer t k ≤ 2 * pochhammer t (k+L) := by
  have ht1 : t < 1 := by linarith
  have hA := pochhammer_pos ht ht1 k
  have hd : 0 < 1-t := sub_pos.mpr ht1
  have hp : t^(k+1) ≤ t^2 := pow_le_pow_of_le_one ht (le_of_lt ht1) (by omega)
  have hq : t^2 ≤ (1-t)/2 := by nlinarith
  have hy : 0 ≤ t^(k+L+1) := pow_nonneg ht _
  have hl := pochhammer_tail_lower ht ht1 k L
  have hx : t^(k+1)/(1-t) ≤ 1/2 := (div_le_iff₀ hd).2 (by nlinarith)
  have hyy : 0 ≤ t^(k+L+1)/(1-t) := div_nonneg hy hd.le
  nlinarith

end A32.StructuralHook
