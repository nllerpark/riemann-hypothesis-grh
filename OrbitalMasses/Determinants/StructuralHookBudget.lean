-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import Mathlib

/-! Scalar q-Pochhammer identities used in the finite hook central estimate.
These do not assert a representation-theoretic or p-adic supplier. -/
namespace A32.StructuralHook
open scoped BigOperators

noncomputable def pochhammer (t : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => pochhammer t n * (1 - t ^ (n + 1))

theorem pochhammer_pos {t : ℝ} (ht : 0 ≤ t) (ht1 : t < 1) (n : ℕ) :
    0 < pochhammer t n := by
  induction n with
  | zero => simp [pochhammer]
  | succ n ih =>
    exact mul_pos ih (sub_pos.mpr (pow_lt_one₀ ht ht1 (Nat.succ_ne_zero n)))

theorem product_one_sub_lower {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ 1) :
    1 - ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 - f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha0 := (hf a (Finset.mem_insert_self a s)).1
    have ha1 := (hf a (Finset.mem_insert_self a s)).2
    have hs : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ 1 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hsum : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg fun i hi => (hs i hi).1
    have hm := mul_le_mul_of_nonneg_left (ih hs) (sub_nonneg.mpr ha1)
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    nlinarith

end A32.StructuralHook
