-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic

/-! An independent finite prime reciprocal-square bound. The odd-prime tail
is bounded by the telescoping majorant 1/(4m(m+1)); the prime2 costs1/4. -/
namespace A32.PrimeReciprocal
open Finset

theorem telescoping_range (N : ℕ) :
    (∑m∈range N,(1:ℝ)/(4*(m+1)*(m+2)))=(1-1/(N+1))/4 := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [sum_range_succ,ih]
    push_cast
    field_simp
    ring

theorem odd_prime_sum_le_quarter (S : Finset ℕ)
    (hS : ∀p∈S,Nat.Prime p ∧ p≠2) :
    (∑p∈S,((p:ℝ)^2)⁻¹)≤1/4 := by
  let f (p : ℕ) := p/2-1
  have hp (p : ℕ) (h : p∈S) : p=2*(f p+1)+1 := by
    have hprime := (hS p h).1
    have hodd := hprime.eq_two_or_odd.resolve_left (hS p h).2
    have hmin := hprime.two_le
    have hd := Nat.mod_add_div p 2
    dsimp [f]
    omega
  have hinj : Set.InjOn f S := by
    intro p hpS q hqS he
    rw [hp p hpS,hp q hqS,he]
  let N := S.sup f+1
  have himage : S.image f⊆range N := by
    intro m hm
    obtain ⟨p,hpS,rfl⟩ := mem_image.mp hm
    exact mem_range.mpr (Nat.lt_succ_of_le (le_sup hpS))
  calc
    _ ≤ ∑p∈S,(1:ℝ)/(4*(f p+1)*(f p+2)) := by
      apply sum_le_sum
      intro p hpS
      conv_lhs => rw [hp p hpS]
      push_cast
      rw [← one_div]
      apply one_div_le_one_div_of_le
      · positivity
      · nlinarith
    _ = ∑m∈S.image f,(1:ℝ)/(4*(m+1)*(m+2)) := (sum_image (f:=fun m : ℕ=>(1:ℝ)/(4*(m+1)*(m+2))) hinj).symm
    _ ≤ ∑m∈range N,(1:ℝ)/(4*(m+1)*(m+2)) :=
      sum_le_sum_of_subset_of_nonneg himage (by intros;positivity)
    _ = (1-1/(N+1))/4 := telescoping_range N
    _ ≤ 1/4 := by
      have : 0≤1/((N:ℝ)+1) := by positivity
      linarith

theorem prime_sum_le_half (S : Finset ℕ) (hS : ∀p∈S,Nat.Prime p) :
    (∑p∈S,((p:ℝ)^2)⁻¹)≤1/2 := by
  by_cases h2 : 2∈S
  · have h := odd_prime_sum_le_quarter (S.erase 2) (by
      intro p hp
      exact ⟨hS p (mem_of_mem_erase hp),(mem_erase.mp hp).1⟩)
    rw [← sum_erase_add _ _ h2]
    norm_num
    linarith
  · have h := odd_prime_sum_le_quarter S (by
      intro p hp
      exact ⟨hS p hp,fun he=>h2 (he ▸ hp)⟩)
    linarith

end A32.PrimeReciprocal
