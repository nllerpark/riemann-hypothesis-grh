-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import New.Spanning.Unfolding.Setup
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

noncomputable section
namespace TrackA34.FiniteFixer
open Finset
open scoped Classical

variable {P V W Y : Type*} [Fintype P] [Fintype V] [Fintype W] [Fintype Y]

/-- Collision mass after transporting each nonnegative slice along its own map. -/
def push (f : P → V → W) (a : P → V → ℝ) (w : W) : ℝ :=
  ∑ p, ∑ v ∈ univ.filter (fun v ↦ f p v = w), a p v

/-- All slice maps have fibers of size at most L. The loss is one factor
of the number of slices, including when different slices coincide. -/
theorem sliced_collision (f : P → V → W) (a : P → V → ℝ)
    (ha : ∀ p v, 0 ≤ a p v) {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ p w, ((univ.filter (fun v ↦ f p v = w)).card : ℝ) ≤ L) :
    ∑ w, push f a w ^ 2 ≤ (Fintype.card P * L) * ∑ v, (∑ p, a p v)^2 := by
  classical
  have fiber (p : P) (w : W) :
      (∑ v ∈ univ.filter (fun v ↦ f p v = w), a p v)^2 ≤
      L * ∑ v ∈ univ.filter (fun v ↦ f p v = w), (a p v)^2 :=
    sq_sum_le_card_mul_sum_sq.trans (mul_le_mul_of_nonneg_right (hf p w) (by positivity))
  have row (w : W) : push f a w ^ 2 ≤
      (Fintype.card P * L) * ∑ p, ∑ v ∈ univ.filter (fun v ↦ f p v = w), (a p v)^2 := by
    unfold push
    calc _ ≤ (univ : Finset P).card * ∑ p,
            (∑ v ∈ univ.filter (fun v ↦ f p v = w), a p v)^2 := sq_sum_le_card_mul_sum_sq
         _ ≤ (Fintype.card P : ℝ) * ∑ p,
            L * ∑ v ∈ univ.filter (fun v ↦ f p v = w), (a p v)^2 := by
              rw [card_univ]
              gcongr with p
              exact fiber p w
         _ = _ := by rw [← mul_sum, mul_assoc]
  have collapse (p : P) :
      (∑ w, ∑ v ∈ univ.filter (fun v ↦ f p v = w), (a p v)^2) = ∑ v, (a p v)^2 :=
    sum_fiberwise_of_maps_to (fun _ _ ↦ mem_univ _) _
  calc _ ≤ _ := sum_le_sum (fun w _ ↦ row w)
       _ = (Fintype.card P * L) * ∑ v, ∑ p, (a p v)^2 := by
         rw [← mul_sum, sum_comm (s := univ) (t := univ) (f := fun w p ↦
           ∑ v ∈ univ.filter (fun v ↦ f p v = w), (a p v)^2)]
         simp_rw [collapse]
         rw [sum_comm]
       _ ≤ _ := by
         gcongr with v
         exact sum_sq_le_sq_sum_of_nonneg (fun p _ ↦ ha p v)

/-- Total pushed mass is independent of how the slices are transported. -/
theorem push_total (f : P → V → W) (a : P → V → ℝ) :
    (∑ w, push f a w) = ∑ v, ∑ p, a p v := by
  classical
  unfold push
  rw [sum_comm]
  have collapse (p : P) :
      (∑ w, ∑ v ∈ univ.filter (fun v ↦ f p v = w), a p v) = ∑ v, a p v :=
    sum_fiberwise_of_maps_to (fun _ _ ↦ mem_univ _) _
  simp_rw [collapse]
  rw [sum_comm]

/-- For bad matrices only their probability and the total centered variance
are charged. The counting measure on matrices here is unnormalized. -/
theorem sliced_exceptional_transfer
    (f : Y → P → V → W) (a : Y → P → V → ℝ) (ha : ∀ y p v, 0 ≤ a y p v)
    (bad : Finset Y) {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ y ∉ bad, ∀ p w, ((univ.filter (fun v ↦ f y p v = w)).card : ℝ) ≤ L) :
    (∑ y, ∑ w, push (f y) (a y) w ^ 2) ≤
      (Fintype.card P * L) * (∑ y, ∑ v, (∑ p, a y p v)^2) +
      2 * bad.card + 2 * ∑ y, ((∑ v, ∑ p, a y p v) - 1)^2 := by
  classical
  let cost (y : Y) := (Fintype.card P * L) * ∑ v, (∑ p, a y p v)^2
  let mass (y : Y) := ∑ v, ∑ p, a y p v
  have row (y : Y) : (∑ w, push (f y) (a y) w ^ 2) ≤
      cost y + (if y ∈ bad then 2 else 0) + 2 * (mass y - 1)^2 := by
    by_cases hy : y ∈ bad
    · have h0 : 0 ≤ cost y := by dsimp [cost]; positivity
      have hs : ∀ w, 0 ≤ push (f y) (a y) w := fun w ↦
        sum_nonneg (fun p _ ↦ sum_nonneg (fun v _ ↦ ha y p v))
      have h := sum_sq_le_sq_sum_of_nonneg (fun w (_ : w ∈ univ) ↦ hs w)
      rw [push_total] at h
      change _ ≤ (mass y)^2 at h
      rw [ite_eq_left hy]
      nlinarith [sq_nonneg (mass y - 2)]
    · have h := sliced_collision (f y) (a y) (ha y) hL (hf y hy)
      change _ ≤ cost y at h
      rw [ite_eq_right hy]
      linarith [sq_nonneg (mass y - 1)]
  have h := sum_le_sum (fun y (_ : y ∈ univ) ↦ row y)
  simpa [cost, mass, sum_add_distrib, ← mul_sum, ← sum_mul, mul_comm (2 : ℝ)] using h

end TrackA34.FiniteFixer

namespace New.Filling


end New.Filling
