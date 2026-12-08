-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic

/-! Elementary diagonal and power budget in the functional-equation version
of the finite quadratic-twist detector. -/
noncomputable section
namespace TrackA31
open Finset

/-- Positive pairs with square product inject into divisors of the squares
`r²` up to the dyad's upper endpoint. Thus the classical elementary divisor
bound suffices for the diagonal in the quadratic-character second moment. -/
theorem squarePair_count_le_divisor_sum (U : ℕ) :
    (((Icc 1 U) ×ˢ (Icc 1 U)).filter (fun p : ℕ × ℕ ↦ IsSquare (p.1*p.2))).card ≤
      ∑ r ∈ Icc 1 U, (r*r).divisors.card := by
  classical
  let S := ((Icc 1 U) ×ˢ (Icc 1 U)).filter (fun p : ℕ × ℕ ↦ IsSquare (p.1*p.2))
  let f (p : ℕ × ℕ) : (i : ℕ) × ℕ := ⟨(p.1*p.2).sqrt,p.1⟩
  have haux {p : ℕ × ℕ} (hp : p ∈ S) :
      (p.1*p.2).sqrt * (p.1*p.2).sqrt = p.1*p.2 ∧ 0 < p.1 ∧ 0 < p.2 ∧ p.1 ≤ U ∧ p.2 ≤ U := by
    obtain ⟨hh,hs⟩ := mem_filter.mp hp
    obtain ⟨hx,hy⟩ := mem_product.mp hh
    obtain ⟨r,hr⟩ := hs
    exact ⟨by rw [hr,Nat.sqrt_eq],(mem_Icc.mp hx).1,(mem_Icc.mp hy).1,(mem_Icc.mp hx).2,(mem_Icc.mp hy).2⟩
  rw [← card_sigma]
  refine card_le_card_of_injOn f ?_ ?_
  · intro p hp
    change p ∈ S at hp
    obtain ⟨hr,hx,hy,hxU,hyU⟩ := haux hp
    have hs : 0 < p.1*p.2 := Nat.mul_pos hx hy
    have hU := Nat.sqrt_le_sqrt (Nat.mul_le_mul hxU hyU)
    rw [Nat.sqrt_eq] at hU
    exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨Nat.sqrt_pos.mpr hs,hU⟩,
      Nat.mem_divisors.mpr ⟨hr ▸ dvd_mul_right p.1 p.2,hr ▸ hs.ne'⟩⟩
  · intro p hp q hq heq
    change p ∈ S at hp
    change q ∈ S at hq
    obtain ⟨hr,hx,-,-,-⟩ := haux hp
    obtain ⟨hr',-,-,-,-⟩ := haux hq
    have h1 : (p.1*p.2).sqrt = (q.1*q.2).sqrt := congrArg Sigma.fst heq
    have h2 : p.1=q.1 := congrArg (fun x : (i : ℕ) × ℕ ↦ x.2) heq
    have hm : p.1*p.2=p.1*q.2 := by rw [← hr,h1,hr',h2]
    exact Prod.ext h2 (Nat.mul_left_cancel hx hm)


end TrackA31
