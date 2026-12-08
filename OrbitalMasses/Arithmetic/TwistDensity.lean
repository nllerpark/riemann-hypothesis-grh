-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import New.A31.ZeroExclusion

noncomputable section
namespace TrackA32
open Finset Complex New TrackA31
open scoped Classical
attribute [local instance low] Fintype.ofFinite


/-- Counting all primitive zero incidences in a rectangle lets one choose a single
admissible prime for the real interval and the target simultaneously. -/
theorem portfolio_of_zero_counts (q : ℕ) [NeZero q] (β : ℝ) (ρ : ℂ)
    (I : Finset Nat.Primes) (Z : Nat.Primes → ℕ)
    (hc : ∀ d ∈ I, d.val ≡ q/2-1 [MOD q])
    (hm : ∀ d ∈ I, d.val % 8 = 7 ∧ q.Coprime d.val)
    (hreal : ∀ d ∈ I, ∀ x : ℝ, β < x → x < 1 → twistedOrders q d x ≤ Z d)
    (htarget : ∀ d ∈ I, twistedOrders q d ρ ≤ Z d)
    (hsmall : ∑ d ∈ I, Z d < I.card) : HasSeparatingPortfolio q β ρ := by
  classical
  obtain ⟨d, hd, hz⟩ : ∃ d ∈ I, Z d = 0 := by
    by_contra! hall
    have hge := sum_le_sum (s:=I) (f:=fun _ ↦ (1:ℕ))
      (fun d hd ↦ Nat.one_le_iff_ne_zero.mpr (hall d hd))
    simpa using (not_le_of_gt hsmall) (by simpa using hge)
  refine ⟨{d}, fun _ ↦ 1, by simpa using hc d hd, by simpa using hm d hd,
    by simp, by simp, ?_, ?_⟩
  · intro x hx hx'
    have h := hreal d hd x hx hx'
    simp only [hz,Nat.cast_zero] at h
    have h0 : 0 ≤ baseOrders q x := by unfold baseOrders; positivity
    simpa using h.trans h0
  · have h := htarget d hd
    simp only [hz,Nat.cast_zero] at h
    simpa using lt_of_le_of_lt h zero_lt_one

end TrackA32
