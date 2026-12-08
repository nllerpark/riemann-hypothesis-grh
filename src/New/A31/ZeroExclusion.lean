-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import New.A31.ZeroMixture

/-! Zero exclusion from finite positive twist portfolios on a cofinal
family of moduli. The default classical supplier below is kept identifiable
as a separate dependency. -/
noncomputable section
namespace TrackA31
open New Complex Filter Finset Nat Topology DirichletCharacter
open scoped Classical

/-- A zero contributes at least one unit to the aggregate analytic order. -/
theorem baseOrders_one_le_of_zero {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : s ≠ 1) (hz : LFunction χ s = 0) : 1 ≤ baseOrders q s := by
  have he : entireL χ s = 0 := by
    rw [entireL]
    split_ifs with h
    · subst h
      simp [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hs, hz]
    · exact hz
  have hn : analyticOrderNatAt (entireL χ) s ≠ 0 := fun h ↦
    (analyticOrderNatAt_entireL_eq_zero_iff χ s).1 h he
  have hpos : 1 ≤ analyticOrderNatAt (entireL χ) s := Nat.one_le_iff_ne_zero.2 hn
  exact (show (1:ℝ) ≤ analyticOrderNatAt (entireL χ) s by exact_mod_cast hpos).trans
    (single_le_sum (f:=fun ξ : DirichletCharacter ℂ q ↦ (analyticOrderNatAt (entireL ξ) s:ℝ))
        (fun _ _ ↦ by positivity) (mem_univ χ))

def HasSeparatingPortfolio (q : ℕ) [NeZero q] (β : ℝ) (ρ : ℂ) : Prop :=
  ∃ (I : Finset Nat.Primes) (w : Nat.Primes → ℝ),
  (∀ d ∈ I, d.val ≡ q/2-1 [MOD q]) ∧
  (∀ d ∈ I, d.val % 8 = 7 ∧ q.Coprime d.val) ∧
  (∀ d ∈ I, 0 ≤ w d) ∧ (∑ d ∈ I, w d = 1) ∧
  (∀ x : ℝ, β < x → x < 1 → ∑ d ∈ I, w d * twistedOrders q d x ≤ baseOrders q x) ∧
  ∑ d ∈ I, w d * twistedOrders q d ρ < 1

lemma nonvanishing_of_raw_separatingPortfolio (raw : RawFive) {q : ℕ} [NeZero q] (hq : 18480 ∣ q) {β : ℝ}
    (hβ : 1/2 < β) {ρ : ℂ} (hρ : β < ρ.re) (h1 : ρ ≠ 1)
    (h : HasSeparatingPortfolio q β ρ) (χ : DirichletCharacter ℂ q) : LFunction χ ρ ≠ 0 := by
  obtain ⟨I,w,hc,hm,hw,hone,hreal,ht⟩ := h
  have heq := primePortfolio_order_rigidity_of_raw raw hq I w hc hm hw hone hβ hreal hρ
  rw [heq] at ht
  exact fun hz ↦ (not_le_of_gt ht) (baseOrders_one_le_of_zero χ h1 hz)


/-- The least admissible multiple of the requested modulus suffices for
the one-sided arithmetic estimate and Euler-factor transfer. -/
theorem grh_of_raw_separatingPortfolios (raw : RawFive)
    (supply : ∀ (q : ℕ) [NeZero q], 18480 ∣ q → ∀ {β : ℝ} {ρ : ℂ},
        1/2 < β → β < ρ.re → ρ ≠ 1 → HasSeparatingPortfolio q β ρ) :
    DirichletLNonvanishingRightOfHalf := by
  intro n _ χ ρ hρ hp
  by_cases h1 : ρ = 1
  · subst ρ
    exact LFunction_ne_zero_of_one_le_re χ hp le_rfl
  obtain ⟨β,hβ,hβρ⟩ := exists_between hρ
  let q := Nat.lcm 18480 n
  have hn : n ∣ q := Nat.dvd_lcm_right _ _
  have hq : 18480 ∣ q := Nat.dvd_lcm_left _ _
  letI : NeZero q := ⟨Nat.lcm_ne_zero (by decide) (NeZero.ne n)⟩
  have h := nonvanishing_of_raw_separatingPortfolio raw hq hβ hβρ h1 (supply q hq hβ hβρ h1)
       (χ.changeLevel hn)
  rw [LFunction_changeLevel hn χ hp] at h
  exact left_ne_zero_of_mul h


/-- A separately identifiable classical fallback: a prime without twisted zeros
throughout the compact box gives a singleton portfolio. -/
theorem portfolios_of_box_selection (q : ℕ) [NeZero q] (hq : 18480 ∣ q) {β : ℝ} {ρ : ℂ}
    (hβ : 1/2 < β) (hρ : β ≤ ρ.re) : HasSeparatingPortfolio q β ρ := by
  let a := q/2-1
  have hq0 := NeZero.pos q
  obtain ⟨k,hk⟩ := hq
  have hapos : a+1 = 9240*k := by dsimp [a]; omega
  have hcop : a.Coprime q := by
    have ht : a.Coprime 2 := (Nat.odd_iff.2 (by omega)).coprime_two_right
    have hh : q = 2*(a+1) := by omega
    rw [hh]; exact ht.mul_right (by simp)
  have hclass (d : ℕ) (_ : d.Prime) (h : (d : ZMod q) = a) : d % 8 = 7 ∧ q.Coprime d := by
    have hda := (ZMod.natCast_eq_natCast_iff d a q).1 h
    have h8 : 8 ∣ q := by omega
    have heq : d % 8 = a % 8 := hda.of_dvd h8
    exact ⟨heq.trans (by omega), Coprime.symm (hda.gcd_eq.trans hcop)⟩
  obtain ⟨d,hd,ht⟩ := exists_entireL_quadTwist_ne_zero |ρ.im| hβ
    ((ZMod.isUnit_iff_coprime a q).2 hcop) (fun d hd ↦ hclass d d.property hd)
  have htw {z : ℂ} (hz : β ≤ z.re) (him : |z.im| ≤ |ρ.im|) : twistedOrders q d z = 0 := by
    apply sum_eq_zero; intro χ _
    simp [(analyticOrderNatAt_entireL_eq_zero_iff _ z).2 (ht χ z hz him)]
  refine ⟨{d},fun _ ↦ 1,?_,?_,by simp,by simp,?_,?_⟩
  · simpa using (ZMod.natCast_eq_natCast_iff d a q).1 hd
  · simpa using hclass d d.property hd
  · intro x hx _
    simp [htw hx.le (by simp : |(x:ℂ).im| ≤ |ρ.im|)]
    unfold baseOrders
    positivity
  · simp [htw hρ le_rfl]

/-- Closed specialization using A30 arithmetic and the archived finite-box selection
as local classical input. The finite-portfolio consumers do not use that selection. -/
theorem grh_of_raw_box_portfolio (raw : RawFive) : DirichletLNonvanishingRightOfHalf :=
  grh_of_raw_separatingPortfolios raw fun q _ hq _ _ hb hρ _ ↦ portfolios_of_box_selection q hq hb hρ.le


end TrackA31
