-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.Arithmetic.Twist
import OrbitalMasses.Determinants.Final
import Mathlib.NumberTheory.LSeries.PrimesInAP

noncomputable section
namespace TrackA34
open New TrackA31 Complex Filter Finset LSeries ArithmeticFunction ArithmeticFunction.vonMangoldt
open scoped Classical Asymptotics

/-- Count only the first zero incidence of each admissible prime, including its
boundary. The published multiplicity estimate majorizes this integer. -/
def discarded (q : ℕ) [NeZero q] (a : ZMod q) (σ H : ℝ) (n : ℕ) : ℕ :=
  if hp : n.Prime then
    if (n : ZMod q) = a then min 1 (rectangleIncidences q σ H ⟨n,hp⟩) else 0
  else 0

/-- Dirichlet's divergent prime subseries supplies the prime without a
quantitative progression theorem or a numerical threshold on the conductor. -/
theorem exists_clean_prime {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a)
    (σ H θ : ℝ) (hθ₀ : 0 ≤ θ) (hθ : θ < 1)
    (hcount : (fun X : ℕ ↦ ((∑ n ∈ Icc 1 X, discarded q a σ H n : ℕ) : ℝ))
      =O[atTop] fun X ↦ (X : ℝ)^θ) :
    ∃ d : Nat.Primes, (d.val : ZMod q) = a ∧ rectangleIncidences q σ H d = 0 := by
  classical
  by_contra! hall
  let f (n : ℕ) : ℂ := if n.Prime ∧ (n : ZMod q) = a then 1 else 0
  have heq (n : ℕ) : ‖f n‖ = (discarded q a σ H n : ℝ) := by
    by_cases hp : n.Prime
    · by_cases hc : (n : ZMod q) = a
      · have hpos : 1 ≤ rectangleIncidences q σ H ⟨n,hp⟩ :=
          Nat.one_le_iff_ne_zero.mpr (hall ⟨n,hp⟩ hc)
        simp [f, discarded, hp, hc, min_eq_left hpos]
      · simp [f, discarded, hp, hc]
    · simp [f, discarded, hp]
  have hsum : (fun X : ℕ ↦ ∑ n ∈ Icc 1 X, ‖f n‖) =O[atTop] fun X ↦ (X : ℝ)^θ := by
    simpa only [heq,Nat.cast_sum] using hcount
  let t : ℝ := (θ+1)/2
  have hθt : θ < t := by dsimp [t]; linarith
  have ht : t < 1 := by dsimp [t]; linarith
  have hconv : LSeriesSummable f (t : ℂ) := LSeriesSummable_of_sum_norm_bigO hsum hθ₀ hθt
  have hlog : LSeriesSummable (logMul f) 1 := LSeriesSummable_logMul_of_lt_re
    (hconv.abscissaOfAbsConv_le.trans_lt (by exact_mod_cast ht))
  refine not_summable_residueClass_prime_div ha (hlog.norm.of_norm_bounded fun n ↦ ?_)
  show ‖(if n.Prime then residueClass a n else 0) / n‖ ≤ ‖term (logMul f) 1 n‖
  simp +contextual [f, Set.indicator, term, apply_ite, ite_and, ← natCast_log,
    vonMangoldt_apply_prime]

theorem portfolio_of_sublinear_discard {q : ℕ} [NeZero q] (hq : 18480 ∣ q)
    {β σ H θ : ℝ} {ρ : ℂ} (hσ : σ ≤ β) (hρ : β < ρ.re) (hH : |ρ.im| ≤ H)
    (hθ₀ : 0 ≤ θ) (hθ : θ < 1)
    (hcount : (fun X : ℕ ↦ ((∑ n ∈ Icc 1 X, discarded q (q/2-1 : ℕ) σ H n : ℕ) : ℝ))
      =O[atTop] fun X ↦ (X : ℝ)^θ) : HasSeparatingPortfolio q β ρ := by
  classical
  let a := q/2-1
  have hqpos := NeZero.pos q
  obtain ⟨k,hk⟩ := hq
  have hapos : a+1=9240*k := by dsimp [a]; omega
  have hcop : a.Coprime q := by
    have ht : a.Coprime 2 := (Nat.odd_iff.2 (by omega)).coprime_two_right
    have hh : q = 2*(a+1) := by omega
    rw [hh]; exact ht.mul_right (by simp)
  obtain ⟨d,hd,hz⟩ := exists_clean_prime ((ZMod.isUnit_iff_coprime a q).2 hcop) σ H θ hθ₀ hθ hcount
  have hda := (ZMod.natCast_eq_natCast_iff d.val a q).1 hd
  have h8 : 8 ∣ q := by omega
  have heq : d.val % 8 = a % 8 := hda.of_dvd h8
  have hmod : d.val % 8 = 7 ∧ q.Coprime d.val :=
    ⟨heq.trans (by omega), Nat.Coprime.symm (hda.gcd_eq.trans hcop)⟩
  apply TrackA32.portfolio_of_zero_counts q β ρ {d} (rectangleIncidences q σ H)
  · simpa using hda
  · simpa using hmod
  · intro p _ x hx _
    exact twisted_order_le_incidences q p (hσ.trans hx.le) (by simpa using (abs_nonneg ρ.im).trans hH)
  · intro p _
    exact twisted_order_le_incidences q p (hσ.trans hρ.le) hH
  · simp [hz]


/-- Fixed-portfolio input supplied by the mixed zero detector in writing. -/
def FixedDensity : Prop :=
  ∀ (q : ℕ) [NeZero q], 18480 ∣ q → ∀ σ H : ℝ, 1/2 < σ → σ < 1 → 0 ≤ H →
    ∃ θ : ℝ, 0 ≤ θ ∧ θ < 1 ∧
      (fun X : ℕ ↦ ((∑ n ∈ Icc 1 X, discarded q (q/2-1 : ℕ) σ H n : ℕ) : ℝ))
        =O[atTop] fun X ↦ (X : ℝ)^θ

end TrackA34
