/-
Copyright (c) 2026 Park Junhu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Park Junhu
-/
import New.Congruences.FontaineLaffaille.LubinTate
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.MvPowerSeries.Substitution
import Mathlib.RingTheory.FormalGroup.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.WittVector.DiscreteValuationRing

/-!
# Lubin–Tate Formal Group Law and Endomorphisms

Constructs the Lubin–Tate formal group law and its ring of endomorphisms over an abstract
Lubin–Tate base ring `LubinTateBase R π q`, following Lubin–Tate (1965), Lemma 1:

1. `LubinTateBase R π q`: axiomatizes a commutative ring `R` with regular element `π`,
   integer `q ≥ 2`, units `1 - π^k` (`k ≥ 1`), Frobenius congruence `π ∣ a^q - a`, and
   binomial divisibility `π ∣ q.choose k` (`0 < k < q`).
   Concrete instances are provided for `ℤ_[p]` (`π = p, q = p`) and `WittVector p k`
   for any finite field `k` of characteristic `p` (`π = p, q = Fintype.card k`).
2. Multivariate Lubin–Tate Fundamental Lemma (`ltMvSeries_unique`, `ltMvSeries_exists`):
   for any finite index type `σ` and linear form `L : σ → R`, there is a unique
   `F ∈ MvPowerSeries σ R` with `F(0) = 0`, linear part `∑ i, L i • X_i`, and
   `f(F(X)) = F(f(X))` where `f(X) = π X + X^q`.
3. 1-variable Lubin–Tate endomorphisms `ltEndo a : PowerSeries R` (`σ = Unit`), with
   `ltEndo_zero`, `ltEndo_one`, `ltEndo_pi`, `ltEndo_mul`, `ltEndo_add`.
4. Lubin–Tate formal group law `ltFGL : MvPowerSeries (Fin 2) R` (`σ = Fin 2`) and
   bundled `FormalGroup R` instance `ltFormalGroup` with `FormalGroup.IsComm`,
   associativity, commutativity, identity `0`, and `ltEndo (a + b) = ltFGL(ltEndo a, ltEndo b)`.
-/

noncomputable section

namespace New.Congruences.FontaineLaffaille

open MvPowerSeries PowerSeries Finsupp

/-! ### Abstract Lubin–Tate base ring and concrete instances -/

/-- A commutative ring `R` equipped with a regular element `π` and integer `q ≥ 2`
satisfying the hypotheses of Lubin–Tate (1965), Lemma 1:
- `π` is a non-zero-divisor (`IsSMulRegular R π`),
- `1 - π^k` is a unit for every `k ≥ 1`,
- `π ∣ a^q - a` for all `a : R`,
- `π ∣ q.choose k` for all `0 < k < q`. -/
class LubinTateBase (R : Type*) [CommRing R] (π : R) (q : ℕ) : Prop where
  reg_pi : IsSMulRegular R π
  two_le_q : 2 ≤ q
  isUnit_one_sub_pow : ∀ k : ℕ, 1 ≤ k → IsUnit (1 - π ^ k)
  dvd_pow_sub : ∀ a : R, π ∣ a ^ q - a
  dvd_choose : ∀ k : ℕ, 0 < k → k < q → π ∣ (Nat.choose q k : R)

section Instances

/-- `ℤ_[p]` is a Lubin–Tate base with `π = p` and `q = p`. -/
instance lubinTateBase_padicInt (p : ℕ) [hp : Fact p.Prime] :
    LubinTateBase ℤ_[p] (p : ℤ_[p]) p where
  reg_pi := by
    intro a b h
    have hp0 : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
    exact mul_left_cancel₀ hp0 h
  two_le_q := hp.out.two_le
  isUnit_one_sub_pow k hk := by
    rw [PadicInt.isUnit_iff]
    have hp_lt : ‖(p : ℤ_[p])‖ < 1 := by
      rw [PadicInt.norm_p]
      exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
    have hlt : ‖(p : ℤ_[p]) ^ k‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) hp_lt (by omega)
    have hne : ‖(1 : ℤ_[p])‖ ≠ ‖-(p : ℤ_[p]) ^ k‖ := by
      rw [norm_one, norm_neg]
      exact hlt.ne'
    have hultra := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne
    rw [sub_eq_add_neg, hultra, norm_one, norm_neg, max_eq_left hlt.le]
  dvd_pow_sub a := by
    rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod]
    simp only [RingHom.mem_ker, map_sub, map_pow]
    exact sub_eq_zero.mpr (ZMod.pow_card (PadicInt.toZMod a))
  dvd_choose k hk1 hk2 :=
    Nat.cast_dvd_cast (hp.out.dvd_choose_self hk1.ne' hk2)

/-- Helper: in characteristic `p`, `p ∣ Nat.choose (p ^ f) k` for `0 < k < p ^ f`. -/
private lemma prime_dvd_choose_prime_pow {p : ℕ} [hp : Fact p.Prime] {f k : ℕ}
    (hk1 : 0 < k) (hk2 : k < p ^ f) : p ∣ Nat.choose (p ^ f) k := by
  rw [← ZMod.natCast_eq_zero_iff]
  have hpoly : ((Polynomial.X + 1 : Polynomial (ZMod p)) ^ (p ^ f)) =
      Polynomial.X ^ (p ^ f) + 1 := by
    rw [add_pow_char_pow, one_pow]
  have hcoeff := congrArg (Polynomial.coeff · k) hpoly
  rw [add_pow, Polynomial.finsetSum_coeff] at hcoeff
  have hL : (∑ m ∈ Finset.range (p ^ f + 1),
      (Polynomial.X ^ m * 1 ^ (p ^ f - m) *
        ((Nat.choose (p ^ f) m : ℕ) : Polynomial (ZMod p))).coeff k) =
      ((Nat.choose (p ^ f) k : ℕ) : ZMod p) := by
    rw [Finset.sum_eq_single k]
    · simp [Polynomial.coeff_X_pow]
    · intro m _ hmk
      simp [Polynomial.coeff_X_pow, Ne.symm hmk]
    · intro hkmem
      exact absurd (Finset.mem_range.mpr (by omega)) hkmem
  have hR : (Polynomial.X ^ (p ^ f) + 1 : Polynomial (ZMod p)).coeff k = 0 := by
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_one]
    simp [hk1.ne', hk2.ne]
  rw [hL, hR] at hcoeff
  exact hcoeff

/-- `WittVector p k` for a finite field `k` of characteristic `p` is a Lubin–Tate base
with `π = p` and `q = Fintype.card k`. -/
instance lubinTateBase_wittVector (p : ℕ) [hp : Fact p.Prime]
    (k : Type*) [Field k] [Fintype k] [CharP k p] :
    LubinTateBase (WittVector p k) (p : WittVector p k) (Fintype.card k) where
  reg_pi := by
    intro a b h
    change (p : WittVector p k) * a = (p : WittVector p k) * b at h
    ext n
    have hcoeff := congrArg (fun w : WittVector p k => w.coeff (n + 1)) h
    rw [mul_comm (p : WittVector p k) a, mul_comm (p : WittVector p k) b,
      WittVector.mul_charP_coeff_succ, WittVector.mul_charP_coeff_succ] at hcoeff
    exact frobenius_inj k p hcoeff
  two_le_q := Fintype.one_lt_card
  isUnit_one_sub_pow m hm := by
    have : New.ThePrime p := ⟨⟩
    rw [New.Period.Ainf.isUnit_iff_isUnit_constantCoeff]
    rw [map_sub, map_one, map_pow, map_natCast, CharP.cast_eq_zero, zero_pow (by omega), sub_zero]
    exact isUnit_one
  dvd_pow_sub a := by
    have : New.ThePrime p := ⟨⟩
    rw [New.Period.Witt.p_dvd_iff, map_sub, map_pow]
    exact sub_eq_zero.mpr (FiniteField.pow_card (WittVector.constantCoeff a))
  dvd_choose m hm1 hm2 := by
    obtain ⟨f, _, hcard⟩ := FiniteField.card k p
    rw [hcard] at hm2 ⊢
    exact Nat.cast_dvd_cast (prime_dvd_choose_prime_pow (p := p) hm1 hm2)

end Instances

/-! ### Lubin–Tate power series and polynomial-level congruence mod `π` -/

section FundamentalLemma

variable {R : Type*} [CommRing R] {π : R} {q : ℕ}

private lemma degree_eq_zero_iff {σ : Type*} {d : σ →₀ ℕ} : d.degree = 0 ↔ d = 0 := by
  constructor
  · intro hd
    ext i
    rw [Finsupp.coe_zero, Pi.zero_apply]
    by_contra hi
    have hmem : i ∈ d.support := Finsupp.mem_support_iff.mpr hi
    have hle : d i ≤ ∑ j ∈ d.support, d j :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
    have hdeg : d.degree = ∑ j ∈ d.support, d j := rfl
    omega
  · intro h; subst h; simp

/-- The Lubin–Tate power series `f(X) = π X + X^q ∈ R⟦X⟧`. -/
def ltSeries (R : Type*) [CommRing R] (π : R) (q : ℕ) : PowerSeries R :=
  PowerSeries.C π * PowerSeries.X + PowerSeries.X ^ q

lemma ltSeries_eq_ltPoly :
    ltSeries R π q = (ltPoly R π q : PowerSeries R) := by
  simp [ltSeries, ltPoly]

lemma ltSeries_constantCoeff (hq : 1 ≤ q) :
    (ltSeries R π q).constantCoeff = 0 := by
  simp [ltSeries, zero_pow (by omega : q ≠ 0)]

lemma ltSeries_hasSubst (hq : 1 ≤ q) :
    PowerSeries.HasSubst (ltSeries R π q) :=
  PowerSeries.HasSubst.of_constantCoeff_zero' (ltSeries_constantCoeff hq)

/-- For any `F : MvPowerSeries σ R` with `F.constantCoeff = 0`,
substituting `F` into `ltSeries R π q` gives `π • F + F ^ q`. -/
lemma ltSeries_subst {σ : Type*} {F : MvPowerSeries σ R} (hF : PowerSeries.HasSubst F) :
    (ltSeries R π q).subst F = π • F + F ^ q := by
  rw [ltSeries, PowerSeries.subst_add hF, PowerSeries.subst_mul hF, PowerSeries.subst_C,
    PowerSeries.subst_X hF, PowerSeries.subst_pow hF, PowerSeries.subst_X hF,
    ← MvPowerSeries.smul_eq_C_mul]

/-- The vector `i ↦ π X_i + X_i^q` in `MvPowerSeries σ R`. -/
def ltSeriesVec (σ : Type*) (R : Type*) [CommRing R] (π : R) (q : ℕ) :
    σ → MvPowerSeries σ R :=
  fun i => MvPowerSeries.C π * MvPowerSeries.X i + MvPowerSeries.X i ^ q

lemma ltSeriesVec_eq_subst {σ : Type*} (i : σ) :
    ltSeriesVec σ R π q i = (ltSeries R π q).subst (MvPowerSeries.X i) := by
  rw [ltSeriesVec, ltSeries_subst (PowerSeries.HasSubst.X i), MvPowerSeries.smul_eq_C_mul]

lemma ltSeriesVec_constantCoeff {σ : Type*} (hq : 1 ≤ q) (i : σ) :
    (ltSeriesVec σ R π q i).constantCoeff = 0 := by
  simp [ltSeriesVec, zero_pow (by omega : q ≠ 0)]

lemma ltSeriesVec_hasSubst {σ : Type*} [Finite σ] (hq : 1 ≤ q) :
    MvPowerSeries.HasSubst (ltSeriesVec σ R π q) :=
  MvPowerSeries.hasSubst_of_constantCoeff_zero (ltSeriesVec_constantCoeff hq)

/-- The polynomial vector `i ↦ π X_i + X_i^q` in `MvPolynomial σ R`. -/
def ltPolyVec (σ : Type*) (R : Type*) [CommRing R] (π : R) (q : ℕ) :
    σ → MvPolynomial σ R :=
  fun i => MvPolynomial.C π * MvPolynomial.X i + MvPolynomial.X i ^ q

lemma ltPolyVec_toMvPowerSeries {σ : Type*} (i : σ) :
    ((ltPolyVec σ R π q i : MvPolynomial σ R) : MvPowerSeries σ R) = ltSeriesVec σ R π q i := by
  simp [ltPolyVec, ltSeriesVec]

/-- Key congruence mod `π`: for any polynomial `P ∈ MvPolynomial σ R`,
every coefficient of `aeval (ltPolyVec σ R π q) P - (C π * P + P ^ q)` is divisible by `π`. -/
lemma pi_dvd_coeff_aeval_ltPolyVec_sub [LubinTateBase R π q] {σ : Type*}
    (P : MvPolynomial σ R) (d : σ →₀ ℕ) :
    π ∣ (MvPolynomial.aeval (ltPolyVec σ R π q) P - (MvPolynomial.C π * P + P ^ q)).coeff d := by
  let I : Ideal R := Ideal.span {π}
  let mk : R →+* R ⧸ I := Ideal.Quotient.mk I
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
  have hmap_coeff : mk ((MvPolynomial.aeval (ltPolyVec σ R π q) P -
      (MvPolynomial.C π * P + P ^ q)).coeff d) =
      (MvPolynomial.map mk (MvPolynomial.aeval (ltPolyVec σ R π q) P -
        (MvPolynomial.C π * P + P ^ q))).coeff d :=
    (MvPolynomial.coeff_map mk _ d).symm
  rw [hmap_coeff]
  suffices hzero : MvPolynomial.map mk
      (MvPolynomial.aeval (ltPolyVec σ R π q) P - (MvPolynomial.C π * P + P ^ q)) = 0 by
    rw [hzero]
    rfl
  have hpi_zero : mk π = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  have hq : 2 ≤ q := LubinTateBase.two_le_q (R := R) (π := π)
  have hadd_pow : ∀ x y : MvPolynomial σ (R ⧸ I), (x + y) ^ q = x ^ q + y ^ q := by
    intro x y
    rw [add_pow, Finset.sum_range_succ, ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (by omega : 0 < q))]
    have hmid : (∑ k ∈ (Finset.range q).erase 0,
        x ^ k * y ^ (q - k) * ↑(q.choose k)) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      rw [Finset.mem_erase, Finset.mem_range] at hk
      have hchoose : ((q.choose k : ℕ) : R ⧸ I) = 0 := by
        have hdvd := LubinTateBase.dvd_choose (R := R) (π := π) (q := q) k
          (Nat.pos_of_ne_zero hk.1) hk.2
        have : mk (q.choose k : R) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hdvd)
        simpa [map_natCast] using this
      have hcast : ((q.choose k : ℕ) : MvPolynomial σ (R ⧸ I)) = 0 := by
        rw [← MvPolynomial.C_eq_coe_nat, hchoose, map_zero]
      rw [hcast, mul_zero]
    rw [hmid, add_zero]
    simp only [Nat.choose_zero_right, Nat.cast_one, mul_one, pow_zero, one_mul, Nat.sub_zero,
      Nat.choose_self, Nat.sub_self, add_comm]
  have hpow_hom : ∀ Q : MvPolynomial σ (R ⧸ I),
      Q ^ q = MvPolynomial.eval₂ MvPolynomial.C (fun i => MvPolynomial.X i ^ q) Q := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C a =>
      simp only [MvPolynomial.eval₂_C, ← map_pow]
      congr 1
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
      rw [← map_pow, ← sub_eq_zero, ← map_sub]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.mem_span_singleton.mpr (LubinTateBase.dvd_pow_sub (π := π) (q := q) r))
    | add p₁ p₂ hp₁ hp₂ =>
      rw [hadd_pow, hp₁, hp₂, MvPolynomial.eval₂_add]
    | mul_X p₁ i hp₁ =>
      rw [mul_pow, hp₁, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
  rw [map_sub, map_add, map_mul, map_pow, MvPolynomial.map_C, hpi_zero, map_zero, zero_mul,
    zero_add, sub_eq_zero]
  rw [MvPolynomial.aeval_def, MvPolynomial.hom_eval₂]
  have hvec : (fun i => MvPolynomial.map mk (ltPolyVec σ R π q i)) =
      (fun i => MvPolynomial.X i ^ q) := by
    funext i
    simp [ltPolyVec, hpi_zero]
  have hC : (MvPolynomial.map mk).comp (algebraMap R (MvPolynomial σ R)) =
      MvPolynomial.C.comp mk := by
    ext r
    simp [MvPolynomial.algebraMap_eq]
  rw [hvec, hC, ← MvPolynomial.eval₂_map]
  exact (hpow_hom (MvPolynomial.map mk P)).symm

/-! ### Degree-by-degree coefficient lemmas for `F^q` and `F.subst ltSeriesVec` -/

/-- If `F` and `G` have constant coefficient `0` and agree on all multi-indices of degree `< m`,
then `F ^ q` and `G ^ q` agree on all multi-indices of degree `≤ m` (for `q ≥ 2`). -/
private lemma coeff_pow_eq_of_coeff_eq_lt {σ : Type*} {F G : MvPowerSeries σ R}
    (hF0 : F.constantCoeff = 0) (hG0 : G.constantCoeff = 0)
    (hq : 2 ≤ q) {m : ℕ} (hagree : ∀ e : σ →₀ ℕ, e.degree < m → F.coeff e = G.coeff e)
    {d : σ →₀ ℕ} (hd : d.degree ≤ m) :
    (F ^ q).coeff d = (G ^ q).coeff d := by
  classical
  suffices hgen : ∀ k : ℕ, 1 ≤ k → ∀ e : σ →₀ ℕ, e.degree < m + (k - 1) →
      (F ^ k).coeff e = (G ^ k).coeff e by
    exact hgen q (by omega) d (by omega)
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    intro e he
    cases k with
    | zero =>
      rw [pow_one, pow_one]
      exact hagree e (by simpa using he)
    | succ k' =>
      rw [pow_succ F (k' + 1), pow_succ G (k' + 1), MvPowerSeries.coeff_mul,
        MvPowerSeries.coeff_mul]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hp_add : p.1 + p.2 = e := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      have hp_deg : p.1.degree + p.2.degree = e.degree := by
        rw [← map_add, hp_add]
      by_cases hp2 : p.2 = 0
      · rw [hp2, MvPowerSeries.coeff_zero_eq_constantCoeff, hF0, hG0, mul_zero, mul_zero]
      · have hp2_pos : 1 ≤ p.2.degree := by
          by_contra h
          have : p.2.degree = 0 := by omega
          exact hp2 (degree_eq_zero_iff.mp this)
        have h1 : (F ^ (k' + 1)).coeff p.1 = (G ^ (k' + 1)).coeff p.1 :=
          ih (by omega) p.1 (by omega)
        by_cases hF1_zero : (F ^ (k' + 1)).coeff p.1 = 0
        · rw [hF1_zero, ← h1, hF1_zero, zero_mul, zero_mul]
        · have hord : ((k' + 1 : ℕ) : ENat) ≤ (F ^ (k' + 1)).order :=
            MvPowerSeries.le_order_pow_of_constantCoeff_eq_zero (k' + 1) hF0
          have hp1_ge : k' + 1 ≤ p.1.degree := by
            have hle := hord.trans (MvPowerSeries.order_le hF1_zero)
            exact_mod_cast hle
          have h2 : F.coeff p.2 = G.coeff p.2 := hagree p.2 (by omega)
          rw [h1, h2]

/-- For `n : σ →₀ ℕ`, the lowest-degree term of `∏ i, (ltSeriesVec i)^(n i)` is
`π^(n.degree) • monomial n 1`, and all other terms have degree `> n.degree`. -/
private lemma coeff_prod_ltSeriesVec_of_le {σ : Type*} [DecidableEq σ] (hq : 2 ≤ q)
    (n d : σ →₀ ℕ) (hd : d.degree ≤ n.degree) :
    (n.prod fun i e => (ltSeriesVec σ R π q i) ^ e).coeff d =
      if d = n then π ^ n.degree else 0 := by
  induction n using Finsupp.induction generalizing d with
  | zero =>
    simp only [Finsupp.prod_zero_index, map_zero, Nat.le_zero, degree_eq_zero_iff] at hd ⊢
    subst hd
    simp
  | single_add i a n hi ha ih =>
    have hdeg_add : (Finsupp.single i a + n).degree = a + n.degree := by
      simp [map_add, Finsupp.degree_single]
    rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_single_index (h := fun x e => (ltSeriesVec σ R π q x) ^ e) (pow_zero _),
      MvPowerSeries.coeff_mul]
    have hpow_coeff : ∀ e : σ →₀ ℕ, e.degree ≤ a →
        ((ltSeriesVec σ R π q i) ^ a).coeff e =
          if e = Finsupp.single i a then π ^ a else 0 := by
      intro e he
      rw [ltSeriesVec, add_pow, map_sum]
      rw [Finset.sum_eq_single a]
      · have hterm : (MvPowerSeries.C π * MvPowerSeries.X i) ^ a *
            (MvPowerSeries.X i ^ q) ^ (a - a) * ((a.choose a : ℕ) : MvPowerSeries σ R) =
            (π ^ a) • (MvPowerSeries.X i ^ a) := by
          rw [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one, mul_one,
            mul_pow, ← map_pow, ← MvPowerSeries.smul_eq_C_mul]
        rw [hterm, MvPowerSeries.coeff_smul, MvPowerSeries.coeff_X_pow]
        by_cases h : e = Finsupp.single i a
        · simp [h]
        · simp [h]
      · intro m hm hma
        rw [Finset.mem_range] at hm
        have hm_lt : m < a := by omega
        have hterm : (MvPowerSeries.C π * MvPowerSeries.X i) ^ m *
            (MvPowerSeries.X i ^ q) ^ (a - m) * ((a.choose m : ℕ) : MvPowerSeries σ R) =
            (π ^ m * (a.choose m : R)) • (MvPowerSeries.X i ^ (m + q * (a - m))) := by
          rw [MvPowerSeries.smul_eq_C_mul, map_mul, map_pow, map_natCast,
            mul_pow, ← pow_mul, pow_add]
          ring
        rw [hterm, MvPowerSeries.coeff_smul, MvPowerSeries.coeff_X_pow]
        have hne : e ≠ Finsupp.single i (m + q * (a - m)) := by
          intro heq
          have hdeg_eq := congrArg Finsupp.degree heq
          rw [Finsupp.degree_single] at hdeg_eq
          have : 2 * (a - m) ≤ q * (a - m) := Nat.mul_le_mul_right (a - m) hq
          omega
        rw [ite_eq_right hne, mul_zero]
      · intro ha_mem
        exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self a)) ha_mem
    have hord1 : (a : ENat) ≤ ((ltSeriesVec σ R π q i) ^ a).order :=
      MvPowerSeries.le_order_pow_of_constantCoeff_eq_zero a
        (ltSeriesVec_constantCoeff (by omega) i)
    have hord2 : (n.degree : ENat) ≤ (n.prod fun j e => (ltSeriesVec σ R π q j) ^ e).order := by
      rw [Finsupp.prod]
      have hdeg_sum : (n.degree : ENat) = ∑ j ∈ n.support, (n j : ENat) := by
        change ((∑ j ∈ n.support, n j : ℕ) : ENat) = _
        rw [Nat.cast_sum]
      calc (n.degree : ENat)
          = ∑ j ∈ n.support, (n j : ENat) := hdeg_sum
        _ ≤ ∑ j ∈ n.support, ((ltSeriesVec σ R π q j) ^ (n j)).order :=
              Finset.sum_le_sum fun j _ =>
                MvPowerSeries.le_order_pow_of_constantCoeff_eq_zero _
                  (ltSeriesVec_constantCoeff (by omega) j)
        _ ≤ (∏ j ∈ n.support, (ltSeriesVec σ R π q j) ^ (n j)).order :=
              MvPowerSeries.le_order_prod _ _
    have hsum : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal d,
        ((ltSeriesVec σ R π q i) ^ a).coeff p.1 *
          (n.prod fun j e => (ltSeriesVec σ R π q j) ^ e).coeff p.2 =
        if d = Finsupp.single i a + n then π ^ (a + n.degree) else 0 := by
      by_cases hd_eq : d = Finsupp.single i a + n
      · subst hd_eq
        rw [ite_eq_left rfl, Finset.sum_eq_single (Finsupp.single i a, n)]
        · rw [hpow_coeff _ (by simp [Finsupp.degree_single]), ite_eq_left rfl,
            ih n le_rfl, ite_eq_left rfl, pow_add]
        · intro p hp hne
          have hp_add : p.1 + p.2 = Finsupp.single i a + n :=
            Finset.HasAntidiagonal.mem_antidiagonal.mp hp
          have hp_deg : p.1.degree + p.2.degree = a + n.degree := by
            rw [← map_add, hp_add, hdeg_add]
          by_cases hc1 : ((ltSeriesVec σ R π q i) ^ a).coeff p.1 = 0
          · simp [hc1]
          · by_cases hc2 : (n.prod fun j e => (ltSeriesVec σ R π q j) ^ e).coeff p.2 = 0
            · simp [hc2]
            · have h1 : a ≤ p.1.degree := Nat.cast_le.mp (hord1.trans (MvPowerSeries.order_le hc1))
              have h2 : n.degree ≤ p.2.degree :=
                Nat.cast_le.mp (hord2.trans (MvPowerSeries.order_le hc2))
              have hp1_eq : p.1.degree = a := by omega
              have hp2_eq : p.2.degree = n.degree := by omega
              rw [hpow_coeff p.1 hp1_eq.le, ih p.2 hp2_eq.le]
              by_cases h1' : p.1 = Finsupp.single i a
              · by_cases h2' : p.2 = n
                · exact absurd (Prod.ext h1' h2') hne
                · rw [ite_eq_right h2', mul_zero]
              · rw [ite_eq_right h1', zero_mul]
        · intro hmem
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at hmem
          exact absurd rfl hmem
      · rw [ite_eq_right hd_eq]
        apply Finset.sum_eq_zero
        intro p hp
        have hp_add : p.1 + p.2 = d := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
        have hp_deg : p.1.degree + p.2.degree = d.degree := by rw [← map_add, hp_add]
        by_cases hc1 : ((ltSeriesVec σ R π q i) ^ a).coeff p.1 = 0
        · rw [hc1, zero_mul]
        · by_cases hc2 : (n.prod fun j e => (ltSeriesVec σ R π q j) ^ e).coeff p.2 = 0
          · rw [hc2, mul_zero]
          · have h1 : a ≤ p.1.degree := Nat.cast_le.mp (hord1.trans (MvPowerSeries.order_le hc1))
            have h2 : n.degree ≤ p.2.degree :=
              Nat.cast_le.mp (hord2.trans (MvPowerSeries.order_le hc2))
            rw [hdeg_add] at hd
            have hp1_eq : p.1.degree = a := by omega
            have hp2_eq : p.2.degree = n.degree := by omega
            rw [hpow_coeff p.1 hp1_eq.le, ih p.2 hp2_eq.le]
            by_cases h1' : p.1 = Finsupp.single i a
            · by_cases h2' : p.2 = n
              · exact absurd (by rw [← hp_add, h1', h2']) hd_eq
              · rw [ite_eq_right h2', mul_zero]
            · rw [ite_eq_right h1', zero_mul]
    rw [hsum, hdeg_add]

/-- If `F` and `G` agree on all multi-indices of degree `< m` (with `m = d.degree`), then
`coeff d (F.subst ltSeriesVec) - coeff d (G.subst ltSeriesVec) = π ^ m * (F.coeff d - G.coeff d)`. -/
private lemma coeff_subst_ltSeriesVec_sub {σ : Type*} [Finite σ] (hq : 2 ≤ q)
    {F G : MvPowerSeries σ R} {d : σ →₀ ℕ}
    (hagree : ∀ e : σ →₀ ℕ, e.degree < d.degree → F.coeff e = G.coeff e) :
    (F.subst (ltSeriesVec σ R π q)).coeff d - (G.subst (ltSeriesVec σ R π q)).coeff d =
      π ^ d.degree * (F.coeff d - G.coeff d) := by
  classical
  have hsub := ltSeriesVec_hasSubst (σ := σ) (R := R) (π := π) (by omega : 1 ≤ q)
  rw [← map_sub, ← MvPowerSeries.subst_sub hsub, MvPowerSeries.coeff_subst hsub]
  rw [finsum_eq_single _ d]
  · rw [coeff_prod_ltSeriesVec_of_le hq d d le_rfl, ite_eq_left rfl, map_sub, smul_eq_mul, mul_comm]
  · intro n hnd
    by_cases hlt : n.degree < d.degree
    · rw [map_sub, hagree n hlt, sub_self, zero_smul]
    · have hle : d.degree ≤ n.degree := by omega
      rw [coeff_prod_ltSeriesVec_of_le hq n d hle, ite_eq_right (Ne.symm hnd), smul_zero]

/-! ### Uniqueness in the Lubin–Tate Fundamental Lemma -/

/-- **Lubin–Tate Fundamental Lemma (Uniqueness)**:
If `F, G ∈ MvPowerSeries σ R` both have zero constant term, the same linear coefficients,
and commute with `f(X) = π X + X^q`, then `F = G`. -/
theorem ltMvSeries_unique [LubinTateBase R π q] {σ : Type*} [Finite σ]
    {L : σ → R} {F G : MvPowerSeries σ R}
    (hF0 : F.constantCoeff = 0) (hG0 : G.constantCoeff = 0)
    (hF1 : ∀ i : σ, F.coeff (Finsupp.single i 1) = L i)
    (hG1 : ∀ i : σ, G.coeff (Finsupp.single i 1) = L i)
    (hFcomm : (ltSeries R π q).subst F = F.subst (ltSeriesVec σ R π q))
    (hGcomm : (ltSeries R π q).subst G = G.subst (ltSeriesVec σ R π q)) :
    F = G := by
  classical
  have hq : 2 ≤ q := LubinTateBase.two_le_q (R := R) (π := π)
  have hdeg : ∀ m : ℕ, ∀ d : σ →₀ ℕ, d.degree = m → F.coeff d = G.coeff d := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro d hd
      cases m with
      | zero =>
        have hd0 : d = 0 := degree_eq_zero_iff.mp hd
        rw [hd0, MvPowerSeries.coeff_zero_eq_constantCoeff, hF0, hG0]
      | succ m' =>
        cases m' with
        | zero =>
          have hsupp : d.support.Nonempty := Finsupp.support_nonempty_iff.mpr (by
            intro h0; rw [h0, map_zero] at hd; exact Nat.zero_ne_one hd)
          obtain ⟨i, hi⟩ := hsupp
          have hdi : 1 ≤ d i := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
          have hdeg_def : d.degree = ∑ x ∈ d.support, d x := rfl
          have hle : d i ≤ d.degree := by
            rw [hdeg_def]
            exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
          have hdi_eq : d i = 1 := by omega
          have hd_eq : d = Finsupp.single i 1 := by
            ext j
            by_cases hji : j = i
            · subst hji; simp [hdi_eq]
            · rw [Finsupp.single_eq_of_ne hji]
              by_contra hdj
              have hdj_pos : 1 ≤ d j := Nat.one_le_iff_ne_zero.mpr hdj
              have hsum_ge : d i + d j ≤ d.degree := by
                rw [hdeg_def]
                have hsub : ({i, j} : Finset σ) ⊆ d.support := by
                  intro x hx
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                  rcases hx with rfl | rfl
                  · exact hi
                  · exact Finsupp.mem_support_iff.mpr hdj
                calc d i + d j = ∑ x ∈ ({i, j} : Finset σ), d x := by
                      rw [Finset.sum_pair (Ne.symm hji)]
                  _ ≤ ∑ x ∈ d.support, d x := Finset.sum_le_sum_of_subset hsub
              omega
          rw [hd_eq, hF1 i, hG1 i]
        | succ m'' =>
          have hagree : ∀ e : σ →₀ ℕ, e.degree < d.degree → F.coeff e = G.coeff e :=
            fun e he => ih e.degree (hd ▸ he) e rfl
          have hLHS : ((ltSeries R π q).subst F).coeff d - ((ltSeries R π q).subst G).coeff d =
              π * (F.coeff d - G.coeff d) := by
            rw [ltSeries_subst (PowerSeries.HasSubst.of_constantCoeff_zero hF0),
              ltSeries_subst (PowerSeries.HasSubst.of_constantCoeff_zero hG0),
              map_add, map_add, MvPowerSeries.coeff_smul, MvPowerSeries.coeff_smul,
              coeff_pow_eq_of_coeff_eq_lt hF0 hG0 hq hagree le_rfl]
            ring
          have hRHS : (F.subst (ltSeriesVec σ R π q)).coeff d -
              (G.subst (ltSeriesVec σ R π q)).coeff d =
              π ^ d.degree * (F.coeff d - G.coeff d) :=
            coeff_subst_ltSeriesVec_sub hq hagree
          have heq : π * (F.coeff d - G.coeff d) = π ^ d.degree * (F.coeff d - G.coeff d) := by
            rw [← hLHS, ← hRHS, hFcomm, hGcomm]
          have hpow : π ^ d.degree = π * π ^ (m'' + 1) := by
            rw [hd, pow_succ']
          have hfac : π * ((1 - π ^ (m'' + 1)) * (F.coeff d - G.coeff d)) = 0 := by
            linear_combination heq + hpow * (F.coeff d - G.coeff d)
          have h1 : (1 - π ^ (m'' + 1)) * (F.coeff d - G.coeff d) = 0 := by
            have hreg := LubinTateBase.reg_pi (R := R) (π := π) (q := q)
            exact hreg (by simpa [smul_eq_mul, mul_zero] using hfac)
          have hu : IsUnit (1 - π ^ (m'' + 1)) :=
            LubinTateBase.isUnit_one_sub_pow (R := R) (π := π) (q := q) (m'' + 1) (by omega)
          exact sub_eq_zero.mp (hu.mul_right_eq_zero.mp h1)
  ext d
  exact hdeg d.degree d rfl

/-! ### Existence in the Lubin–Tate Fundamental Lemma -/

section Existence

variable [LubinTateBase R π q] {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- The unique quotient `x` with `π * x = a` given `π ∣ a`. -/
private def divPi (a : R) (h : π ∣ a) : R := Classical.choose h

private lemma mul_divPi (a : R) (h : π ∣ a) : π * divPi a h = a :=
  (Classical.choose_spec h).symm

/-- For a polynomial `P`, the error `aeval (ltPolyVec) P - (C π * P + P ^ q)`. -/
private def ltPolyErr (π : R) (q : ℕ) (P : MvPolynomial σ R) : MvPolynomial σ R :=
  MvPolynomial.aeval (ltPolyVec σ R π q) P - (MvPolynomial.C π * P + P ^ q)

/-- The homogeneous correction polynomial of degree `m + 1` (for `m ≥ 1`)
that cancels the degree `m + 1` error of `P`. -/
private def ltStepPoly (π : R) (q : ℕ) [LubinTateBase R π q] (m : ℕ) (hm : 1 ≤ m)
    (P : MvPolynomial σ R) : MvPolynomial σ R :=
  let u : Rˣ := (LubinTateBase.isUnit_one_sub_pow (R := R) (π := π) (q := q) m hm).unit
  let E : MvPolynomial σ R := ltPolyErr π q P
  ∑ d ∈ E.support with d.degree = m + 1,
    MvPolynomial.monomial d ((u⁻¹ : Rˣ) * divPi (E.coeff d) (pi_dvd_coeff_aeval_ltPolyVec_sub P d))

omit [Fintype σ] in
private lemma coeff_ltStepPoly (m : ℕ) (hm : 1 ≤ m) (P : MvPolynomial σ R) (d : σ →₀ ℕ) :
    (ltStepPoly π q m hm P).coeff d =
      if d.degree = m + 1 then
        (((LubinTateBase.isUnit_one_sub_pow (R := R) (π := π) (q := q) m hm).unit⁻¹ : Rˣ) : R) *
          divPi ((ltPolyErr π q P).coeff d)
            (pi_dvd_coeff_aeval_ltPolyVec_sub P d)
      else 0 := by
  simp only [ltStepPoly, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  by_cases hd : d.degree = m + 1
  · rw [ite_eq_left hd]
    by_cases hmem : d ∈ (ltPolyErr π q P).support
    · rw [Finset.sum_eq_single d]
      · simp
      · intro e _ hed; simp [hed]
      · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨hmem, hd⟩) hnot
    · have hzero : (ltPolyErr π q P).coeff d = 0 :=
        MvPolynomial.notMem_support_iff.mp hmem
      have hdiv0 : divPi ((ltPolyErr π q P).coeff d)
          (pi_dvd_coeff_aeval_ltPolyVec_sub P d) = 0 := by
        have hm0 : π * divPi ((ltPolyErr π q P).coeff d)
            (pi_dvd_coeff_aeval_ltPolyVec_sub P d) = 0 :=
          (mul_divPi _ _).trans hzero
        exact LubinTateBase.reg_pi (R := R) (π := π) (q := q) (by simpa [smul_eq_mul] using hm0)
      rw [hdiv0, mul_zero]
      apply Finset.sum_eq_zero
      intro e he
      have hne : e ≠ d := fun h => hmem (h ▸ (Finset.mem_filter.mp he).1)
      simp [hne]
  · rw [ite_eq_right hd]
    apply Finset.sum_eq_zero
    intro e he
    have hne : e ≠ d := fun h => hd (h ▸ (Finset.mem_filter.mp he).2)
    simp [hne]

/-- Inductive polynomial approximations `F_m` (indexed by `m : ℕ`, with `F_0 = F_1 = ∑ L_i X_i`). -/
private def ltApprox (π : R) (q : ℕ) [LubinTateBase R π q] (L : σ → R) : ℕ → MvPolynomial σ R
  | 0 => ∑ i : σ, MvPolynomial.C (L i) * MvPolynomial.X i
  | 1 => ∑ i : σ, MvPolynomial.C (L i) * MvPolynomial.X i
  | m + 2 => ltApprox π q L (m + 1) + ltStepPoly π q (m + 1) (by omega) (ltApprox π q L (m + 1))

private lemma ltApprox_constantCoeff (L : σ → R) (m : ℕ) :
    (ltApprox π q L m).coeff 0 = 0 := by
  induction m with
  | zero =>
    simp [ltApprox, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
  | succ m ih =>
    cases m with
    | zero =>
      simp [ltApprox, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
    | succ m' =>
      rw [ltApprox, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih, coeff_ltStepPoly,
        ite_eq_right (by simp), add_zero]

private lemma ltApprox_coeff_single_one (L : σ → R) (m : ℕ) (i : σ) :
    (ltApprox π q L m).coeff (Finsupp.single i 1) = L i := by
  induction m with
  | zero =>
    simp [ltApprox, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
      Finsupp.single_left_inj (one_ne_zero : (1 : ℕ) ≠ 0)]
  | succ m ih =>
    cases m with
    | zero =>
      simp [ltApprox, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
        Finsupp.single_left_inj (one_ne_zero : (1 : ℕ) ≠ 0)]
    | succ m' =>
      rw [ltApprox, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih, coeff_ltStepPoly,
        ite_eq_right (by simp [Finsupp.degree_single]), add_zero]

private lemma ltApprox_coeff_eq_of_le (L : σ → R) {m k : ℕ} (hmk : m ≤ k) (hm : 1 ≤ m)
    {d : σ →₀ ℕ} (hd : d.degree ≤ m) :
    (ltApprox π q L k).coeff d = (ltApprox π q L m).coeff d := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : m = k + 1
    · subst h; rfl
    · have hle : m ≤ k := by omega
      cases k with
      | zero => omega
      | succ k' =>
        rw [ltApprox, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_ltStepPoly,
          ite_eq_right (by omega), add_zero]
        exact ih hle

private lemma ltApprox_coeff_eq_zero_of_gt (L : σ → R) (m : ℕ) (hm : 1 ≤ m)
    {d : σ →₀ ℕ} (hd : m < d.degree) :
    (ltApprox π q L m).coeff d = 0 := by
  induction m with
  | zero => omega
  | succ m' ih =>
    cases m' with
    | zero =>
      simp only [ltApprox, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
      apply Finset.sum_eq_zero
      intro i _
      have hne : Finsupp.single i 1 ≠ d := by
        intro h; rw [← h, Finsupp.degree_single] at hd; omega
      simp [hne]
    | succ m'' =>
      rw [ltApprox, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih (by omega) (by omega),
        coeff_ltStepPoly, ite_eq_right (by omega), add_zero]

/-- Key invariant: for every `m ≥ 1`, `ltPolyErr (ltApprox L m)` vanishes on all multi-indices
of degree `≤ m`. -/
private lemma ltApprox_err_eq_zero (L : σ → R) (m : ℕ) (hm : 1 ≤ m)
    {d : σ →₀ ℕ} (hd : d.degree ≤ m) :
    (ltPolyErr π q (ltApprox π q L m)).coeff d = 0 := by
  have hq : 2 ≤ q := LubinTateBase.two_le_q (R := R) (π := π)
  induction m generalizing d with
  | zero => omega
  | succ m' ih =>
    cases m' with
    | zero =>
      let F1 : MvPolynomial σ R := ∑ i : σ, MvPolynomial.C (L i) * MvPolynomial.X i
      change (MvPolynomial.aeval (ltPolyVec σ R π q) F1 - (MvPolynomial.C π * F1 + F1 ^ q)).coeff d = 0
      have hcoe : ∀ P : MvPolynomial σ R, P.coeff d = (P : MvPowerSeries σ R).coeff d :=
        fun P => (MvPolynomial.coeff_coe P d).symm
      rw [hcoe]
      have hF1_0 : (F1 : MvPowerSeries σ R).constantCoeff = 0 := by
        rw [← MvPowerSeries.coeff_zero_eq_constantCoeff, MvPolynomial.coeff_coe]
        exact ltApprox_constantCoeff (π := π) (q := q) L 1
      have hpow0 : ((F1 : MvPowerSeries σ R) ^ q).coeff d = 0 := by
        have hord : (q : ENat) ≤ ((F1 : MvPowerSeries σ R) ^ q).order :=
          MvPowerSeries.le_order_pow_of_constantCoeff_eq_zero _ hF1_0
        exact MvPowerSeries.coeff_of_lt_order (lt_of_lt_of_le (by exact_mod_cast (by omega : d.degree < q)) hord)
      have hcoe_sum : ∀ (s : Finset σ) (f : σ → MvPolynomial σ R),
          ((∑ i ∈ s, f i : MvPolynomial σ R) : MvPowerSeries σ R) =
            ∑ i ∈ s, (f i : MvPowerSeries σ R) :=
        fun s f => map_sum (MvPolynomial.coeToMvPowerSeries.ringHom (R := R) (σ := σ)) f s
      have haeval : ((MvPolynomial.aeval (ltPolyVec σ R π q) F1 : MvPolynomial σ R) : MvPowerSeries σ R) =
          ∑ i : σ, MvPowerSeries.C (L i) * ltSeriesVec σ R π q i := by
        simp only [F1, map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
          MvPolynomial.algebraMap_eq, hcoe_sum, MvPolynomial.coe_mul, MvPolynomial.coe_C,
          ltPolyVec_toMvPowerSeries]
      have hsub_coe : ∀ A B : MvPolynomial σ R,
          ((A - B : MvPolynomial σ R) : MvPowerSeries σ R) =
            (A : MvPowerSeries σ R) - (B : MvPowerSeries σ R) :=
        fun A B => map_sub (MvPolynomial.coeToMvPowerSeries.ringHom (R := R) (σ := σ)) A B
      rw [hsub_coe, MvPolynomial.coe_add, MvPolynomial.coe_mul, MvPolynomial.coe_pow,
        MvPolynomial.coe_C, haeval, map_sub, map_add, hpow0, add_zero, map_sum]
      have hsum_eq : (∑ i : σ, (MvPowerSeries.C (L i) * ltSeriesVec σ R π q i).coeff d) =
          (MvPowerSeries.C π * (F1 : MvPowerSeries σ R)).coeff d := by
        have hF1_eq : MvPowerSeries.C π * (F1 : MvPowerSeries σ R) =
            ∑ i : σ, MvPowerSeries.C (L i) * (MvPowerSeries.C π * MvPowerSeries.X i) := by
          simp only [F1, hcoe_sum, MvPolynomial.coe_mul, MvPolynomial.coe_C,
            MvPolynomial.coe_X, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [hF1_eq, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [ltSeriesVec, mul_add, map_add]
        suffices hxq : (MvPowerSeries.C (L i) * MvPowerSeries.X i ^ q).coeff d = 0 by
          rw [hxq, add_zero]
        rw [← MvPowerSeries.smul_eq_C_mul, MvPowerSeries.coeff_smul,
          MvPowerSeries.coeff_X_pow, ite_eq_right, mul_zero]
        intro h
        have := congrArg Finsupp.degree h
        rw [Finsupp.degree_single] at this
        omega
      rw [hsum_eq, sub_self]
    | succ m'' =>
      set P : MvPolynomial σ R := ltApprox π q L (m'' + 1)
      set H : MvPolynomial σ R := ltStepPoly π q (m'' + 1) (by omega) P
      change (ltPolyErr π q (P + H)).coeff d = 0
      have hP0 : (P : MvPowerSeries σ R).constantCoeff = 0 := by
        rw [← MvPowerSeries.coeff_zero_eq_constantCoeff, MvPolynomial.coeff_coe]
        exact ltApprox_constantCoeff (π := π) (q := q) L (m'' + 1)
      have hH0 : (H : MvPowerSeries σ R).constantCoeff = 0 := by
        rw [← MvPowerSeries.coeff_zero_eq_constantCoeff, MvPolynomial.coeff_coe,
          coeff_ltStepPoly, ite_eq_right (by simp)]
      have hPH0 : ((P + H : MvPolynomial σ R) : MvPowerSeries σ R).constantCoeff = 0 := by
        rw [MvPolynomial.coe_add, map_add, hP0, hH0, add_zero]
      have hagree : ∀ e : σ →₀ ℕ, e.degree < m'' + 2 →
          ((P + H : MvPolynomial σ R) : MvPowerSeries σ R).coeff e =
            (P : MvPowerSeries σ R).coeff e := by
        intro e he
        rw [MvPolynomial.coe_add, map_add, MvPolynomial.coeff_coe, MvPolynomial.coeff_coe,
          coeff_ltStepPoly, ite_eq_right (by omega), add_zero]
      have hpow : (((P + H : MvPolynomial σ R) : MvPowerSeries σ R) ^ q).coeff d =
          ((P : MvPowerSeries σ R) ^ q).coeff d :=
        coeff_pow_eq_of_coeff_eq_lt hPH0 hP0 hq hagree hd
      have haeval_eq : ∀ Q : MvPolynomial σ R,
          ((MvPolynomial.aeval (ltPolyVec σ R π q) Q : MvPolynomial σ R) : MvPowerSeries σ R) =
            (Q : MvPowerSeries σ R).subst (ltSeriesVec σ R π q) := by
        intro Q
        rw [MvPowerSeries.subst_coe]
        have hcomp : (MvPolynomial.coeToMvPowerSeries.algHom (R := R) (σ := σ) R).comp
            (MvPolynomial.aeval (ltPolyVec σ R π q)) =
            MvPolynomial.aeval (ltSeriesVec σ R π q) := by
          apply MvPolynomial.algHom_ext
          intro i
          simp [ltPolyVec_toMvPowerSeries]
        exact AlgHom.congr_fun hcomp Q
      have hsub_coe : ∀ A B : MvPolynomial σ R,
          ((A - B : MvPolynomial σ R) : MvPowerSeries σ R) =
            (A : MvPowerSeries σ R) - (B : MvPowerSeries σ R) :=
        fun A B => map_sub (MvPolynomial.coeToMvPowerSeries.ringHom (R := R) (σ := σ)) A B
      by_cases hlt : d.degree < m'' + 2
      · have hsub_aeval : (((P + H : MvPolynomial σ R) : MvPowerSeries σ R).subst
              (ltSeriesVec σ R π q)).coeff d =
            ((P : MvPowerSeries σ R).subst (ltSeriesVec σ R π q)).coeff d := by
          have hdiff := coeff_subst_ltSeriesVec_sub (π := π) (q := q) hq
            (F := ((P + H : MvPolynomial σ R) : MvPowerSeries σ R))
            (G := (P : MvPowerSeries σ R))
            (d := d) (fun e he => hagree e (by omega))
          rw [hagree d hlt, sub_self, mul_zero, sub_eq_zero] at hdiff
          exact hdiff
        rw [← MvPolynomial.coeff_coe]
        change ((((MvPolynomial.aeval (ltPolyVec σ R π q) (P + H) -
            (MvPolynomial.C π * (P + H) + (P + H) ^ q)) : MvPolynomial σ R) :
            MvPowerSeries σ R)).coeff d = 0
        rw [hsub_coe, MvPolynomial.coe_add, MvPolynomial.coe_mul, MvPolynomial.coe_pow,
          MvPolynomial.coe_C, haeval_eq, map_sub, map_add, hsub_aeval, hpow]
        have hlin : (MvPowerSeries.C π * ((P + H : MvPolynomial σ R) : MvPowerSeries σ R)).coeff d =
            (MvPowerSeries.C π * (P : MvPowerSeries σ R)).coeff d := by
          rw [← MvPowerSeries.smul_eq_C_mul, ← MvPowerSeries.smul_eq_C_mul,
            MvPowerSeries.coeff_smul, MvPowerSeries.coeff_smul, hagree d hlt]
        rw [hlin]
        have hPerr := ih (by omega) (d := d) (by omega)
        rw [← MvPolynomial.coeff_coe] at hPerr
        rw [ltPolyErr, hsub_coe, MvPolynomial.coe_add, MvPolynomial.coe_mul, MvPolynomial.coe_pow,
          MvPolynomial.coe_C, haeval_eq, map_sub, map_add] at hPerr
        exact hPerr
      · have hd_eq : d.degree = m'' + 2 := by omega
        have hsub_aeval := coeff_subst_ltSeriesVec_sub (π := π) (q := q) hq
          (F := ((P + H : MvPolynomial σ R) : MvPowerSeries σ R))
          (G := (P : MvPowerSeries σ R))
          (d := d) (fun e he => hagree e (hd_eq ▸ he))
        have hPH_sub_P : ((P + H : MvPolynomial σ R) : MvPowerSeries σ R).coeff d -
            (P : MvPowerSeries σ R).coeff d = H.coeff d := by
          rw [MvPolynomial.coe_add, map_add, add_sub_cancel_left, MvPolynomial.coeff_coe]
        rw [hPH_sub_P] at hsub_aeval
        rw [← MvPolynomial.coeff_coe]
        change ((((MvPolynomial.aeval (ltPolyVec σ R π q) (P + H) -
            (MvPolynomial.C π * (P + H) + (P + H) ^ q)) : MvPolynomial σ R) :
            MvPowerSeries σ R)).coeff d = 0
        rw [hsub_coe, MvPolynomial.coe_add, MvPolynomial.coe_mul, MvPolynomial.coe_pow,
          MvPolynomial.coe_C, haeval_eq, map_sub, map_add, hpow, ← MvPowerSeries.smul_eq_C_mul,
          MvPowerSeries.coeff_smul, MvPolynomial.coe_add, map_add, mul_add]
        have hErrP : (ltPolyErr π q P).coeff d =
            ((P : MvPowerSeries σ R).subst (ltSeriesVec σ R π q)).coeff d -
              (π * (P : MvPowerSeries σ R).coeff d + ((P : MvPowerSeries σ R) ^ q).coeff d) := by
          rw [← MvPolynomial.coeff_coe, ltPolyErr, hsub_coe, MvPolynomial.coe_add,
            MvPolynomial.coe_mul, MvPolynomial.coe_pow, MvPolynomial.coe_C, haeval_eq,
            map_sub, map_add, ← MvPowerSeries.smul_eq_C_mul, MvPowerSeries.coeff_smul]
        have hAevalPH : (((P + H : MvPolynomial σ R) : MvPowerSeries σ R).subst
              (ltSeriesVec σ R π q)).coeff d =
            ((P : MvPowerSeries σ R).subst (ltSeriesVec σ R π q)).coeff d +
              π ^ (m'' + 2) * H.coeff d := by
          rw [hd_eq] at hsub_aeval
          linear_combination hsub_aeval
        rw [← MvPolynomial.coe_add, hAevalPH, MvPolynomial.coeff_coe]
        have hcancel : (ltPolyErr π q P).coeff d =
            π * (1 - π ^ (m'' + 1)) * H.coeff d := by
          rw [show H.coeff d = (((LubinTateBase.isUnit_one_sub_pow (R := R) (π := π) (q := q)
              (m'' + 1) (by omega)).unit⁻¹ : Rˣ) : R) *
              divPi ((ltPolyErr π q P).coeff d)
                (pi_dvd_coeff_aeval_ltPolyVec_sub P d) by
            rw [coeff_ltStepPoly, ite_eq_left hd_eq]]
          set u := (LubinTateBase.isUnit_one_sub_pow (R := R) (π := π) (q := q)
            (m'' + 1) (by omega)).unit
          have hu_eq : (u : R) = 1 - π ^ (m'' + 1) := rfl
          rw [← hu_eq, mul_assoc, ← mul_assoc (u : R), Units.mul_inv, one_mul]
          exact (mul_divPi _ _).symm
        have hpow_split : π ^ (m'' + 2) = π * π ^ (m'' + 1) := by rw [pow_succ']
        rw [MvPolynomial.coeff_coe] at hErrP ⊢
        linear_combination -hErrP + hcancel + hpow_split * H.coeff d

/-- **Lubin–Tate Fundamental Lemma (Existence)**:
Given `L : σ → R`, there exists `F ∈ MvPowerSeries σ R` with `F(0) = 0`, linear coefficients `L`,
and `(ltSeries R π q).subst F = F.subst (ltSeriesVec σ R π q)`. -/
theorem ltMvSeries_exists (L : σ → R) :
    ∃ F : MvPowerSeries σ R,
      F.constantCoeff = 0 ∧
      (∀ i : σ, F.coeff (Finsupp.single i 1) = L i) ∧
      (ltSeries R π q).subst F = F.subst (ltSeriesVec σ R π q) := by
  have hq : 2 ≤ q := LubinTateBase.two_le_q (R := R) (π := π)
  let F : MvPowerSeries σ R := fun d =>
    (ltApprox π q L (max 1 d.degree)).coeff d
  have hF_coeff : ∀ d : σ →₀ ℕ, F.coeff d = (ltApprox π q L (max 1 d.degree)).coeff d :=
    fun _ => rfl
  have hF0 : F.constantCoeff = 0 := by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff, hF_coeff]
    simpa using ltApprox_constantCoeff (π := π) (q := q) L 1
  have hF1 : ∀ i : σ, F.coeff (Finsupp.single i 1) = L i := by
    intro i
    rw [hF_coeff]
    simpa [Finsupp.degree_single] using ltApprox_coeff_single_one (π := π) (q := q) L 1 i
  have htrunc : ∀ m : ℕ, 1 ≤ m → F.truncTotal (m + 1) = ltApprox π q L m := by
    intro m hm
    ext d
    by_cases hd : d.degree < m + 1
    · rw [MvPowerSeries.coeff_truncTotal _ hd, hF_coeff]
      exact (ltApprox_coeff_eq_of_le (π := π) (q := q) L (by omega) (by omega) (by omega)).symm
    · rw [MvPowerSeries.coeff_truncTotal_eq_zero _ (not_lt.mp hd)]
      exact (ltApprox_coeff_eq_zero_of_gt (π := π) (q := q) L m hm (by omega)).symm
  refine ⟨F, hF0, hF1, ?_⟩
  ext d
  let m := max 1 d.degree
  have hm : 1 ≤ m := le_max_left _ _
  have hdm : d.degree ≤ m := le_max_right _ _
  have hdm_lt : d.degree < m + 1 := Nat.lt_succ_of_le hdm
  set Pm : MvPolynomial σ R := ltApprox π q L m
  have hLHS : ((ltSeries R π q).subst F).coeff d = (MvPolynomial.C π * Pm + Pm ^ q).coeff d := by
    rw [ltSeries_subst (PowerSeries.HasSubst.of_constantCoeff_zero hF0), map_add,
      MvPowerSeries.coeff_smul]
    have hcoeff_F : F.coeff d = Pm.coeff d := rfl
    have hcoeff_pow : (F ^ q).coeff d = (Pm ^ q).coeff d := by
      have h1 := MvPowerSeries.coeff_truncTotal_pow (n := m + 1) (m := q) F hdm_lt
      rw [htrunc m hm] at h1
      exact h1.symm
    rw [hcoeff_F, hcoeff_pow, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_C_mul]
  have hRHS : (F.subst (ltSeriesVec σ R π q)).coeff d =
      (MvPolynomial.aeval (ltPolyVec σ R π q) Pm).coeff d := by
    have h1 := congrArg (fun P : MvPolynomial σ R => P.coeff d)
      (MvPowerSeries.truncTotal_subst_eq_truncTotal_truncTotal_subst (f := F) (k := m + 1)
        (a := ltSeriesVec σ R π q) (ltSeriesVec_constantCoeff (π := π) (q := q) (by omega)))
    rw [MvPowerSeries.coeff_truncTotal _ hdm_lt, MvPowerSeries.coeff_truncTotal _ hdm_lt,
      htrunc m hm] at h1
    rw [h1, MvPowerSeries.subst_coe]
    have hcomp : (MvPolynomial.coeToMvPowerSeries.algHom (R := R) (σ := σ) R).comp
        (MvPolynomial.aeval (ltPolyVec σ R π q)) =
        MvPolynomial.aeval (ltSeriesVec σ R π q) := by
      apply MvPolynomial.algHom_ext
      intro i
      simp [ltPolyVec_toMvPowerSeries]
    rw [← AlgHom.congr_fun hcomp Pm]
    exact MvPolynomial.coeff_coe _ d
  rw [hLHS, hRHS]
  have herr := ltApprox_err_eq_zero (π := π) (q := q) L m hm hdm
  rw [ltPolyErr, MvPolynomial.coeff_sub, sub_eq_zero] at herr
  exact herr.symm

/-- The canonical Lubin–Tate multivariate power series for a linear form `L : σ → R`. -/
def ltMvSeries (R : Type*) [CommRing R] (π : R) (q : ℕ) [LubinTateBase R π q]
    {σ : Type*} [Fintype σ] [DecidableEq σ] (L : σ → R) : MvPowerSeries σ R :=
  Classical.choose (ltMvSeries_exists (R := R) (π := π) (q := q) L)

lemma ltMvSeries_constantCoeff {σ : Type*} [Fintype σ] [DecidableEq σ] (L : σ → R) :
    (ltMvSeries R π q L).constantCoeff = 0 :=
  (Classical.choose_spec (ltMvSeries_exists (R := R) (π := π) (q := q) L)).1

lemma ltMvSeries_coeff_single_one {σ : Type*} [Fintype σ] [DecidableEq σ] (L : σ → R) (i : σ) :
    (ltMvSeries R π q L).coeff (Finsupp.single i 1) = L i :=
  (Classical.choose_spec (ltMvSeries_exists (R := R) (π := π) (q := q) L)).2.1 i

lemma ltMvSeries_commute {σ : Type*} [Fintype σ] [DecidableEq σ] (L : σ → R) :
    (ltSeries R π q).subst (ltMvSeries R π q L) =
      (ltMvSeries R π q L).subst (ltSeriesVec σ R π q) :=
  (Classical.choose_spec (ltMvSeries_exists (R := R) (π := π) (q := q) L)).2.2

lemma ltMvSeries_eq_of_commute {σ : Type*} [Fintype σ] [DecidableEq σ]
    {L : σ → R} {G : MvPowerSeries σ R}
    (hG0 : G.constantCoeff = 0)
    (hG1 : ∀ i : σ, G.coeff (Finsupp.single i 1) = L i)
    (hGcomm : (ltSeries R π q).subst G = G.subst (ltSeriesVec σ R π q)) :
    G = ltMvSeries R π q L :=
  ltMvSeries_unique hG0 (ltMvSeries_constantCoeff L) hG1 (ltMvSeries_coeff_single_one L)
    hGcomm (ltMvSeries_commute L)

end Existence

end FundamentalLemma

/-! ### 1-Variable Lubin–Tate Endomorphisms `[a]_f(X)` -/

section Endomorphisms

variable (R : Type*) [CommRing R] (π : R) (q : ℕ) [LubinTateBase R π q]

/-- The Lubin–Tate endomorphism `[a]_f(X) ∈ R⟦X⟧` with linear coefficient `a`,
commuting with `f(X) = π X + X^q`. -/
def ltEndo (a : R) : PowerSeries R :=
  ltMvSeries R π q (fun _ : Unit => a)

variable {R π q}

lemma ltEndo_constantCoeff (a : R) : (ltEndo R π q a).constantCoeff = 0 :=
  ltMvSeries_constantCoeff (R := R) (π := π) (q := q) (fun _ : Unit => a)

lemma ltEndo_hasSubst (a : R) : PowerSeries.HasSubst (ltEndo R π q a) :=
  PowerSeries.HasSubst.of_constantCoeff_zero' (ltEndo_constantCoeff a)

lemma ltEndo_coeff_one (a : R) : (ltEndo R π q a).coeff 1 = a :=
  ltMvSeries_coeff_single_one (R := R) (π := π) (q := q) (fun _ : Unit => a) ()

lemma ltEndo_commute (a : R) :
    (ltSeries R π q).subst (ltEndo R π q a) = (ltEndo R π q a).subst (ltSeries R π q) := by
  have h := ltMvSeries_commute (R := R) (π := π) (q := q) (fun _ : Unit => a)
  have hvec : ltSeriesVec Unit R π q = fun _ : Unit => ltSeries R π q := by
    funext ⟨⟩
    simp [ltSeriesVec, ltSeries, PowerSeries.X, PowerSeries.C]
  simpa [ltEndo, PowerSeries.subst_def, hvec] using h

/-- Uniqueness of 1-variable Lubin–Tate endomorphisms. -/
theorem ltEndo_unique {a : R} {g : PowerSeries R}
    (hg0 : g.constantCoeff = 0) (hg1 : g.coeff 1 = a)
    (hgcomm : (ltSeries R π q).subst g = g.subst (ltSeries R π q)) :
    g = ltEndo R π q a := by
  have hvec : ltSeriesVec Unit R π q = fun _ : Unit => ltSeries R π q := by
    funext ⟨⟩
    simp [ltSeriesVec, ltSeries, PowerSeries.X, PowerSeries.C]
  exact ltMvSeries_eq_of_commute (R := R) (π := π) (q := q) (L := fun _ : Unit => a)
    hg0 (fun ⟨⟩ => hg1) (by simpa [PowerSeries.subst_def, hvec] using hgcomm)

@[simp]
theorem ltEndo_zero : ltEndo R π q 0 = 0 := by
  have hq : 2 ≤ q := LubinTateBase.two_le_q (R := R) (π := π)
  symm
  refine ltEndo_unique (by simp) (by simp) ?_
  rw [PowerSeries.subst_zero_of_constantCoeff_zero (ltSeries_constantCoeff (by omega)),
    ← PowerSeries.coe_substAlgHom (ltSeries_hasSubst (by omega)), map_zero]

@[simp]
theorem ltEndo_one : ltEndo R π q 1 = PowerSeries.X := by
  have hq : 2 ≤ q := LubinTateBase.two_le_q (R := R) (π := π)
  symm
  exact ltEndo_unique (by simp) (by simp) (by
    rw [PowerSeries.X_subst, PowerSeries.subst_X (ltSeries_hasSubst (by omega))])

@[simp]
theorem ltEndo_pi : ltEndo R π q π = ltSeries R π q := by
  have hq : 2 ≤ q := LubinTateBase.two_le_q (R := R) (π := π)
  symm
  refine ltEndo_unique (ltSeries_constantCoeff (by omega)) ?_ rfl
  rw [ltSeries, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_one_X, mul_one,
    PowerSeries.coeff_X_pow, ite_eq_right (by omega : 1 ≠ q), add_zero]

theorem ltEndo_mul (a b : R) :
    ltEndo R π q (a * b) = (ltEndo R π q a).subst (ltEndo R π q b) := by
  have hq : 2 ≤ q := LubinTateBase.two_le_q (R := R) (π := π)
  have hf : PowerSeries.HasSubst (ltSeries R π q) := ltSeries_hasSubst (by omega)
  have ha : PowerSeries.HasSubst (ltEndo R π q a) := ltEndo_hasSubst a
  have hb : PowerSeries.HasSubst (ltEndo R π q b) := ltEndo_hasSubst b
  symm
  refine ltEndo_unique ?_ ?_ ?_
  · exact PowerSeries.constantCoeff_subst_eq_zero (ltEndo_constantCoeff b) _ (ltEndo_constantCoeff a)
  · rw [PowerSeries.coeff_subst' hb, finsum_eq_single _ 1]
    · simp [ltEndo_coeff_one, smul_eq_mul]
    · intro d hd
      cases d with
      | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff, ltEndo_constantCoeff]
      | succ d' =>
        cases d' with
        | zero => exact absurd rfl hd
        | succ d'' =>
          have hord : ((d'' + 2 : ℕ) : ENat) ≤ PowerSeries.order ((ltEndo R π q b) ^ (d'' + 2)) :=
            PowerSeries.le_order_pow_of_constantCoeff_eq_zero (d'' + 2)
              (ltEndo_constantCoeff (R := R) (π := π) (q := q) b)
          have hlt1 : (1 : ENat) < ((d'' + 2 : ℕ) : ENat) := Nat.cast_lt.mpr (by omega)
          have h0 : PowerSeries.coeff 1 ((ltEndo R π q b) ^ (d'' + 2)) = 0 :=
            PowerSeries.coeff_of_lt_order _ (lt_of_lt_of_le hlt1 hord)
          rw [h0, smul_zero]
  · rw [← PowerSeries.subst_comp_subst_apply ha hb (ltSeries R π q),
      ltEndo_commute a, PowerSeries.subst_comp_subst_apply hf hb (ltEndo R π q a),
      ltEndo_commute b, ← PowerSeries.subst_comp_subst_apply hb hf (ltEndo R π q a)]

end Endomorphisms

/-! ### Lubin–Tate Formal Group Law `F_f(X, Y)` -/

section FormalGroupLaw

variable (R : Type*) [CommRing R] (π : R) (q : ℕ) [LubinTateBase R π q]

/-- The Lubin–Tate formal group law `F_f(X, Y) ∈ R⟦X, Y⟧`, the unique power series
with `F_f(X, Y) = X + Y + (deg ≥ 2)` commuting with `f(X) = π X + X^q`. -/
def ltFGL : MvPowerSeries (Fin 2) R :=
  ltMvSeries R π q ![1, 1]

variable {R π q}

lemma ltFGL_constantCoeff : (ltFGL R π q).constantCoeff = 0 :=
  ltMvSeries_constantCoeff (R := R) (π := π) (q := q) ![1, 1]

lemma ltFGL_coeff_X : (ltFGL R π q).coeff (Finsupp.single 0 1) = 1 :=
  ltMvSeries_coeff_single_one (R := R) (π := π) (q := q) ![1, 1] 0

lemma ltFGL_coeff_Y : (ltFGL R π q).coeff (Finsupp.single 1 1) = 1 :=
  ltMvSeries_coeff_single_one (R := R) (π := π) (q := q) ![1, 1] 1

lemma ltFGL_commute :
    (ltSeries R π q).subst (ltFGL R π q) = (ltFGL R π q).subst (ltSeriesVec (Fin 2) R π q) :=
  ltMvSeries_commute (R := R) (π := π) (q := q) ![1, 1]

/-- Helper: linear coefficient of `F.subst g` when `F` has `F(0) = 0`, `coeff X = 1`,
`coeff Y = 1`, and `g 0, g 1` have zero constant term. -/
private lemma coeff_single_one_ltFGL_subst {σ : Type*}
    {g : Fin 2 → MvPowerSeries σ R} (hg0 : ∀ j, (g j).constantCoeff = 0) (i : σ) :
    ((ltFGL R π q).subst g).coeff (Finsupp.single i 1) =
      (g 0).coeff (Finsupp.single i 1) + (g 1).coeff (Finsupp.single i 1) := by
  classical
  have hg : MvPowerSeries.HasSubst g := MvPowerSeries.hasSubst_of_constantCoeff_zero hg0
  rw [MvPowerSeries.coeff_subst hg]
  have hsupp : ∀ n : Fin 2 →₀ ℕ, n ≠ Finsupp.single 0 1 → n ≠ Finsupp.single 1 1 →
      (ltFGL R π q).coeff n •
        (n.prod fun j e => g j ^ e).coeff (Finsupp.single i 1) = 0 := by
    intro n hn0 hn1
    by_cases hndeg : n.degree = 0
    · have hn : n = 0 := degree_eq_zero_iff.mp hndeg
      rw [hn, MvPowerSeries.coeff_zero_eq_constantCoeff, ltFGL_constantCoeff, zero_smul]
    · by_cases hndeg1 : n.degree = 1
      · have hsum : n 0 + n 1 = 1 := by
          have h1 : n.degree = ∑ j : Fin 2, n j := by
            change n.sum (fun _ k => k) = ∑ j : Fin 2, n j
            exact Finsupp.sum_fintype n (fun _ k => k) (fun _ => rfl)
          rw [Fin.sum_univ_two] at h1
          omega
        by_cases h0 : n 0 = 1
        · have h1 : n 1 = 0 := by omega
          have : n = Finsupp.single 0 1 := by ext j; fin_cases j <;> simp [h0, h1]
          exact absurd this hn0
        · have h0' : n 0 = 0 := by omega
          have h1 : n 1 = 1 := by omega
          have : n = Finsupp.single 1 1 := by ext j; fin_cases j <;> simp [h0', h1]
          exact absurd this hn1
      · have hge2 : 2 ≤ n.degree := by omega
        have hord : (n.degree : ENat) ≤ (n.prod fun j e => g j ^ e).order := by
          rw [Finsupp.prod]
          have hdeg_sum : (n.degree : ENat) = ∑ j ∈ n.support, (n j : ENat) := by
            change ((∑ j ∈ n.support, n j : ℕ) : ENat) = _
            rw [Nat.cast_sum]
          calc (n.degree : ENat) = ∑ j ∈ n.support, (n j : ENat) := hdeg_sum
            _ ≤ ∑ j ∈ n.support, (g j ^ n j).order := Finset.sum_le_sum fun j _ =>
                MvPowerSeries.le_order_pow_of_constantCoeff_eq_zero _ (hg0 j)
            _ ≤ (∏ j ∈ n.support, g j ^ n j).order := MvPowerSeries.le_order_prod _ _
        have hzero : (n.prod fun j e => g j ^ e).coeff (Finsupp.single i 1) = 0 :=
          MvPowerSeries.coeff_of_lt_order (lt_of_lt_of_le
            (by rw [Finsupp.degree_single]; exact_mod_cast (by omega : 1 < n.degree)) hord)
        rw [hzero, smul_zero]
  rw [finsum_eq_sum_of_support_subset _ (s := {Finsupp.single 0 1, Finsupp.single 1 1})]
  · rw [Finset.sum_pair (by intro h; have := Finsupp.ext_iff.mp h 0; simp at this)]
    simp [Finsupp.prod_single_index, ltFGL_coeff_X, ltFGL_coeff_Y]
  · intro n hn
    simp only [Function.mem_support, ne_eq] at hn
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
    by_contra hnot
    push Not at hnot
    exact hn (hsupp n hnot.1 hnot.2)

/-- Helper: `f(F(g₀, g₁)) = F(f(g₀), f(g₁))` for any `g₀, g₁` with zero constant term. -/
private lemma ltSeries_subst_ltFGL_subst {σ : Type*}
    {g : Fin 2 → MvPowerSeries σ R} (hg0 : ∀ j, (g j).constantCoeff = 0) :
    (ltSeries R π q).subst ((ltFGL R π q).subst g) =
      (ltFGL R π q).subst (fun j => (ltSeries R π q).subst (g j)) := by
  have hq : 2 ≤ q := LubinTateBase.two_le_q (R := R) (π := π)
  have hg : MvPowerSeries.HasSubst g := MvPowerSeries.hasSubst_of_constantCoeff_zero hg0
  have hF : PowerSeries.HasSubst (ltFGL R π q) :=
    PowerSeries.HasSubst.of_constantCoeff_zero ltFGL_constantCoeff
  calc (ltSeries R π q).subst ((ltFGL R π q).subst g)
      = ((ltSeries R π q).subst (ltFGL R π q)).subst g := by
          rw [PowerSeries.subst_def, PowerSeries.subst_def,
            MvPowerSeries.subst_comp_subst_apply hF.const hg]
    _ = ((ltFGL R π q).subst (ltSeriesVec (Fin 2) R π q)).subst g := by
          rw [ltFGL_commute]
    _ = (ltFGL R π q).subst (fun j => (ltSeriesVec (Fin 2) R π q j).subst g) :=
          MvPowerSeries.subst_comp_subst_apply (ltSeriesVec_hasSubst (by omega)) hg (ltFGL R π q)
    _ = (ltFGL R π q).subst (fun j => (ltSeries R π q).subst (g j)) := by
          congr 1; funext j
          rw [ltSeriesVec_eq_subst, PowerSeries.subst_def, PowerSeries.subst_def,
            MvPowerSeries.subst_comp_subst_apply (PowerSeries.HasSubst.X j).const hg]
          congr 1; funext ⟨⟩
          exact MvPowerSeries.subst_X hg j

/-- **Commutativity** of the Lubin–Tate formal group law: `F_f(X, Y) = F_f(Y, X)`. -/
theorem ltFGL_comm :
    ltFGL R π q = (ltFGL R π q).subst ![MvPowerSeries.X 1, MvPowerSeries.X 0] := by
  have hq : 2 ≤ q := LubinTateBase.two_le_q (R := R) (π := π)
  have hf2 : MvPowerSeries.HasSubst (ltSeriesVec (Fin 2) R π q) := ltSeriesVec_hasSubst (by omega)
  let g : Fin 2 → MvPowerSeries (Fin 2) R := ![MvPowerSeries.X 1, MvPowerSeries.X 0]
  have hg0 : ∀ j, (g j).constantCoeff = 0 := fun j => by fin_cases j <;> simp [g]
  have hg : MvPowerSeries.HasSubst g := MvPowerSeries.hasSubst_of_constantCoeff_zero hg0
  symm
  refine ltMvSeries_eq_of_commute (R := R) (π := π) (q := q) (L := ![1, 1]) ?_ ?_ ?_
  · exact MvPowerSeries.constantCoeff_subst_eq_zero hg hg0 ltFGL_constantCoeff
  · intro i
    rw [coeff_single_one_ltFGL_subst hg0 i]
    fin_cases i <;> simp [g, MvPowerSeries.coeff_index_single_X]
  · rw [ltSeries_subst_ltFGL_subst hg0, MvPowerSeries.subst_comp_subst_apply hg hf2]
    congr 1; funext j
    fin_cases j
    · simp [g, ltSeriesVec_eq_subst, MvPowerSeries.subst_X hf2]
    · simp [g, ltSeriesVec_eq_subst, MvPowerSeries.subst_X hf2]

/-- **Associativity** of the Lubin–Tate formal group law:
`F_f(F_f(X_0, X_1), X_2) = F_f(X_0, F_f(X_1, X_2))`. -/
theorem ltFGL_assoc :
    (ltFGL R π q).subst ![(ltFGL R π q).subst ![MvPowerSeries.X (R := R) (0 : Fin 3), MvPowerSeries.X 1],
        MvPowerSeries.X 2] =
      (ltFGL R π q).subst ![MvPowerSeries.X (R := R) (0 : Fin 3),
        (ltFGL R π q).subst ![MvPowerSeries.X 1, MvPowerSeries.X 2]] := by
  have hq : 2 ≤ q := LubinTateBase.two_le_q (R := R) (π := π)
  have hf3 : MvPowerSeries.HasSubst (ltSeriesVec (Fin 3) R π q) := ltSeriesVec_hasSubst (by omega)
  let gL : Fin 2 → MvPowerSeries (Fin 3) R :=
    ![(ltFGL R π q).subst ![MvPowerSeries.X (R := R) (0 : Fin 3), MvPowerSeries.X 1], MvPowerSeries.X 2]
  let gR : Fin 2 → MvPowerSeries (Fin 3) R :=
    ![MvPowerSeries.X (R := R) (0 : Fin 3), (ltFGL R π q).subst ![MvPowerSeries.X 1, MvPowerSeries.X 2]]
  have hX01 : ∀ j : Fin 2, (![MvPowerSeries.X (R := R) (0 : Fin 3), MvPowerSeries.X 1] j :
      MvPowerSeries (Fin 3) R).constantCoeff = 0 := fun j => by fin_cases j <;> simp
  have hX12 : ∀ j : Fin 2, (![MvPowerSeries.X (R := R) (1 : Fin 3), MvPowerSeries.X 2] j :
      MvPowerSeries (Fin 3) R).constantCoeff = 0 := fun j => by fin_cases j <;> simp
  have hgL0 : ∀ j, (gL j).constantCoeff = 0 := fun j => by
    fin_cases j
    · exact MvPowerSeries.constantCoeff_subst_eq_zero .X_X hX01 ltFGL_constantCoeff
    · simp [gL]
  have hgR0 : ∀ j, (gR j).constantCoeff = 0 := fun j => by
    fin_cases j
    · simp [gR]
    · exact MvPowerSeries.constantCoeff_subst_eq_zero .X_X hX12 ltFGL_constantCoeff
  have hgL : MvPowerSeries.HasSubst gL := MvPowerSeries.hasSubst_of_constantCoeff_zero hgL0
  have hgR : MvPowerSeries.HasSubst gR := MvPowerSeries.hasSubst_of_constantCoeff_zero hgR0
  have hL : (ltFGL R π q).subst gL = ltMvSeries R π q ![1, 1, 1] := by
    refine ltMvSeries_eq_of_commute (R := R) (π := π) (q := q) (L := ![1, 1, 1]) ?_ ?_ ?_
    · exact MvPowerSeries.constantCoeff_subst_eq_zero hgL hgL0 ltFGL_constantCoeff
    · intro i
      rw [coeff_single_one_ltFGL_subst hgL0 i]
      dsimp only [gL, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [coeff_single_one_ltFGL_subst hX01 i]
      fin_cases i <;> simp [MvPowerSeries.coeff_index_single_X]
    · rw [ltSeries_subst_ltFGL_subst hgL0, MvPowerSeries.subst_comp_subst_apply hgL hf3]
      congr 1; funext j
      fin_cases j
      · change (ltSeries R π q).subst
            ((ltFGL R π q).subst ![MvPowerSeries.X (R := R) (0 : Fin 3), MvPowerSeries.X 1]) =
          ((ltFGL R π q).subst ![MvPowerSeries.X (R := R) (0 : Fin 3), MvPowerSeries.X 1]).subst
            (ltSeriesVec (Fin 3) R π q)
        rw [ltSeries_subst_ltFGL_subst hX01, MvPowerSeries.subst_comp_subst_apply .X_X hf3]
        congr 1; funext k
        fin_cases k <;> simp [ltSeriesVec_eq_subst, MvPowerSeries.subst_X hf3]
      · simp [gL, ltSeriesVec_eq_subst, MvPowerSeries.subst_X hf3]
  have hR : (ltFGL R π q).subst gR = ltMvSeries R π q ![1, 1, 1] := by
    refine ltMvSeries_eq_of_commute (R := R) (π := π) (q := q) (L := ![1, 1, 1]) ?_ ?_ ?_
    · exact MvPowerSeries.constantCoeff_subst_eq_zero hgR hgR0 ltFGL_constantCoeff
    · intro i
      rw [coeff_single_one_ltFGL_subst hgR0 i]
      dsimp only [gR, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [coeff_single_one_ltFGL_subst hX12 i]
      fin_cases i <;> simp [MvPowerSeries.coeff_index_single_X]
    · rw [ltSeries_subst_ltFGL_subst hgR0, MvPowerSeries.subst_comp_subst_apply hgR hf3]
      congr 1; funext j
      fin_cases j
      · simp [gR, ltSeriesVec_eq_subst, MvPowerSeries.subst_X hf3]
      · change (ltSeries R π q).subst
            ((ltFGL R π q).subst ![MvPowerSeries.X (R := R) (1 : Fin 3), MvPowerSeries.X 2]) =
          ((ltFGL R π q).subst ![MvPowerSeries.X (R := R) (1 : Fin 3), MvPowerSeries.X 2]).subst
            (ltSeriesVec (Fin 3) R π q)
        rw [ltSeries_subst_ltFGL_subst hX12, MvPowerSeries.subst_comp_subst_apply .X_X hf3]
        congr 1; funext k
        fin_cases k <;> simp [ltSeriesVec_eq_subst, MvPowerSeries.subst_X hf3]
  exact hL.trans hR.symm

/-- Right identity: `F_f(X, 0) = X`. -/
theorem ltFGL_zero_right :
    (ltFGL R π q).subst ![PowerSeries.X, 0] = (PowerSeries.X : PowerSeries R) := by
  have hq : 2 ≤ q := LubinTateBase.two_le_q (R := R) (π := π)
  let g : Fin 2 → PowerSeries R := ![PowerSeries.X, 0]
  have hg0 : ∀ j, (g j).constantCoeff = 0 := fun j => by fin_cases j <;> simp [g]
  have hg : MvPowerSeries.HasSubst g := MvPowerSeries.hasSubst_of_constantCoeff_zero hg0
  have hf : PowerSeries.HasSubst (ltSeries R π q) := ltSeries_hasSubst (by omega)
  have hEq : (ltFGL R π q).subst g = ltEndo R π q 1 := by
    refine ltEndo_unique ?_ ?_ ?_
    · exact MvPowerSeries.constantCoeff_subst_eq_zero hg hg0 ltFGL_constantCoeff
    · have h := coeff_single_one_ltFGL_subst (R := R) (π := π) (q := q) hg0 ()
      simpa [g, PowerSeries.coeff, PowerSeries.X, MvPowerSeries.coeff_index_single_X] using h
    · rw [ltSeries_subst_ltFGL_subst hg0, PowerSeries.subst_def,
        MvPowerSeries.subst_comp_subst_apply hg hf.const]
      congr 1; funext j
      fin_cases j
      · change (ltSeries R π q).subst PowerSeries.X =
            MvPowerSeries.subst (fun _ => ltSeries R π q) PowerSeries.X
        rw [PowerSeries.X_subst, PowerSeries.X, MvPowerSeries.subst_X hf.const ()]
      · change (ltSeries R π q).subst 0 =
            MvPowerSeries.subst (fun _ => ltSeries R π q) 0
        rw [PowerSeries.subst_zero_of_constantCoeff_zero (ltSeries_constantCoeff (by omega)),
          ← MvPowerSeries.coe_substAlgHom hf.const, map_zero]
  rw [hEq, ltEndo_one]

/-- Left identity: `F_f(0, X) = X`. -/
theorem ltFGL_zero_left :
    (ltFGL R π q).subst ![0, PowerSeries.X] = (PowerSeries.X : PowerSeries R) := by
  let g : Fin 2 → PowerSeries R := ![0, PowerSeries.X]
  have hg0 : ∀ j, (g j).constantCoeff = 0 := fun j => by fin_cases j <;> simp [g]
  have hg : MvPowerSeries.HasSubst g := MvPowerSeries.hasSubst_of_constantCoeff_zero hg0
  have h1 : (ltFGL R π q).subst g =
      ((ltFGL R π q).subst ![MvPowerSeries.X (R := R) (1 : Fin 2), MvPowerSeries.X 0]).subst g := by
    rw [← ltFGL_comm]
  rw [h1, MvPowerSeries.subst_comp_subst_apply .X_X hg]
  convert ltFGL_zero_right (R := R) (π := π) (q := q) using 2
  funext j; fin_cases j <;> simp [g, MvPowerSeries.subst_X hg]

/-- Bundled Mathlib `FormalGroup R` for the Lubin–Tate formal group law. -/
def ltFormalGroup (R : Type*) [CommRing R] (π : R) (q : ℕ) [LubinTateBase R π q] :
    FormalGroup R where
  toPowerSeries := ltFGL R π q
  zero_constantCoeff := ltFGL_constantCoeff
  lin_coeff_X := ltFGL_coeff_X
  lin_coeff_Y := ltFGL_coeff_Y
  assoc := ltFGL_assoc

instance (R : Type*) [CommRing R] (π : R) (q : ℕ) [LubinTateBase R π q] :
    (ltFormalGroup R π q).IsComm where
  comm := ltFGL_comm

/-- **Additivity of Lubin–Tate endomorphisms**: `[a + b]_f(X) = F_f([a]_f(X), [b]_f(X))`. -/
theorem ltEndo_add (a b : R) :
    ltEndo R π q (a + b) = (ltFGL R π q).subst ![ltEndo R π q a, ltEndo R π q b] := by
  have hq : 2 ≤ q := LubinTateBase.two_le_q (R := R) (π := π)
  let g : Fin 2 → PowerSeries R := ![ltEndo R π q a, ltEndo R π q b]
  have hg0 : ∀ j, (g j).constantCoeff = 0 := fun j => by
    fin_cases j
    · exact ltEndo_constantCoeff a
    · exact ltEndo_constantCoeff b
  have hg : MvPowerSeries.HasSubst g := MvPowerSeries.hasSubst_of_constantCoeff_zero hg0
  have hf : PowerSeries.HasSubst (ltSeries R π q) := ltSeries_hasSubst (by omega)
  symm
  refine ltEndo_unique ?_ ?_ ?_
  · exact MvPowerSeries.constantCoeff_subst_eq_zero hg hg0 ltFGL_constantCoeff
  · have h := coeff_single_one_ltFGL_subst (R := R) (π := π) (q := q) hg0 ()
    change ((ltFGL R π q).subst g).coeff (Finsupp.single () 1) = a + b
    rw [h]
    exact congrArg₂ (· + ·) (ltEndo_coeff_one a) (ltEndo_coeff_one b)
  · rw [ltSeries_subst_ltFGL_subst hg0, PowerSeries.subst_def,
      MvPowerSeries.subst_comp_subst_apply hg hf.const]
    congr 1; funext j
    fin_cases j
    · simpa [g, PowerSeries.subst_def] using ltEndo_commute (R := R) (π := π) (q := q) a
    · simpa [g, PowerSeries.subst_def] using ltEndo_commute (R := R) (π := π) (q := q) b

end FormalGroupLaw

end New.Congruences.FontaineLaffaille
