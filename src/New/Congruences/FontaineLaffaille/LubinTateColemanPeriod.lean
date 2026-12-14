/-
Copyright (c) 2026 Park Junhu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Park Junhu
-/
import New.Congruences.FontaineLaffaille.LubinTateCharacter
import New.Congruences.FontaineLaffaille.O5ChartFreeFixedRatios
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# Lubin–Tate Coleman Period, Labelled Hodge–Tate Weights, and `[ghsweights, Lemma 5.1.6(i)]`

This module carries out the general unramified `f ≥ 1` (`W(𝔽_{p^f}) = New.Lift.WittFq f`) construction:
1. Existence of a nonzero Lubin–Tate Tate module generator `t : LTTateModule p f`, its norm tower,
   rank-1 `WittFq f`-module bijection, and Lubin–Tate Galois character `ltCharWitt : Γ →* (WittFq f)ˣ`.
2. Lubin–Tate formal logarithm `ltLog : PowerSeries ℚ_[p]` (via its integral derivative in `ℤ_[p]⟦X⟧`)
   with `ltLog(p X + X^q) = p * ltLog(X)` and `k * ltLog.coeff k ∈ ℤ_[p]`.
3. Tilt `x_t ∈ OFlat` and `p`-adic Coleman lift `y_t = lim_n f^[n]([x_t^{1/q^n}]) ∈ Ainf` with
   `φ^f(y_t) = f(y_t)`, `θ(y_t) = 0`, `θ(φ^{-fm}(y_t)) = t.seq m`, and `y_t^2 ∣ g • y_t - χ_LT(g) y_t`.
4. Coleman period `t_LT = ltLog(y_t) ∈ Amax` with `φ^f(t_LT) = p * t_LT`, `g • t_LT = χ_LT(g) * t_LT`,
   `t_LT ≠ 0`, norm relation `∏_{r < f} φ^r(t_LT) = a * tPeriod` (`a ∈ ℚ_[p]ˣ`), unitness in `Bmax`,
   and nonvanishing of `θ(t_LT / tPeriod)` and `θ(φ^r(t_LT))` (`1 ≤ r < f`).
5. Vandermonde splitting `Bmax ⊗[ℤ_[p]] WittFq f ≃ₐ[Bmax] (Fin f → Bmax)`, unit crystalline periods,
   labelled Hodge–Tate weights (`1` at `emb i`, `0` at `emb j` for `j ≠ i`), and the general `f ≥ 1`
   instantiation of `[ghsweights, Lemma 5.1.6(i)]` (`exists_prescribed_weight_crystalline_char_wittFq`).
-/

noncomputable section

namespace New.Congruences.FontaineLaffaille

open New New.Period New.Lift Polynomial PowerSeries WittVector Filter Topology TensorProduct

/-! ### Section 1: Existence of a nonzero `LTTateModule`, norm tower, and rank-1 bijection -/

section TateModuleGenerator

variable {p : ℕ} [hp : ThePrime p]

private lemma two_le_prime_pow {f : ℕ} (hf : 1 ≤ f) : 2 ≤ p ^ f := by
  calc 2 ≤ p := hp.out.two_le
    _ = p ^ 1 := (pow_one p).symm
    _ ≤ p ^ f := Nat.pow_le_pow_right hp.out.pos hf

/-- Existence of a nonzero compatible Lubin–Tate torsion sequence `t : LTTateModule p f`
with `t.seq 1 ≠ 0`, constructed inside `PadicAlgCl p ⊆ ℂ_[p]` using algebraic closedness. -/
theorem exists_ltTateModule_nonzero (f : ℕ) (hf : 1 ≤ f) :
    ∃ t : LTTateModule p f, t.seq 1 ≠ 0 := by
  have hq : 2 ≤ p ^ f := two_le_prime_pow hf
  -- Step 1: pick a root `r₁ ∈ PadicAlgCl p` of `X ^ (p^f - 1) + p`
  have h1 : ∃ r : PadicAlgCl p, r ≠ 0 ∧ (p : PadicAlgCl p) * r + r ^ (p ^ f) = 0 := by
    let P : Polynomial (PadicAlgCl p) := Polynomial.X ^ (p ^ f - 1) + Polynomial.C (p : PadicAlgCl p)
    have hdeg : P.degree ≠ 0 := by
      have hlt : (Polynomial.C (p : PadicAlgCl p)).degree <
          (Polynomial.X ^ (p ^ f - 1) : Polynomial (PadicAlgCl p)).degree := by
        rw [Polynomial.degree_X_pow]
        calc (Polynomial.C (p : PadicAlgCl p)).degree ≤ 0 := Polynomial.degree_C_le
          _ < ((p ^ f - 1 : ℕ) : WithBot ℕ) := by exact_mod_cast (by omega : 0 < p ^ f - 1)
      rw [Polynomial.degree_add_eq_left_of_degree_lt hlt, Polynomial.degree_X_pow]
      exact_mod_cast (by omega : p ^ f - 1 ≠ 0)
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root P hdeg
    have hr_eval : r ^ (p ^ f - 1) + (p : PadicAlgCl p) = 0 := by
      simpa [P, Polynomial.IsRoot] using hr
    have hr0 : r ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by omega : p ^ f - 1 ≠ 0), zero_add] at hr_eval
      exact Nat.cast_ne_zero.mpr hp.out.ne_zero hr_eval
    refine ⟨r, hr0, ?_⟩
    have hpow : r ^ (p ^ f) = r * r ^ (p ^ f - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    rw [hpow]
    linear_combination r * hr_eval
  -- Step 2: for every `y ∈ PadicAlgCl p`, pick a root of `X^(p^f) + p X - y`
  have hstep : ∀ y : PadicAlgCl p, ∃ x : PadicAlgCl p,
      (p : PadicAlgCl p) * x + x ^ (p ^ f) = y := by
    intro y
    let Q : Polynomial (PadicAlgCl p) :=
      Polynomial.X ^ (p ^ f) + Polynomial.C (p : PadicAlgCl p) * Polynomial.X - Polynomial.C y
    have hdeg_lin : (Polynomial.C (p : PadicAlgCl p) * Polynomial.X - Polynomial.C y).degree <
        (Polynomial.X ^ (p ^ f) : Polynomial (PadicAlgCl p)).degree := by
      rw [Polynomial.degree_X_pow]
      refine lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt ?_ ?_)
      · calc (Polynomial.C (p : PadicAlgCl p) * Polynomial.X).degree
            ≤ (Polynomial.C (p : PadicAlgCl p)).degree + Polynomial.X.degree := Polynomial.degree_mul_le _ _
          _ ≤ 0 + 1 := add_le_add Polynomial.degree_C_le Polynomial.degree_X_le
          _ < ((p ^ f : ℕ) : WithBot ℕ) := by exact_mod_cast (by omega : 1 < p ^ f)
      · calc (Polynomial.C y).degree ≤ 0 := Polynomial.degree_C_le
          _ < ((p ^ f : ℕ) : WithBot ℕ) := by exact_mod_cast (by omega : 0 < p ^ f)
    have hQ_eq : Q = Polynomial.X ^ (p ^ f) + (Polynomial.C (p : PadicAlgCl p) * Polynomial.X - Polynomial.C y) := by
      simp only [Q]; ring
    have hdeg : Q.degree ≠ 0 := by
      rw [hQ_eq, Polynomial.degree_add_eq_left_of_degree_lt hdeg_lin, Polynomial.degree_X_pow]
      exact_mod_cast (by omega : p ^ f ≠ 0)
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_root Q hdeg
    refine ⟨x, ?_⟩
    have hx_eval : x ^ (p ^ f) + (p : PadicAlgCl p) * x - y = 0 := by
      simpa [Q, Polynomial.IsRoot] using hx
    linear_combination hx_eval
  choose r1 hr1_ne hr1_eq using h1
  choose next hnext using hstep
  let seqAlg : ℕ → PadicAlgCl p := fun n =>
    Nat.rec 0 (fun k prev => if k = 0 then r1 else next prev) n
  have hseq0 : seqAlg 0 = 0 := rfl
  have hseq1 : seqAlg 1 = r1 := rfl
  have hseq_compat : ∀ n : ℕ, (p : PadicAlgCl p) * seqAlg (n + 1) + seqAlg (n + 1) ^ (p ^ f) = seqAlg n := by
    intro n
    cases n with
    | zero => simpa [hseq0, hseq1] using hr1_eq
    | succ n =>
      change (p : PadicAlgCl p) * next (seqAlg (n + 1)) + (next (seqAlg (n + 1))) ^ (p ^ f) = seqAlg (n + 1)
      exact hnext (seqAlg (n + 1))
  let ι : PadicAlgCl p →+* ℂ_[p] := algebraMap (PadicAlgCl p) ℂ_[p]
  refine ⟨⟨fun n => ι (seqAlg n), by simp [hseq0], fun n => ?_⟩, ?_⟩
  · have h := congrArg ι (hseq_compat n)
    simpa [map_add, map_mul, map_pow, map_natCast] using h
  · dsimp only
    rw [hseq1]
    intro h0
    exact hr1_ne ((RingHom.injective ι) (by simpa using h0))

/-- For `t : LTTateModule p f` with `t.seq 1 ≠ 0`, `‖t.seq 1‖ ^ (p^f - 1) = ‖p‖`. -/
lemma LTTateModule.norm_seq_one_pow {f : ℕ} (hf : 1 ≤ f) {t : LTTateModule p f}
    (ht1 : t.seq 1 ≠ 0) :
    ‖t.seq 1‖ ^ (p ^ f - 1) = ‖(p : ℂ_[p])‖ := by
  have hq : 2 ≤ p ^ f := two_le_prime_pow hf
  have hcompat := t.seq_compat 0
  rw [t.seq_zero] at hcompat
  have hpow : t.seq 1 ^ (p ^ f) = t.seq 1 * t.seq 1 ^ (p ^ f - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hfac : t.seq 1 * ((p : ℂ_[p]) + t.seq 1 ^ (p ^ f - 1)) = 0 := by
    linear_combination hcompat - hpow
  have hsum : (p : ℂ_[p]) + t.seq 1 ^ (p ^ f - 1) = 0 :=
    (mul_eq_zero.mp hfac).resolve_left ht1
  have heq : t.seq 1 ^ (p ^ f - 1) = -(p : ℂ_[p]) := eq_neg_of_add_eq_zero_right hsum
  rw [← norm_pow, heq, norm_neg]

/-- For `t : LTTateModule p f` with `t.seq 1 ≠ 0` and `n ≥ 1`, `‖p‖ ≤ ‖t.seq n‖` and
`‖t.seq (n + 1)‖ ^ (p^f) = ‖t.seq n‖`. -/
lemma LTTateModule.norm_p_le_norm_seq {f : ℕ} (hf : 1 ≤ f) {t : LTTateModule p f}
    (ht1 : t.seq 1 ≠ 0) :
    ∀ n : ℕ, 1 ≤ n → ‖(p : ℂ_[p])‖ ≤ ‖t.seq n‖ := by
  have hq : 2 ≤ p ^ f := two_le_prime_pow hf
  intro n hn
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      have h1 := t.norm_seq_one_pow hf ht1
      have hlt : ‖t.seq 1‖ < 1 := t.norm_seq_lt_one hf 1
      calc ‖(p : ℂ_[p])‖ = ‖t.seq 1‖ ^ (p ^ f - 1) := h1.symm
        _ ≤ ‖t.seq 1‖ ^ 1 := pow_le_pow_of_le_one (norm_nonneg _) hlt.le (by omega)
        _ = ‖t.seq 1‖ := pow_one _
    | succ n' =>
      have ihn : ‖(p : ℂ_[p])‖ ≤ ‖t.seq (n' + 1)‖ := ih (by omega)
      have hlt : ‖t.seq (n' + 2)‖ < 1 := t.norm_seq_lt_one hf (n' + 2)
      have hpx : ‖(p : ℂ_[p]) * t.seq (n' + 2)‖ < ‖t.seq (n' + 1)‖ := by
        rw [norm_mul]
        calc ‖(p : ℂ_[p])‖ * ‖t.seq (n' + 2)‖
            < ‖(p : ℂ_[p])‖ * 1 := mul_lt_mul_of_pos_left hlt (norm_p_pos (p := p))
          _ = ‖(p : ℂ_[p])‖ := mul_one _
          _ ≤ ‖t.seq (n' + 1)‖ := ihn
      have hcompat := t.seq_compat (n' + 1)
      have hpow_eq : t.seq (n' + 2) ^ (p ^ f) = t.seq (n' + 1) - (p : ℂ_[p]) * t.seq (n' + 2) :=
        eq_sub_of_add_eq' hcompat
      have hne : ‖t.seq (n' + 1)‖ ≠ ‖-((p : ℂ_[p]) * t.seq (n' + 2))‖ := by
        rw [norm_neg]; exact hpx.ne'
      have hultra : ‖t.seq (n' + 2) ^ (p ^ f)‖ = ‖t.seq (n' + 1)‖ := by
        rw [hpow_eq, sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne,
          norm_neg, max_eq_left hpx.le]
      rw [norm_pow] at hultra
      calc ‖(p : ℂ_[p])‖ ≤ ‖t.seq (n' + 1)‖ := ihn
        _ = ‖t.seq (n' + 2)‖ ^ (p ^ f) := hultra.symm
        _ ≤ ‖t.seq (n' + 2)‖ ^ 1 := pow_le_pow_of_le_one (norm_nonneg _) hlt.le (by omega)
        _ = ‖t.seq (n' + 2)‖ := pow_one _

lemma LTTateModule.seq_ne_zero {f : ℕ} (hf : 1 ≤ f) {t : LTTateModule p f}
    (ht1 : t.seq 1 ≠ 0) {n : ℕ} (hn : 1 ≤ n) : t.seq n ≠ 0 := by
  intro h0
  have hle := t.norm_p_le_norm_seq hf ht1 n hn
  rw [h0, norm_zero] at hle
  linarith [norm_p_pos (p := p)]

/-! ### `WittFq f` as a Lubin–Tate base and its canonical embedding into `ℂ_[p]` -/

/-- `flatFq f` as a `Fintype`. -/
noncomputable instance instFintypeFlatFq (f : ℕ+) : Fintype (flatFq f) :=
  Fintype.ofFinite (flatFq f)

lemma card_flatFq_eq (f : ℕ+) : Fintype.card (flatFq f) = p ^ f.val := by
  rw [← Nat.card_eq_fintype_card]
  exact card_flatFq f

/-- `WittFq f` is a Lubin–Tate base with `π = p` and `q = p ^ f.val`. -/
instance lubinTateBase_wittFq (f : ℕ+) :
    LubinTateBase (WittFq f) (p : WittFq f) (p ^ f.val) := by
  have h := lubinTateBase_wittVector p (flatFq f)
  rwa [card_flatFq_eq f] at h

/-- The canonical `ℤ_[p]`-algebra embedding `WittFq f →ₐ[ℤ_[p]] ℂ_[p]` obtained by composing
`algebraMap (WittFq f) Ainf` with `θ : Ainf →+* OC` and `OC ⊆ ℂ_[p]`. -/
def wittFqEmb (f : ℕ+) : WittFq f →ₐ[ℤ_[p]] ℂ_[p] :=
  OC.toPadicIntAlgHom (theta.comp (algebraMap (WittFq f) Ainf))

lemma norm_wittFqEmb_le_one (f : ℕ+) (r : WittFq f) : ‖wittFqEmb f r‖ ≤ 1 := by
  change ‖((theta (algebraMap (WittFq f) Ainf r) : OC) : ℂ_[p])‖ ≤ 1
  exact mem_valRingCp.mp (theta (algebraMap (WittFq f) Ainf r)).2

lemma wittFqEmb_p (f : ℕ+) : wittFqEmb f (p : WittFq f) = (p : ℂ_[p]) := by
  simp

/-! ### Rank-1 `WittFq f`-module bijection on `LTTateModule p f.val` -/

lemma ltTateSmul_zero {R : Type*} [CommRing R] {π : R} {f : ℕ} (hf : 1 ≤ f)
    [LubinTateBase R π (p ^ f)] (ι : R →+* ℂ_[p]) (hι : ∀ r : R, ‖ι r‖ ≤ 1)
    (hπ : ι π = (p : ℂ_[p])) (t : LTTateModule p f) (n : ℕ) :
    (ltTateSmul (π := π) hf ι hι hπ 0 t).seq n = 0 := by
  simp [ltTateSmul]

lemma ltTateSmul_pi_seq_succ {R : Type*} [CommRing R] {π : R} {f : ℕ} (hf : 1 ≤ f)
    [LubinTateBase R π (p ^ f)] (ι : R →+* ℂ_[p]) (hι : ∀ r : R, ‖ι r‖ ≤ 1)
    (hπ : ι π = (p : ℂ_[p])) (t : LTTateModule p f) (n : ℕ) :
    (ltTateSmul (π := π) hf ι hι hπ π t).seq (n + 1) = t.seq n := by
  simp only [ltTateSmul, ltEndo_pi]
  rw [evalSeries_ltSeries ι hι π (p ^ f) (t.norm_seq_lt_one hf (n + 1)), hπ, t.seq_compat n]

lemma ltTateSmul_pi_pow_seq {R : Type*} [CommRing R] {π : R} {f : ℕ} (hf : 1 ≤ f)
    [LubinTateBase R π (p ^ f)] (ι : R →+* ℂ_[p]) (hι : ∀ r : R, ‖ι r‖ ≤ 1)
    (hπ : ι π = (p : ℂ_[p])) (t : LTTateModule p f) (m n : ℕ) :
    (ltTateSmul (π := π) hf ι hι hπ (π ^ m) t).seq (n + m) = t.seq n := by
  induction m generalizing n with
  | zero =>
    simp [ltTateSmul_one]
  | succ m ih =>
    rw [pow_succ', ltTateSmul_mul, show n + (m + 1) = (n + m) + 1 by omega,
      ltTateSmul_pi_seq_succ, ih]

lemma ltTateSmul_pi_pow_seq_eq_zero {R : Type*} [CommRing R] {π : R} {f : ℕ} (hf : 1 ≤ f)
    [LubinTateBase R π (p ^ f)] (ι : R →+* ℂ_[p]) (hι : ∀ r : R, ‖ι r‖ ≤ 1)
    (hπ : ι π = (p : ℂ_[p])) (t : LTTateModule p f) {m n : ℕ} (hnm : n ≤ m) :
    (ltTateSmul (π := π) hf ι hι hπ (π ^ m) t).seq n = 0 := by
  induction n generalizing m with
  | zero => exact (ltTateSmul (π := π) hf ι hι hπ (π ^ m) t).seq_zero
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m' =>
      rw [pow_succ', ltTateSmul_mul, ltTateSmul_pi_seq_succ]
      exact ih (by omega)

lemma ltTateSmul_seq_eq_of_sub_dvd {R : Type*} [CommRing R] {π : R} {f : ℕ} (hf : 1 ≤ f)
    [LubinTateBase R π (p ^ f)] (ι : R →+* ℂ_[p]) (hι : ∀ r : R, ‖ι r‖ ≤ 1)
    (hπ : ι π = (p : ℂ_[p])) (t : LTTateModule p f) {a b : R} {n : ℕ}
    (hdvd : π ^ n ∣ a - b) :
    (ltTateSmul (π := π) hf ι hι hπ a t).seq n = (ltTateSmul (π := π) hf ι hι hπ b t).seq n := by
  obtain ⟨c, hc⟩ := hdvd
  have hab : a = b + π ^ n * c := eq_add_of_sub_eq' hc
  rw [hab]
  have hzero : (ltTateSmul (π := π) hf ι hι hπ (π ^ n * c) t).seq n = 0 := by
    rw [ltTateSmul_mul]
    exact ltTateSmul_pi_pow_seq_eq_zero hf ι hι hπ (ltTateSmul (π := π) hf ι hι hπ c t) le_rfl
  have hadd := congrArg Subtype.val (ltBallSmul_add (π := π) (q := p ^ f) ι hι b (π ^ n * c)
    ⟨t.seq n, t.norm_seq_lt_one hf n⟩)
  dsimp only [ltBallSmul, ltBallAdd] at hadd
  dsimp only [ltTateSmul] at hzero ⊢
  rw [hadd, hzero]
  have hright := evalSeries_mvSubst2 ι hι (ltFGL R π (p ^ f))
    (g₀ := PowerSeries.X) (g₁ := 0) (by simp) (by simp)
    (norm_evalSeries_lt_one ι hι (ltEndo_constantCoeff (R := R) (π := π) (q := p ^ f) b)
      (t.norm_seq_lt_one hf n))
  rw [ltFGL_zero_right, evalSeries_X, evalSeries_zero] at hright
  exact hright.symm

/-- Every nonzero element `a : WittFq f` can be written as `p ^ m * u` with `u` a unit,
or if `p ^ n ∤ a` then `a = p ^ m * u` with `m < n` and `u` a unit. -/
private lemma wittFq_exists_p_pow_mul_unit {f : ℕ+} {a : WittFq f} {n : ℕ}
    (hndvd : ¬ (p : WittFq f) ^ n ∣ a) :
    ∃ (m : ℕ) (u : (WittFq f)ˣ), m < n ∧ a = (p : WittFq f) ^ m * (u : WittFq f) := by
  induction n generalizing a with
  | zero => simp at hndvd
  | succ n ih =>
    by_cases hp_dvd : (p : WittFq f) ∣ a
    · obtain ⟨b, rfl⟩ := hp_dvd
      have hbn : ¬ (p : WittFq f) ^ n ∣ b := by
        intro h
        apply hndvd
        rw [pow_succ']
        exact mul_dvd_mul_left (p : WittFq f) h
      obtain ⟨m, u, hm, rfl⟩ := ih hbn
      refine ⟨m + 1, u, by omega, ?_⟩
      rw [pow_succ', mul_assoc]
    · have hu : IsUnit a := by
        rw [Ainf.isUnit_iff_isUnit_constantCoeff]
        rw [Witt.p_dvd_iff] at hp_dvd
        exact isUnit_iff_ne_zero.mpr hp_dvd
      exact ⟨0, hu.unit, Nat.zero_lt_succ n, by simp⟩

/-- In `WittFq f`, `p ^ n ∣ a` iff `WittVector.truncate n a = 0`. -/
private lemma wittFq_p_pow_dvd_iff_truncate_eq_zero {f : ℕ+} (a : WittFq f) (n : ℕ) :
    (p : WittFq f) ^ n ∣ a ↔ WittVector.truncate n a = 0 := by
  induction n generalizing a with
  | zero =>
    simp only [pow_zero, one_dvd, true_iff]
    ext i
    exact Fin.elim0 i
  | succ n ih =>
    constructor
    · rintro ⟨b, rfl⟩
      rw [pow_succ', mul_assoc]
      have h0 : (p : WittFq f) * ((p : WittFq f) ^ n * b) =
          ((p : WittFq f) ^ n * b) * (p : WittFq f) := mul_comm _ _
      rw [h0]
      apply TruncatedWittVector.ext; rintro ⟨i, hi⟩
      rw [WittVector.coeff_truncate, TruncatedWittVector.coeff_zero]
      cases i with
      | zero =>
        rw [WittVector.mul_charP_coeff_zero]
      | succ i' =>
        rw [WittVector.mul_charP_coeff_succ]
        have htr : WittVector.truncate n ((p : WittFq f) ^ n * b) = 0 :=
          (ih _).mp (dvd_mul_right _ _)
        have hc := congrArg (fun v : TruncatedWittVector p n (flatFq f) => v.coeff ⟨i', by omega⟩) htr
        rw [WittVector.coeff_truncate, TruncatedWittVector.coeff_zero] at hc
        rw [hc, zero_pow hp.out.ne_zero]
    · intro htr
      have h0 : a.coeff 0 = 0 := by
        have hc := congrArg (fun v : TruncatedWittVector p (n + 1) (flatFq f) =>
          v.coeff ⟨0, Nat.zero_lt_succ n⟩) htr
        simpa [WittVector.coeff_truncate] using hc
      obtain ⟨b, hb⟩ : (p : WittFq f) ∣ a := by
        rw [Witt.p_dvd_iff]
        exact h0
      rw [hb, pow_succ']
      apply mul_dvd_mul_left (p : WittFq f)
      rw [ih b]
      apply TruncatedWittVector.ext; rintro ⟨i, hi⟩
      rw [WittVector.coeff_truncate, TruncatedWittVector.coeff_zero]
      have hc := congrArg (fun v : TruncatedWittVector p (n + 1) (flatFq f) =>
        v.coeff ⟨i + 1, by omega⟩) htr
      rw [hb, mul_comm (p : WittFq f) b, WittVector.coeff_truncate,
        WittVector.mul_charP_coeff_succ, TruncatedWittVector.coeff_zero] at hc
      exact eq_zero_of_pow_eq_zero hc

/-- **Rank-1 Lubin–Tate Tate module bijection**: for any `t : LTTateModule p f.val` with
`t.seq 1 ≠ 0`, the `WittFq f`-action `a ↦ ltTateSmul a t` is a bijection `WittFq f ≃ LTTateModule p f.val`. -/
theorem ltTateSmul_bijective_wittFq (f : ℕ+) {t : LTTateModule p f.val} (ht1 : t.seq 1 ≠ 0) :
    Function.Bijective (fun a : WittFq f =>
      ltTateSmul (π := (p : WittFq f)) f.pos (wittFqEmb f).toRingHom
        (norm_wittFqEmb_le_one f) (wittFqEmb_p f) a t) := by
  classical
  have hq : 2 ≤ p ^ f.val := two_le_prime_pow f.pos
  -- Helper: injectivity at level `n`: if `(ltTateSmul a t).seq n = (ltTateSmul b t).seq n`, then `p^n ∣ a - b`.
  have hlevel_inj : ∀ (n : ℕ) (a b : WittFq f),
      (ltTateSmul (π := (p : WittFq f)) f.pos (wittFqEmb f).toRingHom
        (norm_wittFqEmb_le_one f) (wittFqEmb_p f) a t).seq n =
      (ltTateSmul (π := (p : WittFq f)) f.pos (wittFqEmb f).toRingHom
        (norm_wittFqEmb_le_one f) (wittFqEmb_p f) b t).seq n →
      (p : WittFq f) ^ n ∣ a - b := by
    intro n a b hab
    by_contra hndvd
    obtain ⟨m, u, hmn, hsub⟩ := wittFq_exists_p_pow_mul_unit hndvd
    -- `(ltTateSmul (a - b) t).seq n = 0`
    have hzero_sub : (ltTateSmul (π := (p : WittFq f)) f.pos (wittFqEmb f).toRingHom
        (norm_wittFqEmb_le_one f) (wittFqEmb_p f) (a - b) t).seq n = 0 := by
      have hadd := congrArg Subtype.val (ltBallSmul_add (π := (p : WittFq f)) (q := p ^ f.val)
        (wittFqEmb f).toRingHom (norm_wittFqEmb_le_one f) a (-b)
        ⟨t.seq n, t.norm_seq_lt_one f.pos n⟩)
      have hadd_b := congrArg Subtype.val (ltBallSmul_add (π := (p : WittFq f)) (q := p ^ f.val)
        (wittFqEmb f).toRingHom (norm_wittFqEmb_le_one f) b (-b)
        ⟨t.seq n, t.norm_seq_lt_one f.pos n⟩)
      dsimp only [ltBallSmul, ltBallAdd] at hadd hadd_b
      rw [sub_eq_add_neg]
      dsimp only [ltTateSmul] at hab ⊢
      rw [hadd, hab, ← hadd_b, add_neg_cancel, ltEndo_zero, evalSeries_zero]
    rw [hsub, ltTateSmul_mul, show n = (n - m) + m by omega, ltTateSmul_pi_pow_seq] at hzero_sub
    -- Apply `u⁻¹` to `(ltTateSmul u t).seq (n - m) = 0`
    have hinv := congrArg (fun x => evalSeries (wittFqEmb f).toRingHom
      (ltEndo (WittFq f) p (p ^ f.val) (u⁻¹ : (WittFq f)ˣ)) x) hzero_sub
    have hLHS : evalSeries (wittFqEmb f).toRingHom
        (ltEndo (WittFq f) p (p ^ f.val) (u⁻¹ : (WittFq f)ˣ))
        ((ltTateSmul (π := (p : WittFq f)) f.pos (wittFqEmb f).toRingHom
          (norm_wittFqEmb_le_one f) (wittFqEmb_p f) (u : WittFq f) t).seq (n - m)) =
        t.seq (n - m) := by
      have hmul := ltTateSmul_mul (π := (p : WittFq f)) f.pos (wittFqEmb f).toRingHom
        (norm_wittFqEmb_le_one f) (wittFqEmb_p f) (u⁻¹ : (WittFq f)ˣ) (u : WittFq f) t
      rw [Units.inv_mul, ltTateSmul_one] at hmul
      exact congrArg (fun s : LTTateModule p f.val => s.seq (n - m)) hmul.symm
    have hRHS : evalSeries (wittFqEmb f).toRingHom
        (ltEndo (WittFq f) p (p ^ f.val) (u⁻¹ : (WittFq f)ˣ)) 0 = 0 := by
      rw [evalSeries, tsum_eq_single 0]
      · simp [PowerSeries.coeff_zero_eq_constantCoeff, ltEndo_constantCoeff]
      · intro k hk; simp [zero_pow hk]
    rw [hLHS, hRHS] at hinv
    exact t.seq_ne_zero f.pos ht1 (by omega : 1 ≤ n - m) hinv
  -- Part 1: Injectivity
  have hinj : Function.Injective (fun a : WittFq f =>
      ltTateSmul (π := (p : WittFq f)) f.pos (wittFqEmb f).toRingHom
        (norm_wittFqEmb_le_one f) (wittFqEmb_p f) a t) := by
    intro a b hab
    have hdvd : ∀ n : ℕ, (p : WittFq f) ^ n ∣ a - b := fun n =>
      hlevel_inj n a b (congrArg (fun s : LTTateModule p f.val => s.seq n) hab)
    apply sub_eq_zero.mp
    apply WittVector.ext; intro n
    have htr := (wittFq_p_pow_dvd_iff_truncate_eq_zero (a - b) (n + 1)).mp (hdvd (n + 1))
    have hc := congrArg (fun v : TruncatedWittVector p (n + 1) (flatFq f) =>
      v.coeff ⟨n, Nat.lt_succ_self n⟩) htr
    rw [WittVector.coeff_truncate, TruncatedWittVector.coeff_zero] at hc
    rw [hc, WittVector.zero_coeff]
  -- Part 2: Surjectivity via counting at each level `n`
  have hlevel_surj : ∀ (n : ℕ) (x : LTTorsion p f.val n),
      ∃ a : WittFq f, (ltTateSmul (π := (p : WittFq f)) f.pos (wittFqEmb f).toRingHom
        (norm_wittFqEmb_le_one f) (wittFqEmb_p f) a t).seq n = x.1 := by
    intro n
    let P : Polynomial ℂ_[p] := ltIter ℂ_[p] (p : ℂ_[p]) (p ^ f.val) n
    have hP_ne : P ≠ 0 := (ltIter_monic (p : ℂ_[p]) hq n).ne_zero
    -- Lift `TruncatedWittVector p n (flatFq f)` to `WittFq f`
    let lift : TruncatedWittVector p n (flatFq f) → WittFq f :=
      fun v => (WittVector.truncate_surjective (p := p) (n := n) (R := flatFq f) v).choose
    have hlift : ∀ v, WittVector.truncate n (lift v) = v :=
      fun v => (WittVector.truncate_surjective (p := p) (n := n) (R := flatFq f) v).choose_spec
    let φ : TruncatedWittVector p n (flatFq f) → ℂ_[p] := fun v =>
      (ltTateSmul (π := (p : WittFq f)) f.pos (wittFqEmb f).toRingHom
        (norm_wittFqEmb_le_one f) (wittFqEmb_p f) (lift v) t).seq n
    have hφ_inj : Function.Injective φ := by
      intro v₁ v₂ hv
      have hdvd : (p : WittFq f) ^ n ∣ lift v₁ - lift v₂ := hlevel_inj n (lift v₁) (lift v₂) hv
      have htr := (wittFq_p_pow_dvd_iff_truncate_eq_zero (lift v₁ - lift v₂) n).mp hdvd
      rw [map_sub, hlift, hlift, sub_eq_zero] at htr
      exact htr
    have hφ_root : ∀ v, φ v ∈ P.roots.toFinset := by
      intro v
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot]
      exact (ltTateSmul (π := (p : WittFq f)) f.pos (wittFqEmb f).toRingHom
        (norm_wittFqEmb_le_one f) (wittFqEmb_p f) (lift v) t).eval_ltIter_eq_zero n
    have hsub : Finset.image φ Finset.univ ⊆ P.roots.toFinset := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨v, _, rfl⟩
      exact hφ_root v
    have hcard_img : (Finset.image φ Finset.univ).card = (p ^ f.val) ^ n := by
      rw [Finset.card_image_of_injective _ hφ_inj, Finset.card_univ]
      have htr_card : Fintype.card (TruncatedWittVector p n (flatFq f)) =
          Fintype.card (flatFq f) ^ n := by
        let e : TruncatedWittVector p n (flatFq f) ≃ (Fin n → flatFq f) :=
          { toFun := fun v i => v.coeff i
            invFun := TruncatedWittVector.mk p
            left_inv := fun v => TruncatedWittVector.ext fun i => rfl
            right_inv := fun g => funext fun i => rfl }
        rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin]
      rw [htr_card, card_flatFq_eq f]
    have hcard_roots : P.roots.toFinset.card ≤ (p ^ f.val) ^ n := by
      calc P.roots.toFinset.card ≤ P.roots.card := Multiset.toFinset_card_le _
        _ ≤ P.natDegree := Polynomial.card_roots' P
        _ = (p ^ f.val) ^ n := ltIter_natDegree (p : ℂ_[p]) hq n
    have heq : Finset.image φ Finset.univ = P.roots.toFinset :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hcard_img]; exact hcard_roots)
    intro x
    have hx_mem : x.1 ∈ Finset.image φ Finset.univ := by
      rw [heq, Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot]
      exact x.2
    rcases Finset.mem_image.mp hx_mem with ⟨v, _, hv⟩
    exact ⟨lift v, hv⟩
  refine ⟨hinj, fun s => ?_⟩
  -- For each `n`, pick `a_n : WittFq f` matching `s.seq n`
  have hex : ∀ n : ℕ, ∃ a : WittFq f,
      (ltTateSmul (π := (p : WittFq f)) f.pos (wittFqEmb f).toRingHom
        (norm_wittFqEmb_le_one f) (wittFqEmb_p f) a t).seq n = s.seq n :=
    fun n => hlevel_surj n ⟨s.seq n, s.eval_ltIter_eq_zero n⟩
  choose a ha using hex
  -- Compatibility: `a (n + 1) ≡ a n (mod p^n)`
  have hcompat : ∀ n : ℕ, (p : WittFq f) ^ n ∣ a (n + 1) - a n := by
    intro n
    apply hlevel_inj n (a (n + 1)) (a n)
    have h1 := (ltTateSmul (π := (p : WittFq f)) f.pos (wittFqEmb f).toRingHom
      (norm_wittFqEmb_le_one f) (wittFqEmb_p f) (a (n + 1)) t).seq_compat n
    rw [ha (n + 1), s.seq_compat n] at h1
    rw [ha n, ← h1]
  -- Assemble `aLim : WittFq f` from `(a (n + 1)).coeff n`
  let aLim : WittFq f := WittVector.mk p (fun n => (a (n + 1)).coeff n)
  have hLim_tr : ∀ n : ℕ, WittVector.truncate n aLim = WittVector.truncate n (a n) := by
    intro n
    apply TruncatedWittVector.ext; rintro ⟨i, hi⟩
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate]
    change (a (i + 1)).coeff i = (a n).coeff i
    have hle : i + 1 ≤ n := hi
    suffices ∀ k : ℕ, i + 1 ≤ k → (a (i + 1)).coeff i = (a k).coeff i from this n hle
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases h : i + 1 = k + 1
      · rw [h]
      · have htr := (wittFq_p_pow_dvd_iff_truncate_eq_zero (a (k + 1) - a k) k).mp (hcompat k)
        have htr' : WittVector.truncate k (a (k + 1)) = WittVector.truncate k (a k) :=
          sub_eq_zero.mp (by rwa [map_sub] at htr)
        have hc' := congrArg (fun v : TruncatedWittVector p k (flatFq f) =>
          v.coeff ⟨i, by omega⟩) htr'
        rw [WittVector.coeff_truncate, WittVector.coeff_truncate] at hc'
        exact (ih (by omega)).trans hc'.symm
  refine ⟨aLim, ?_⟩
  cases s with
  | mk seq h0 hsc =>
    simp only [ltTateSmul, LTTateModule.mk.injEq]
    funext n
    have hdvd : (p : WittFq f) ^ n ∣ aLim - a n := by
      rw [wittFq_p_pow_dvd_iff_truncate_eq_zero, map_sub, hLim_tr n, sub_self]
    have heq := ltTateSmul_seq_eq_of_sub_dvd (π := (p : WittFq f)) f.pos
      (wittFqEmb f).toRingHom (norm_wittFqEmb_le_one f) (wittFqEmb_p f) t hdvd
    exact heq.trans (ha n)

/-- The Lubin–Tate Galois character `χ_LT : Γ →* (WittFq f)ˣ` for any group `Γ` with `[OverGp Γ p]`
fixing `wittFqEmb f`. -/
def ltCharWitt {Γ : Type*} [Group Γ] [OverGp Γ p] (f : ℕ+)
    (hfix : ∀ (g : Γ) (r : WittFq f), toGp g • wittFqEmb f r = wittFqEmb f r)
    (t : LTTateModule p f.val) (ht1 : t.seq 1 ≠ 0) :
    Γ →* (WittFq f)ˣ :=
  ltChar (OverGp.toGp (Γ := Γ) (p := p)) (π := (p : WittFq f)) f.pos
    (wittFqEmb f).toRingHom (norm_wittFqEmb_le_one f) (wittFqEmb_p f) hfix t
    (ltTateSmul_bijective_wittFq f ht1)

end TateModuleGenerator

/-! ### Section 2: Lubin–Tate formal logarithm `ltLog` -/

section LubinTateLogarithm

variable {p : ℕ} [hp : ThePrime p]

/-- Recursive coefficients of the integral derivative `ltLog'(X) ∈ ℤ_[p]⟦X⟧` satisfying
`D(p X + X^q) * (1 + p^(f-1) X^(q-1)) = D(X)` and `D(0) = 1`. -/
private def ltLogDerivCoeff (p f : ℕ) [hp : ThePrime p] (_hf : 1 ≤ f) : ℕ → ℤ_[p] :=
  WellFounded.fix Nat.lt_wfRel.wf fun k rec =>
    match k with
    | 0 => 1
    | k' + 1 =>
      let u : ℤ_[p]ˣ := (LubinTateBase.isUnit_one_sub_pow (R := ℤ_[p]) (π := (p : ℤ_[p]))
        (q := p) (k' + 1) (by omega)).unit
      let Q : Polynomial ℤ_[p] :=
        1 + Polynomial.C ((p : ℤ_[p]) ^ (f - 1)) * Polynomial.X ^ (p ^ f - 1)
      let P : Polynomial ℤ_[p] :=
        ∑ m ∈ (Finset.range (k' + 1)).attach,
          Polynomial.C (rec m.1 (Finset.mem_range.mp m.2)) *
            (ltPoly ℤ_[p] (p : ℤ_[p]) (p ^ f)) ^ m.1
      (u⁻¹ : ℤ_[p]ˣ) * (P * Q).coeff (k' + 1)

private lemma ltLogDerivCoeff_zero (f : ℕ) (hf : 1 ≤ f) :
    ltLogDerivCoeff p f hf 0 = 1 := by
  rw [ltLogDerivCoeff, WellFounded.fix_eq]

private lemma ltLogDerivCoeff_succ (f : ℕ) (hf : 1 ≤ f) (k : ℕ) :
    (1 - (p : ℤ_[p]) ^ (k + 1)) * ltLogDerivCoeff p f hf (k + 1) =
      ((∑ m ∈ Finset.range (k + 1),
          Polynomial.C (ltLogDerivCoeff p f hf m) * (ltPoly ℤ_[p] (p : ℤ_[p]) (p ^ f)) ^ m) *
        (1 + Polynomial.C ((p : ℤ_[p]) ^ (f - 1)) * Polynomial.X ^ (p ^ f - 1))).coeff (k + 1) := by
  conv_lhs => rw [ltLogDerivCoeff, WellFounded.fix_eq]
  dsimp only
  set u : ℤ_[p]ˣ := (LubinTateBase.isUnit_one_sub_pow (R := ℤ_[p]) (π := (p : ℤ_[p]))
    (q := p) (k + 1) (by omega)).unit
  have hu : (u : ℤ_[p]) = 1 - (p : ℤ_[p]) ^ (k + 1) := IsUnit.unit_spec _
  rw [← hu, ← mul_assoc, Units.mul_inv, one_mul]
  congr 3
  exact Finset.sum_attach (Finset.range (k + 1)) fun m =>
    Polynomial.C (ltLogDerivCoeff p f hf m) * (ltPoly ℤ_[p] (p : ℤ_[p]) (p ^ f)) ^ m

/-- The integral formal derivative `ltLogDeriv p f hf ∈ ℤ_[p]⟦X⟧` of the Lubin–Tate logarithm. -/
def ltLogDeriv (p f : ℕ) [ThePrime p] (hf : 1 ≤ f) : PowerSeries ℤ_[p] :=
  PowerSeries.mk (ltLogDerivCoeff p f hf)

@[simp]
lemma ltLogDeriv_coeff (f : ℕ) (hf : 1 ≤ f) (n : ℕ) :
    (ltLogDeriv p f hf).coeff n = ltLogDerivCoeff p f hf n :=
  PowerSeries.coeff_mk n _

@[simp]
lemma ltLogDeriv_constantCoeff (f : ℕ) (hf : 1 ≤ f) :
    (ltLogDeriv p f hf).constantCoeff = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, ltLogDeriv_coeff, ltLogDerivCoeff_zero]

/-- Helper: lowest-degree coefficient of `ltPoly^m` at degree `k ≤ m`. -/
private lemma coeff_ltPoly_pow_of_le {R : Type*} [CommRing R] (π : R) {q : ℕ} (hq : 2 ≤ q)
    (m k : ℕ) (hkm : k ≤ m) :
    ((ltPoly R π q) ^ m).coeff k = if k = m then π ^ m else 0 := by
  rw [ltPoly, add_pow, Polynomial.finsetSum_coeff]
  by_cases hkeq : k = m
  · subst hkeq
    rw [ite_eq_left rfl, Finset.sum_eq_single k]
    · simp [mul_pow, ← map_pow, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    · intro j hj hjk
      rw [Finset.mem_range] at hj
      have hterm : (Polynomial.C π * Polynomial.X) ^ j * (Polynomial.X ^ q) ^ (k - j) *
          ((k.choose j : ℕ) : Polynomial R) =
          Polynomial.C (π ^ j * (k.choose j : R)) * Polynomial.X ^ (j + q * (k - j)) := by
        rw [mul_pow, ← map_pow, map_mul, ← pow_mul, ← Polynomial.C_eq_natCast, pow_add]
        ring
      rw [hterm, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right, mul_zero]
      have : 2 * (k - j) ≤ q * (k - j) := Nat.mul_le_mul_right (k - j) hq
      omega
    · intro hkmem; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) hkmem
  · rw [ite_eq_right hkeq]
    apply Finset.sum_eq_zero
    intro j hj
    rw [Finset.mem_range] at hj
    have hterm : (Polynomial.C π * Polynomial.X) ^ j * (Polynomial.X ^ q) ^ (m - j) *
        ((m.choose j : ℕ) : Polynomial R) =
        Polynomial.C (π ^ j * (m.choose j : R)) * Polynomial.X ^ (j + q * (m - j)) := by
      rw [mul_pow, ← map_pow, map_mul, ← pow_mul, ← Polynomial.C_eq_natCast, pow_add]
      ring
    rw [hterm, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right, mul_zero]
    have : 2 * (m - j) ≤ q * (m - j) := Nat.mul_le_mul_right (m - j) hq
    omega

/-- Functional equation for `ltLogDeriv`:
`ltLogDeriv(p X + X^q) * (1 + p^(f-1) X^(q-1)) = ltLogDeriv(X)`. -/
theorem ltLogDeriv_subst_mul (f : ℕ) (hf : 1 ≤ f) :
    (ltLogDeriv p f hf).subst (ltSeries ℤ_[p] (p : ℤ_[p]) (p ^ f)) *
      (1 + PowerSeries.C ((p : ℤ_[p]) ^ (f - 1)) * PowerSeries.X ^ (p ^ f - 1)) =
      ltLogDeriv p f hf := by
  have hq : 2 ≤ p ^ f := two_le_prime_pow hf
  have hsub : PowerSeries.HasSubst (ltSeries ℤ_[p] (p : ℤ_[p]) (p ^ f)) :=
    ltSeries_hasSubst (by omega)
  let Qp : Polynomial ℤ_[p] :=
    1 + Polynomial.C ((p : ℤ_[p]) ^ (f - 1)) * Polynomial.X ^ (p ^ f - 1)
  have hQp_coe : (Qp : PowerSeries ℤ_[p]) =
      1 + PowerSeries.C ((p : ℤ_[p]) ^ (f - 1)) * PowerSeries.X ^ (p ^ f - 1) := by
    simp only [Qp, Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_mul,
      Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X]
  rw [← hQp_coe]
  apply PowerSeries.ext
  intro k
  rw [PowerSeries.coeff_mul, ltLogDeriv_coeff]
  -- Compute coeff n of `ltLogDeriv.subst (ltSeries)` as a polynomial coeff for `n ≤ k`
  have hsubst_coeff : ∀ n : ℕ, n ≤ k →
      PowerSeries.coeff n ((ltLogDeriv p f hf).subst (ltSeries ℤ_[p] (p : ℤ_[p]) (p ^ f))) =
        (∑ m ∈ Finset.range (k + 1),
          Polynomial.C (ltLogDerivCoeff p f hf m) * (ltPoly ℤ_[p] (p : ℤ_[p]) (p ^ f)) ^ m).coeff n := by
    intro n hnk
    rw [PowerSeries.coeff_subst' hsub, Polynomial.finsetSum_coeff]
    rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (k + 1))]
    · refine Finset.sum_congr rfl fun m _ => ?_
      rw [ltLogDeriv_coeff, ltSeries_eq_ltPoly, ← Polynomial.coe_pow, Polynomial.coeff_coe,
        Polynomial.coeff_C_mul, smul_eq_mul]
    · intro m hm
      rw [Function.mem_support, ne_eq] at hm
      rw [Finset.coe_range, Set.mem_Iio]
      by_contra hge
      have hord : (m : ENat) ≤ PowerSeries.order ((ltSeries ℤ_[p] (p : ℤ_[p]) (p ^ f)) ^ m) :=
        PowerSeries.le_order_pow_of_constantCoeff_eq_zero m (ltSeries_constantCoeff (by omega))
      have hc0 : PowerSeries.coeff n ((ltSeries ℤ_[p] (p : ℤ_[p]) (p ^ f)) ^ m) = 0 :=
        PowerSeries.coeff_of_lt_order _ (lt_of_lt_of_le (Nat.cast_lt.mpr (by omega)) hord)
      exact hm (by simp [hc0])
  have hprod_eq : (∑ a ∈ Finset.HasAntidiagonal.antidiagonal k,
      PowerSeries.coeff a.1 ((ltLogDeriv p f hf).subst (ltSeries ℤ_[p] (p : ℤ_[p]) (p ^ f))) *
        PowerSeries.coeff a.2 (Qp : PowerSeries ℤ_[p])) =
      ((∑ m ∈ Finset.range (k + 1),
        Polynomial.C (ltLogDerivCoeff p f hf m) * (ltPoly ℤ_[p] (p : ℤ_[p]) (p ^ f)) ^ m) *
          Qp).coeff k := by
    rw [Polynomial.coeff_mul]
    refine Finset.sum_congr rfl fun a ha => ?_
    have ha1 : a.1 ≤ k := (Finset.HasAntidiagonal.mem_antidiagonal.mp ha) ▸ Nat.le_add_right a.1 a.2
    rw [hsubst_coeff a.1 ha1, Polynomial.coeff_coe]
  rw [hprod_eq]
  cases k with
  | zero =>
    simp [Qp, ltLogDerivCoeff_zero, Polynomial.coeff_zero_eq_eval_zero, zero_pow (by omega : p ^ f - 1 ≠ 0)]
  | succ k' =>
    rw [Finset.sum_range_succ, add_mul, Polynomial.coeff_add]
    have hlast : (Polynomial.C (ltLogDerivCoeff p f hf (k' + 1)) *
        (ltPoly ℤ_[p] (p : ℤ_[p]) (p ^ f)) ^ (k' + 1) * Qp).coeff (k' + 1) =
        (p : ℤ_[p]) ^ (k' + 1) * ltLogDerivCoeff p f hf (k' + 1) := by
      rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_mul]
      rw [Finset.sum_eq_single (k' + 1, 0)]
      · rw [coeff_ltPoly_pow_of_le (p : ℤ_[p]) hq (k' + 1) (k' + 1) le_rfl, ite_eq_left rfl]
        have hQp0 : Qp.coeff 0 = 1 := by
          simp [Qp, Polynomial.coeff_zero_eq_eval_zero, zero_pow (by omega : p ^ f - 1 ≠ 0)]
        rw [hQp0, mul_one, mul_comm]
      · intro a ha hne
        have hadd : a.1 + a.2 = k' + 1 := Finset.HasAntidiagonal.mem_antidiagonal.mp ha
        have ha1 : a.1 < k' + 1 := by
          by_contra hge
          have heq1 : a.1 = k' + 1 := by omega
          have heq2 : a.2 = 0 := by omega
          exact hne (Prod.ext heq1 heq2)
        rw [coeff_ltPoly_pow_of_le (p : ℤ_[p]) hq (k' + 1) a.1 ha1.le, ite_eq_right ha1.ne, zero_mul]
      · intro hmem
        exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (add_zero (k' + 1))) hmem
    rw [hlast, ← ltLogDerivCoeff_succ f hf k']
    ring

/-- The Lubin–Tate formal logarithm `ltLog p f hf ∈ ℚ_[p]⟦X⟧`, defined by
`ltLog.coeff 0 = 0` and `ltLog.coeff (n + 1) = (ltLogDeriv.coeff n : ℚ_[p]) / (n + 1)`. -/
def ltLog (p f : ℕ) [ThePrime p] (hf : 1 ≤ f) : PowerSeries ℚ_[p] :=
  PowerSeries.mk fun n =>
    match n with
    | 0 => 0
    | k + 1 => ((ltLogDeriv p f hf).coeff k : ℚ_[p]) / ((k + 1 : ℕ) : ℚ_[p])

@[simp]
lemma ltLog_constantCoeff (f : ℕ) (hf : 1 ≤ f) : (ltLog p f hf).constantCoeff = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, ltLog, PowerSeries.coeff_mk]

@[simp]
lemma ltLog_coeff_succ (f : ℕ) (hf : 1 ≤ f) (k : ℕ) :
    (ltLog p f hf).coeff (k + 1) =
      ((ltLogDeriv p f hf).coeff k : ℚ_[p]) / ((k + 1 : ℕ) : ℚ_[p]) := by
  rw [ltLog, PowerSeries.coeff_mk]

@[simp]
lemma ltLog_coeff_one (f : ℕ) (hf : 1 ≤ f) : (ltLog p f hf).coeff 1 = 1 := by
  rw [ltLog_coeff_succ, PowerSeries.coeff_zero_eq_constantCoeff, ltLogDeriv_constantCoeff]
  simp

lemma derivative_ltLog (f : ℕ) (hf : 1 ≤ f) :
    PowerSeries.derivative (ltLog p f hf) =
      (ltLogDeriv p f hf).map (algebraMap ℤ_[p] ℚ_[p]) := by
  apply PowerSeries.ext; intro n
  rw [PowerSeries.coeff_derivative, ltLog_coeff_succ, PowerSeries.coeff_map]
  have hne : ((n + 1 : ℕ) : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  push_cast
  rw [div_mul_cancel₀ _ (by exact_mod_cast hne)]
  rfl

/-- **Functional equation of the Lubin–Tate formal logarithm**:
`ltLog(p X + X^q) = p * ltLog(X)` in `ℚ_[p]⟦X⟧`. -/
theorem ltLog_subst_ltSeries (f : ℕ) (hf : 1 ≤ f) :
    (ltLog p f hf).subst (ltSeries ℚ_[p] (p : ℚ_[p]) (p ^ f)) =
      (p : ℚ_[p]) • ltLog p f hf := by
  have hq : 2 ≤ p ^ f := two_le_prime_pow hf
  have hsubQ : PowerSeries.HasSubst (ltSeries ℚ_[p] (p : ℚ_[p]) (p ^ f)) :=
    ltSeries_hasSubst (by omega)
  have hsubZ : PowerSeries.HasSubst (ltSeries ℤ_[p] (p : ℤ_[p]) (p ^ f)) :=
    ltSeries_hasSubst (by omega)
  -- Compare derivatives of both sides
  have hderiv : PowerSeries.derivative ((ltLog p f hf).subst (ltSeries ℚ_[p] (p : ℚ_[p]) (p ^ f))) =
      PowerSeries.derivative ((p : ℚ_[p]) • ltLog p f hf) := by
    rw [PowerSeries.derivative_subst hsubQ, derivative_ltLog,
      PowerSeries.derivative.map_smul, derivative_ltLog]
    have hlt_deriv : PowerSeries.derivative (ltSeries ℚ_[p] (p : ℚ_[p]) (p ^ f)) =
        (p : ℚ_[p]) • (1 + PowerSeries.C ((p : ℚ_[p]) ^ (f - 1)) * PowerSeries.X ^ (p ^ f - 1)) := by
      rw [ltSeries, map_add, ← PowerSeries.smul_eq_C_mul, PowerSeries.derivative.map_smul,
        PowerSeries.derivative_X, PowerSeries.derivative_pow]
      have hpf : ((p ^ f : ℕ) : ℚ_[p]) = (p : ℚ_[p]) * (p : ℚ_[p]) ^ (f - 1) := by
        rw [Nat.cast_pow, ← pow_succ', Nat.sub_add_cancel hf]
      rw [PowerSeries.derivative_X, mul_one, PowerSeries.smul_eq_C_mul, PowerSeries.smul_eq_C_mul,
        mul_add, mul_one, ← mul_assoc, ← map_mul, ← hpf, map_natCast, map_natCast]
    rw [hlt_deriv, mul_smul_comm]
    congr 1
    have hmap := congrArg (PowerSeries.map (algebraMap ℤ_[p] ℚ_[p])) (ltLogDeriv_subst_mul f hf)
    have hmap_lt : (ltSeries ℤ_[p] (p : ℤ_[p]) (p ^ f)).map (algebraMap ℤ_[p] ℚ_[p]) =
        ltSeries ℚ_[p] (p : ℚ_[p]) (p ^ f) := by
      simp [ltSeries, PowerSeries.map_X]
    have hmap_subst : PowerSeries.map (algebraMap ℤ_[p] ℚ_[p])
        ((ltLogDeriv p f hf).subst (ltSeries ℤ_[p] (p : ℤ_[p]) (p ^ f))) =
        ((ltLogDeriv p f hf).map (algebraMap ℤ_[p] ℚ_[p])).subst
          (ltSeries ℚ_[p] (p : ℚ_[p]) (p ^ f)) := by
      rw [← hmap_lt]
      exact PowerSeries.map_subst hsubZ (h := algebraMap ℤ_[p] ℚ_[p]) (ltLogDeriv p f hf)
    rw [map_mul, hmap_subst] at hmap
    simpa [PowerSeries.map_C, PowerSeries.map_X] using hmap
  apply PowerSeries.ext; intro n
  cases n with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    have h0 : PowerSeries.constantCoeff ((ltLog p f hf).subst (ltSeries ℚ_[p] (p : ℚ_[p]) (p ^ f))) = 0 :=
      MvPowerSeries.constantCoeff_subst_eq_zero hsubQ.const
        (fun _ => ltSeries_constantCoeff (by omega)) (ltLog_constantCoeff f hf)
    rw [h0, PowerSeries.smul_eq_C_mul, map_mul, ltLog_constantCoeff, mul_zero]
  | succ k =>
    have hc := congrArg (PowerSeries.coeff k) hderiv
    rw [PowerSeries.coeff_derivative, PowerSeries.coeff_derivative] at hc
    have hne : ((k : ℚ_[p]) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    exact mul_right_cancel₀ hne hc

/-- Integrality bound: `‖(ltLog p f hf).coeff (k + 1)‖ ≤ ‖((k + 1 : ℕ) : ℚ_[p])‖⁻¹`. -/
lemma norm_ltLog_coeff_le (f : ℕ) (hf : 1 ≤ f) (k : ℕ) :
    ‖(ltLog p f hf).coeff (k + 1)‖ ≤ ‖((k + 1 : ℕ) : ℚ_[p])‖⁻¹ := by
  rw [ltLog_coeff_succ, norm_div]
  have hd : ‖((ltLogDeriv p f hf).coeff k : ℚ_[p])‖ ≤ 1 :=
    ((ltLogDeriv p f hf).coeff k).2
  have hpos : 0 < ‖((k + 1 : ℕ) : ℚ_[p])‖ :=
    norm_pos_iff.mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k))
  rw [div_eq_mul_inv]
  calc ‖((ltLogDeriv p f hf).coeff k : ℚ_[p])‖ * ‖((k + 1 : ℕ) : ℚ_[p])‖⁻¹
      ≤ 1 * ‖((k + 1 : ℕ) : ℚ_[p])‖⁻¹ :=
        mul_le_mul_of_nonneg_right hd (inv_nonneg.mpr hpos.le)
    _ = ‖((k + 1 : ℕ) : ℚ_[p])‖⁻¹ := one_mul _

/-- Analytic convergence of `ltLog` on the open unit ball `‖x‖ < 1` in `ℂ_[p]`. -/
lemma summable_norm_eval_ltLog (f : ℕ) (hf : 1 ≤ f) {x : ℂ_[p]} (hx : ‖x‖ < 1) :
    Summable (fun n : ℕ => ‖algebraMap ℚ_[p] ℂ_[p] ((ltLog p f hf).coeff n) * x ^ n‖) := by
  -- Use `‖(n : ℚ_[p])‖⁻¹ ≤ n` (since `n ≠ 0` and `p ^ v_p(n) ≤ n`, so `‖n‖ ≥ 1 / n`)
  have hbound : ∀ n : ℕ, ‖algebraMap ℚ_[p] ℂ_[p] ((ltLog p f hf).coeff n) * x ^ n‖ ≤
      (n : ℝ) * ‖x‖ ^ n := by
    intro n
    cases n with
    | zero =>
      simp [PowerSeries.coeff_zero_eq_constantCoeff]
    | succ k =>
      rw [norm_mul, norm_pow, norm_algebraMap' ℂ_[p]]
      have h1 := norm_ltLog_coeff_le (p := p) f hf k
      -- `‖((k + 1 : ℕ) : ℚ_[p])‖⁻¹ ≤ k + 1`
      have hinv_le : ‖((k + 1 : ℕ) : ℚ_[p])‖⁻¹ ≤ ((k + 1 : ℕ) : ℝ) := by
        have hpos : 0 < ‖((k + 1 : ℕ) : ℚ_[p])‖ :=
          norm_pos_iff.mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k))
        rw [inv_le_iff_one_le_mul₀' hpos]
        have hpadic : ‖((k + 1 : ℕ) : ℚ_[p])‖ = (p : ℝ) ^ (-(padicValNat p (k + 1) : ℤ)) :=
          Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)) |>.trans (by
            congr 2; exact Padic.valuation_natCast (k + 1))
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.pos
        rw [hpadic, zpow_neg, zpow_natCast, inv_mul_eq_div, one_le_div (pow_pos hp_pos _)]
        have hdvd : p ^ padicValNat p (k + 1) ∣ k + 1 := pow_padicValNat_dvd
        have hle : p ^ padicValNat p (k + 1) ≤ k + 1 := Nat.le_of_dvd (Nat.succ_pos k) hdvd
        exact_mod_cast hle
      calc ‖(ltLog p f hf).coeff (k + 1)‖ * ‖x‖ ^ (k + 1)
          ≤ ‖((k + 1 : ℕ) : ℚ_[p])‖⁻¹ * ‖x‖ ^ (k + 1) :=
            mul_le_mul_of_nonneg_right h1 (pow_nonneg (norm_nonneg x) _)
        _ ≤ ((k + 1 : ℕ) : ℝ) * ‖x‖ ^ (k + 1) :=
            mul_le_mul_of_nonneg_right hinv_le (pow_nonneg (norm_nonneg x) _)
  -- `(n : ℝ) * ‖x‖ ^ n` is summable for `‖x‖ < 1`
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbound ?_
  have hmul : Summable (fun n : ℕ => ((n : ℝ) * ‖x‖ ^ n)) := by
    have h := summable_pow_mul_geometric_of_norm_lt_one (k := 1) (r := ‖x‖)
      (by rwa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg x)])
    simpa using h
  exact hmul

end LubinTateLogarithm

/-! ### Section 3: Tilt `tiltOfTate`, Coleman lift `colemanLift ∈ Ainf`, and Galois congruence mod `y_t²` -/

section ColemanLift

variable {p : ℕ} [hp : ThePrime p]

/-- Key congruence for `f(X) = p X + X^(p^f)`: if `p ∈ I` and `a - b ∈ I^k` (`k ≥ 1`),
then `f(a) - f(b) ∈ I^(k + 1)`. -/
lemma ltPoly_sub_mem_pow {R : Type*} [CommRing R] {I : Ideal R} (hpI : (p : R) ∈ I)
    {f : ℕ} (hf : 1 ≤ f) {k : ℕ} (hk : 1 ≤ k) {a b : R} (hab : a - b ∈ I ^ k) :
    (ltPoly R (p : R) (p ^ f)).eval a - (ltPoly R (p : R) (p ^ f)).eval b ∈ I ^ (k + 1) := by
  have hq : 2 ≤ p ^ f := two_le_prime_pow hf
  rw [ltPoly_eval, ltPoly_eval]
  set δ : R := a - b with hδ
  have ha : a = b + δ := eq_add_of_sub_eq' hδ.symm
  have hdiff : ((p : R) * a + a ^ (p ^ f)) - ((p : R) * b + b ^ (p ^ f)) =
      (p : R) * δ + ((b + δ) ^ (p ^ f) - b ^ (p ^ f)) := by
    rw [ha]; ring
  rw [hdiff]
  refine Ideal.add_mem _ ?_ ?_
  · rw [pow_succ']
    exact Ideal.mul_mem_mul hpI hab
  · -- Expand `(b + δ)^q - b^q = ∑_{j=1}^q C(q, j) b^(q-j) δ^j`
    rw [add_comm b δ, add_pow]
    have hsplit : (∑ m ∈ Finset.range (p ^ f + 1), δ ^ m * b ^ (p ^ f - m) * ((p ^ f).choose m : R)) -
        b ^ (p ^ f) =
        ∑ m ∈ (Finset.range (p ^ f + 1)).erase 0,
          δ ^ m * b ^ (p ^ f - m) * ((p ^ f).choose m : R) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (Nat.succ_pos _))]
      simp
    rw [hsplit]
    refine Ideal.sum_mem _ fun m hm => ?_
    rw [Finset.mem_erase, Finset.mem_range] at hm
    rcases Nat.eq_or_lt_of_le (Nat.one_le_iff_ne_zero.mpr hm.1) with rfl | hm2
    · -- `m = 1`: `C(p^f, 1) = p^f = p * p^(f-1) ∈ I`, so `δ * b^(q-1) * p^f ∈ I^(k+1)`
      simp only [pow_one, Nat.choose_one_right, Nat.cast_pow]
      have hpf : (p : R) ^ f ∈ I := by
        rw [← Nat.sub_add_cancel hf, pow_succ']
        exact Ideal.mul_mem_right _ I hpI
      have hterm : δ * b ^ (p ^ f - 1) * (p : R) ^ f = (p : R) ^ f * δ * b ^ (p ^ f - 1) := by ring
      rw [hterm]
      exact Ideal.mul_mem_right _ _ (by rw [pow_succ']; exact Ideal.mul_mem_mul hpf hab)
    · -- `m ≥ 2`: `δ^m ∈ I^(k*m) ⊆ I^(k+1)`
      have hdm : δ ^ m ∈ I ^ (k * m) := by
        rw [pow_mul]
        exact Ideal.pow_mem_pow hab m
      have hle : k + 1 ≤ k * m := by nlinarith
      have hsub : I ^ (k * m) ≤ I ^ (k + 1) := Ideal.pow_le_pow_right hle
      exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ (hsub hdm))

/-- Iterated congruence for `ltIter`: if `p ∈ I` and `a - b ∈ I^k` (`k ≥ 1`), then
`f^[n](a) - f^[n](b) ∈ I^(k + n)`. -/
lemma ltIter_sub_mem_pow {R : Type*} [CommRing R] {I : Ideal R} (hpI : (p : R) ∈ I)
    {f : ℕ} (hf : 1 ≤ f) {k : ℕ} (hk : 1 ≤ k) (n : ℕ) {a b : R} (hab : a - b ∈ I ^ k) :
    (ltIter R (p : R) (p ^ f) n).eval a - (ltIter R (p : R) (p ^ f) n).eval b ∈ I ^ (k + n) := by
  induction n generalizing a b k with
  | zero => simpa [ltIter_zero] using hab
  | succ n ih =>
    rw [ltIter_eval_succ, ltIter_eval_succ]
    have h1 := ltPoly_sub_mem_pow hpI hf hk hab
    rw [ltPoly_eval, ltPoly_eval] at h1
    have h2 := ih (k := k + 1) (by omega) h1
    rwa [show k + 1 + n = k + (n + 1) by omega] at h2

/-! ### Tilt `tiltOfTate f t ∈ OFlat` of a Lubin–Tate Tate module element -/

/-- Each entry `t.seq n` of `t : LTTateModule p f` lies in `OC = valRingCp p`. -/
def LTTateModule.seqOC {f : ℕ} (hf : 1 ≤ f) (t : LTTateModule p f) (n : ℕ) : OC :=
  ⟨t.seq n, mem_valRingCp.mpr (t.norm_seq_lt_one hf n).le⟩

/-- Reduction of `t.seq n` modulo `p` in `ModP OC p`. -/
def LTTateModule.seqMod {f : ℕ} (hf : 1 ≤ f) (t : LTTateModule p f) (n : ℕ) : ModP OC p :=
  Ideal.Quotient.mk (Ideal.span {(p : OC)}) (t.seqOC hf n)

lemma LTTateModule.seqMod_pow {f : ℕ} (hf : 1 ≤ f) (t : LTTateModule p f) (n : ℕ) :
    (t.seqMod hf (n + 1)) ^ (p ^ f) = t.seqMod hf n := by
  rw [seqMod, seqMod, ← map_pow, Ideal.Quotient.eq]
  have hcompat : (t.seqOC hf (n + 1)) ^ (p ^ f) - t.seqOC hf n =
      -(p : OC) * t.seqOC hf (n + 1) := by
    apply Subtype.ext
    change t.seq (n + 1) ^ (p ^ f) - t.seq n = -(p : ℂ_[p]) * t.seq (n + 1)
    linear_combination t.seq_compat n
  rw [hcompat, neg_mul]
  exact Submodule.neg_mem _ (Ideal.mul_mem_right _ _ (Ideal.subset_span rfl))

/-- The tilt `x_t ∈ OFlat = Perfection (ModP OC p) p` of `t : LTTateModule p f.val`,
characterized by `PreTilt.coeff (f * n) (tiltOfTate f t) = t.seq n mod p`. -/
def tiltOfTate (f : ℕ+) (t : LTTateModule p f.val) : OFlat :=
  ⟨fun m => (t.seqMod f.pos (m / f.val + 1)) ^ (p ^ (f.val - m % f.val)), fun m => by
    dsimp only
    have hfpos : 0 < f.val := f.pos
    have hmod : m % f.val < f.val := Nat.mod_lt m hfpos
    have hdm : f.val * (m / f.val) + m % f.val = m := Nat.div_add_mod m f.val
    by_cases hlast : m % f.val + 1 = f.val
    · have h1 : m + 1 = f.val * (m / f.val + 1) := by
        rw [mul_add, mul_one]; omega
      have hdiv : (m + 1) / f.val = m / f.val + 1 := by
        rw [h1, Nat.mul_div_right _ hfpos]
      have hrem : (m + 1) % f.val = 0 := by
        rw [h1, Nat.mul_mod_right]
      rw [hdiv, hrem, Nat.sub_zero, t.seqMod_pow f.pos, show f.val - m % f.val = 1 by omega, pow_one]
    · have h1 : m + 1 = f.val * (m / f.val) + (m % f.val + 1) := by omega
      have hlt : m % f.val + 1 < f.val := by omega
      have hdiv : (m + 1) / f.val = m / f.val := by
        rw [h1, Nat.mul_add_div hfpos, Nat.div_eq_of_lt hlt, add_zero]
      have hrem : (m + 1) % f.val = m % f.val + 1 := by
        rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
      rw [hdiv, hrem, ← pow_mul, ← pow_succ, show f.val - (m % f.val + 1) + 1 = f.val - m % f.val by omega]⟩

lemma tiltOfTate_coeff_mul (f : ℕ+) (t : LTTateModule p f.val) (n : ℕ) :
    PreTilt.coeff (f.val * n) (tiltOfTate f t) = t.seqMod f.pos n := by
  change (t.seqMod f.pos (f.val * n / f.val + 1)) ^ (p ^ (f.val - f.val * n % f.val)) =
    t.seqMod f.pos n
  rw [Nat.mul_div_right _ f.pos, Nat.mul_mod_right, Nat.sub_zero, t.seqMod_pow f.pos]

lemma tiltOfTate_ne_zero (f : ℕ+) {t : LTTateModule p f.val} (ht1 : t.seq 1 ≠ 0) :
    tiltOfTate f t ≠ 0 := by
  have hq : 2 ≤ p ^ f.val := two_le_prime_pow f.pos
  -- `‖t.seq 2‖ > ‖p‖` because `‖t.seq 2‖^(p^f) = ‖t.seq 1‖ ≥ ‖p‖` and `‖t.seq 2‖ < 1`
  have hgt : ‖(p : ℂ_[p])‖ < ‖t.seq 2‖ := by
    have h1 : ‖(p : ℂ_[p])‖ ≤ ‖t.seq 1‖ := t.norm_p_le_norm_seq f.pos ht1 1 le_rfl
    have h2 : ‖t.seq 2‖ < 1 := t.norm_seq_lt_one f.pos 2
    have hpx : ‖(p : ℂ_[p]) * t.seq 2‖ < ‖t.seq 1‖ := by
      rw [norm_mul]
      calc ‖(p : ℂ_[p])‖ * ‖t.seq 2‖ < ‖(p : ℂ_[p])‖ * 1 :=
            mul_lt_mul_of_pos_left h2 (norm_p_pos (p := p))
        _ = ‖(p : ℂ_[p])‖ := mul_one _
        _ ≤ ‖t.seq 1‖ := h1
    have hpow_eq : t.seq 2 ^ (p ^ f.val) = t.seq 1 - (p : ℂ_[p]) * t.seq 2 :=
      eq_sub_of_add_eq' (t.seq_compat 1)
    have hne : ‖t.seq 1‖ ≠ ‖-((p : ℂ_[p]) * t.seq 2)‖ := by rw [norm_neg]; exact hpx.ne'
    have hultra : ‖t.seq 2‖ ^ (p ^ f.val) = ‖t.seq 1‖ := by
      rw [← norm_pow, hpow_eq, sub_eq_add_neg,
        IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne, norm_neg, max_eq_left hpx.le]
    have h2_pos : 0 < ‖t.seq 2‖ := by
      by_contra h0
      have hz : ‖t.seq 2‖ = 0 := le_antisymm (not_lt.mp h0) (norm_nonneg _)
      rw [hz, zero_pow (by omega)] at hultra
      linarith [norm_p_pos (p := p)]
    have hpow_lt : ‖t.seq 2‖ ^ (p ^ f.val) < ‖t.seq 2‖ := by
      calc ‖t.seq 2‖ ^ (p ^ f.val) ≤ ‖t.seq 2‖ ^ 2 :=
            pow_le_pow_of_le_one (norm_nonneg _) h2.le hq
        _ = ‖t.seq 2‖ * ‖t.seq 2‖ := sq _
        _ < ‖t.seq 2‖ * 1 := mul_lt_mul_of_pos_left h2 h2_pos
        _ = ‖t.seq 2‖ := mul_one _
    linarith
  intro h0
  have hc := congrArg (PreTilt.coeff (f.val * 2)) h0
  rw [tiltOfTate_coeff_mul, map_zero, LTTateModule.seqMod, Ideal.Quotient.eq_zero_iff_mem,
    Ideal.mem_span_singleton] at hc
  rcases hc with ⟨c, hc⟩
  have hval := congrArg (fun x : OC => ‖(x : ℂ_[p])‖) hc
  dsimp only [LTTateModule.seqOC] at hval
  rw [Subring.coe_mul, norm_mul] at hval
  have hc_le : ‖(c : ℂ_[p])‖ ≤ 1 := mem_valRingCp.mp c.2
  have hle : ‖t.seq 2‖ ≤ ‖(p : ℂ_[p])‖ := by
    rw [hval]
    calc ‖((p : OC) : ℂ_[p])‖ * ‖(c : ℂ_[p])‖ ≤ ‖(p : ℂ_[p])‖ * 1 := by
          gcongr; simp
      _ = ‖(p : ℂ_[p])‖ := mul_one _
  linarith

/-! ### `p`-adic Coleman lift `colemanLift f t ∈ Ainf` -/

/-- The `n`-th Teichmüller approximation `z_n = [x_t^{1/q^n}] ∈ Ainf`. -/
def colemanTeich (f : ℕ+) (t : LTTateModule p f.val) (n : ℕ) : Ainf :=
  WittVector.teichmuller p ((frobeniusEquiv OFlat p).symm^[f.val * n] (tiltOfTate f t))

/-- The `n`-th polynomial approximation `w_n = f^[n]([x_t^{1/q^n}]) ∈ Ainf`. -/
def colemanApprox (f : ℕ+) (t : LTTateModule p f.val) (n : ℕ) : Ainf :=
  (ltIter Ainf (p : Ainf) (p ^ f.val) n).eval (colemanTeich f t n)

lemma colemanTeich_pow (f : ℕ+) (t : LTTateModule p f.val) (n : ℕ) :
    (colemanTeich f t (n + 1)) ^ (p ^ f.val) = colemanTeich f t n := by
  rw [colemanTeich, colemanTeich, ← map_pow]
  congr 1
  have hmul : f.val * (n + 1) = f.val + f.val * n := by ring
  rw [hmul, Function.iterate_add_apply]
  have hpow : ∀ (k : ℕ) (y : OFlat), ((frobeniusEquiv OFlat p).symm^[k] y) ^ (p ^ k) = y := by
    intro k
    induction k with
    | zero => intro y; simp
    | succ k ih =>
      intro y
      rw [Function.iterate_succ_apply, pow_succ, pow_mul]
      have h1 : ((frobeniusEquiv OFlat p).symm y) ^ p = y := by
        simp
      rw [ih, h1]
  exact hpow f.val _

lemma frobEnd_colemanTeich (f : ℕ+) (t : LTTateModule p f.val) (n : ℕ) :
    frobEnd^[f.val] (colemanTeich f t (n + 1)) = colemanTeich f t n := by
  rw [colemanTeich, Lift.iterate_frobEnd_teichmuller, ← colemanTeich, colemanTeich_pow]

lemma colemanApprox_succ_sub_mem (f : ℕ+) (t : LTTateModule p f.val) (n : ℕ) :
    colemanApprox f t (n + 1) - colemanApprox f t n ∈ Ideal.span {(p : Ainf)} ^ (n + 1) := by
  rw [colemanApprox, colemanApprox, ltIter_eval_succ, colemanTeich_pow]
  have h1 : ((p : Ainf) * colemanTeich f t (n + 1) + colemanTeich f t n) - colemanTeich f t n ∈
      Ideal.span {(p : Ainf)} ^ 1 := by
    rw [pow_one, add_sub_cancel_right]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
  have h2 := ltIter_sub_mem_pow (p := p) (R := Ainf) (I := Ideal.span {(p : Ainf)})
    (Ideal.subset_span rfl) f.pos le_rfl n h1
  rwa [add_comm 1 n] at h2

lemma colemanApprox_cauchy (f : ℕ+) (t : LTTateModule p f.val) :
    ∀ {m n : ℕ}, m ≤ n →
      colemanApprox f t m ≡ colemanApprox f t n
        [SMOD (Ideal.span {(p : Ainf)} ^ m • (⊤ : Submodule Ainf Ainf))] := by
  intro m n hmn
  rw [smul_eq_mul, Ideal.mul_top, SModEq.sub_mem]
  induction n with
  | zero =>
    have hm : m = 0 := by omega
    subst hm; simp
  | succ n ih =>
    by_cases h : m = n + 1
    · subst h; simp
    · have hle : m ≤ n := by omega
      have h1 : colemanApprox f t m - colemanApprox f t n ∈ Ideal.span {(p : Ainf)} ^ m := ih hle
      have h2 : colemanApprox f t n - colemanApprox f t (n + 1) ∈ Ideal.span {(p : Ainf)} ^ m := by
        rw [← neg_sub]
        exact Submodule.neg_mem _ (Ideal.pow_le_pow_right (by omega : m ≤ n + 1)
          (colemanApprox_succ_sub_mem f t n))
      have heq : colemanApprox f t m - colemanApprox f t (n + 1) =
          (colemanApprox f t m - colemanApprox f t n) +
            (colemanApprox f t n - colemanApprox f t (n + 1)) := by ring
      rw [heq]
      exact Ideal.add_mem _ h1 h2

/-- The `p`-adic Coleman lift `y_t = lim_{n → ∞} f^[n]([x_t^{1/q^n}]) ∈ Ainf`. -/
def colemanLift (f : ℕ+) (t : LTTateModule p f.val) : Ainf :=
  ((Ainf.isAdicComplete_span_singleton (Ainf.prime_p (p := p)).not_isUnit).toIsPrecomplete.prec
    (colemanApprox_cauchy f t)).choose

lemma colemanLift_sub_approx_mem (f : ℕ+) (t : LTTateModule p f.val) (n : ℕ) :
    colemanApprox f t n - colemanLift f t ∈ Ideal.span {(p : Ainf)} ^ n := by
  have h := ((Ainf.isAdicComplete_span_singleton
    (Ainf.prime_p (p := p)).not_isUnit).toIsPrecomplete.prec (colemanApprox_cauchy f t)).choose_spec n
  rwa [smul_eq_mul, Ideal.mul_top, SModEq.sub_mem] at h

lemma colemanLift_sub_approx_mem_succ (f : ℕ+) (t : LTTateModule p f.val) (n : ℕ) :
    colemanApprox f t n - colemanLift f t ∈ Ideal.span {(p : Ainf)} ^ (n + 1) := by
  have h1 := colemanLift_sub_approx_mem f t (n + 1)
  have h2 := colemanApprox_succ_sub_mem f t n
  have heq : colemanApprox f t n - colemanLift f t =
      (colemanApprox f t (n + 1) - colemanLift f t) -
        (colemanApprox f t (n + 1) - colemanApprox f t n) := by ring
  rw [heq]
  exact Ideal.sub_mem _ h1 h2

lemma p_pow_dvd_colemanLift_sub_approx (f : ℕ+) (t : LTTateModule p f.val) (n : ℕ) :
    (p : Ainf) ^ (n + 1) ∣ colemanApprox f t n - colemanLift f t := by
  simpa [Ideal.span_singleton_pow, Ideal.mem_span_singleton] using
    colemanLift_sub_approx_mem_succ f t n

/-- `colemanLift` reduces modulo `p` to `tiltOfTate f t`. -/
lemma colemanLift_constantCoeff (f : ℕ+) (t : LTTateModule p f.val) :
    WittVector.constantCoeff (colemanLift f t) = tiltOfTate f t := by
  have hdvd : (p : Ainf) ∣ colemanApprox f t 0 - colemanLift f t := by
    simpa using p_pow_dvd_colemanLift_sub_approx f t 0
  rw [Witt.p_dvd_iff, map_sub, sub_eq_zero] at hdvd
  rw [← hdvd, colemanApprox, ltIter_zero, Polynomial.eval_X, colemanTeich]
  simp

lemma not_p_dvd_colemanLift_sq (f : ℕ+) {t : LTTateModule p f.val} (ht1 : t.seq 1 ≠ 0) :
    ¬ (p : Ainf) ∣ (colemanLift f t) ^ 2 := by
  rw [Witt.p_dvd_iff, map_pow, colemanLift_constantCoeff]
  exact pow_ne_zero 2 (tiltOfTate_ne_zero f ht1)

omit hp in
/-- Helper: `RingHom` commutes with `ltIter.eval`. -/
private lemma map_eval_ltIter {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (q n : ℕ) (x : R) :
    φ ((ltIter R (p : R) q n).eval x) = (ltIter S (p : S) q n).eval (φ x) := by
  induction n generalizing x with
  | zero => simp [ltIter_zero]
  | succ n ih =>
    rw [ltIter_eval_succ, ltIter_eval_succ, ih]
    congr 1
    simp [map_add, map_mul, map_pow, map_natCast]

/-- Helper: `(frobEnd ^ r) x = frobEnd^[r] x` for any `x : Ainf`. -/
private lemma frobEnd_pow_apply (r : ℕ) (x : Ainf (p := p)) :
    (frobEnd (A := Ainf) ^ r) x = frobEnd^[r] x := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [pow_succ', RingHom.coe_mul, Function.comp_apply, ih, Function.iterate_succ_apply']

/-- **Frobenius law in `Ainf`**: `φ^f(y_t) = p * y_t + y_t^(p^f)`. -/
theorem frobEnd_colemanLift (f : ℕ+) (t : LTTateModule p f.val) :
    frobEnd^[f.val] (colemanLift f t) =
      (p : Ainf) * colemanLift f t + (colemanLift f t) ^ (p ^ f.val) := by
  have hhaus := (Ainf.isAdicComplete_span_singleton
    (Ainf.prime_p (p := p)).not_isUnit).toIsHausdorff
  apply sub_eq_zero.mp
  refine hhaus.haus _ fun n => ?_
  rw [smul_eq_mul, Ideal.mul_top, SModEq.sub_mem, sub_zero]
  have hfrob_approx : frobEnd^[f.val] (colemanApprox f t (n + 1)) =
      (ltPoly Ainf (p : Ainf) (p ^ f.val)).eval (colemanApprox f t n) := by
    rw [colemanApprox, colemanApprox]
    have hmap := map_eval_ltIter (p := p) (frobEnd (A := Ainf) ^ f.val) (p ^ f.val) (n + 1)
      (colemanTeich f t (n + 1))
    rw [frobEnd_pow_apply, frobEnd_pow_apply, frobEnd_colemanTeich] at hmap
    rw [hmap]
    have hcomm : ∀ (k : ℕ) (x : Ainf),
        (ltIter Ainf (p : Ainf) (p ^ f.val) (k + 1)).eval x =
          (ltPoly Ainf (p : Ainf) (p ^ f.val)).eval ((ltIter Ainf (p : Ainf) (p ^ f.val) k).eval x) := by
      intro k
      induction k with
      | zero => intro x; simp [ltIter_zero, ltIter_eval_succ, ltPoly_eval]
      | succ k ih =>
        intro x
        rw [ltIter_eval_succ, ih, ltIter_eval_succ]
    exact hcomm n (colemanTeich f t n)
  have h1 : frobEnd^[f.val] (colemanLift f t) - frobEnd^[f.val] (colemanApprox f t (n + 1)) ∈
      Ideal.span {(p : Ainf)} ^ n := by
    obtain ⟨c, hc⟩ := p_pow_dvd_colemanLift_sub_approx f t (n + 1)
    have hmap := congrArg (frobEnd (A := Ainf) ^ f.val) hc
    rw [map_sub, map_mul, map_pow, map_natCast, frobEnd_pow_apply, frobEnd_pow_apply] at hmap
    have hneg : frobEnd^[f.val] (colemanLift f t) - frobEnd^[f.val] (colemanApprox f t (n + 1)) =
        (p : Ainf) ^ (n + 1 + 1) * -((frobEnd (A := Ainf) ^ f.val) c) := by
      linear_combination -hmap
    rw [hneg]
    exact Ideal.pow_le_pow_right (by omega : n ≤ n + 1 + 1)
      (by rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]; exact dvd_mul_right _ _)
  have h2 : (ltPoly Ainf (p : Ainf) (p ^ f.val)).eval (colemanApprox f t n) -
      (ltPoly Ainf (p : Ainf) (p ^ f.val)).eval (colemanLift f t) ∈ Ideal.span {(p : Ainf)} ^ n := by
    have hsub := ltPoly_sub_mem_pow (p := p) (R := Ainf) (I := Ideal.span {(p : Ainf)})
      (Ideal.subset_span rfl) f.pos (by omega : 1 ≤ n + 1) (colemanLift_sub_approx_mem_succ f t n)
    exact Ideal.pow_le_pow_right (by omega : n ≤ n + 1 + 1) hsub
  have heq : frobEnd^[f.val] (colemanLift f t) -
      ((p : Ainf) * colemanLift f t + (colemanLift f t) ^ (p ^ f.val)) =
      (frobEnd^[f.val] (colemanLift f t) - frobEnd^[f.val] (colemanApprox f t (n + 1))) +
        ((ltPoly Ainf (p : Ainf) (p ^ f.val)).eval (colemanApprox f t n) -
          (ltPoly Ainf (p : Ainf) (p ^ f.val)).eval (colemanLift f t)) := by
    simp only [hfrob_approx, ltPoly_eval]; ring
  rw [heq]
  exact Ideal.add_mem _ h1 h2

/-- `thetaPhiInv (f * m) (colemanLift f t) = t.seq m` in `OC` for all `m : ℕ`. -/
theorem thetaPhiInv_colemanLift (f : ℕ+) (t : LTTateModule p f.val) (m : ℕ) :
    thetaPhiInv (f.val * m) (colemanLift f t) = t.seqOC f.pos m := by
  apply Subtype.ext
  apply sub_eq_zero.mp
  rw [← norm_eq_zero]
  apply le_antisymm _ (norm_nonneg _)
  -- Show `‖thetaPhiInv (f * m) (colemanLift f t) - t.seq m‖ ≤ ‖p‖ ^ n` for all `n`
  have hle : ∀ n : ℕ, ‖((thetaPhiInv (f.val * m) (colemanLift f t) : OC) : ℂ_[p]) - t.seq m‖ ≤
      ‖(p : ℂ_[p])‖ ^ n := by
    intro n
    -- Step 1: `p ^ (n + 1) ∣ thetaPhiInv (f * m) (colemanApprox f t n - colemanLift f t)`
    obtain ⟨c, hc⟩ := p_pow_dvd_colemanLift_sub_approx f t n
    have h1 : thetaPhiInv (f.val * m) (colemanApprox f t n) -
        thetaPhiInv (f.val * m) (colemanLift f t) ∈ Ideal.span {(p : OC)} ^ (n + 1) := by
      have hm := congrArg (thetaPhiInv (f.val * m)) hc
      rw [map_sub, map_mul, map_pow, map_natCast] at hm
      rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      exact ⟨thetaPhiInv (f.val * m) c, hm⟩
    -- Step 2: `thetaPhiInv (f * m) (colemanTeich f t n) ≡ t.seqOC (m + n) (mod p)`
    have h2 : thetaPhiInv (f.val * m) (colemanTeich f t n) - t.seqOC f.pos (m + n) ∈
        Ideal.span {(p : OC)} ^ 1 := by
      rw [pow_one, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero,
        mk_thetaPhiInv_eq_coeff]
      rw [colemanTeich, WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero]
      -- `PreTilt.coeff (f * m) ((frobeniusEquiv OFlat p).symm^[f * n] x_t) = PreTilt.coeff (f * (m + n)) x_t`
      have hcoeff_symm : ∀ (k r : ℕ) (x : OFlat),
          PreTilt.coeff r ((frobeniusEquiv OFlat p).symm^[k] x) = PreTilt.coeff (r + k) x := by
        intro k
        induction k with
        | zero => intro r x; simp
        | succ k ih =>
          intro r x
          rw [Function.iterate_succ_apply, ih]
          have h1 : PreTilt.coeff (r + k + 1) x =
              PreTilt.coeff (r + k) ((frobeniusEquiv OFlat p).symm x) := by
            have hinv := (frobeniusEquiv OFlat p).apply_symm_apply x
            have hpow := congrArg (PreTilt.coeff (r + k + 1)) hinv
            rw [frobeniusEquiv_def, map_pow] at hpow
            have hrel : (PreTilt.coeff (r + k + 1) ((frobeniusEquiv OFlat p).symm x)) ^ p =
                PreTilt.coeff (r + k) ((frobeniusEquiv OFlat p).symm x) :=
              ((frobeniusEquiv OFlat p).symm x).2 (r + k)
            rw [hrel] at hpow
            exact hpow.symm
          rw [← h1, show r + (k + 1) = r + k + 1 by omega]
      rw [hcoeff_symm, ← mul_add, tiltOfTate_coeff_mul]
      rfl
    -- Step 3: apply `ltIter n` to `h2`
    have h3 : (ltIter OC (p : OC) (p ^ f.val) n).eval (thetaPhiInv (f.val * m) (colemanTeich f t n)) -
        (ltIter OC (p : OC) (p ^ f.val) n).eval (t.seqOC f.pos (m + n)) ∈
        Ideal.span {(p : OC)} ^ (1 + n) :=
      ltIter_sub_mem_pow (p := p) (R := OC) (I := Ideal.span {(p : OC)})
        (Ideal.subset_span rfl) f.pos le_rfl n h2
    have h4 : (ltIter OC (p : OC) (p ^ f.val) n).eval (t.seqOC f.pos (m + n)) = t.seqOC f.pos m := by
      clear h1 h2 h3 hc c
      induction n generalizing m with
      | zero => simp [ltIter_zero]
      | succ n ih =>
        rw [ltIter_eval_succ]
        have hstep : (p : OC) * t.seqOC f.pos (m + (n + 1)) +
            t.seqOC f.pos (m + (n + 1)) ^ (p ^ f.val) = t.seqOC f.pos (m + n) := by
          apply Subtype.ext
          change (p : ℂ_[p]) * t.seq (m + n + 1) + t.seq (m + n + 1) ^ (p ^ f.val) = t.seq (m + n)
          exact t.seq_compat (m + n)
        rw [hstep]
        exact ih m
    rw [h4, ← map_eval_ltIter (p := p) (thetaPhiInv (f.val * m)) (p ^ f.val) n,
      ← colemanApprox] at h3
    have h5 : thetaPhiInv (f.val * m) (colemanLift f t) - t.seqOC f.pos m ∈
        Ideal.span {(p : OC)} ^ (n + 1) := by
      have heq : thetaPhiInv (f.val * m) (colemanLift f t) - t.seqOC f.pos m =
          (thetaPhiInv (f.val * m) (colemanApprox f t n) - t.seqOC f.pos m) -
            (thetaPhiInv (f.val * m) (colemanApprox f t n) -
              thetaPhiInv (f.val * m) (colemanLift f t)) := by ring
      rw [heq]
      rw [add_comm 1 n] at h3
      exact Ideal.sub_mem _ h3 h1
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h5
    rcases h5 with ⟨d, hd⟩
    have hval := congrArg (fun x : OC => ‖(x : ℂ_[p])‖) hd
    change ‖((thetaPhiInv (f.val * m) (colemanLift f t) : OC) : ℂ_[p]) - t.seq m‖ =
      ‖((p : OC) ^ (n + 1) * d : OC).1‖ at hval
    rw [hval, Subring.coe_mul, Subring.coe_pow, norm_mul, norm_pow]
    have hd_le : ‖(d : ℂ_[p])‖ ≤ 1 := mem_valRingCp.mp d.2
    calc ‖((p : OC) : ℂ_[p])‖ ^ (n + 1) * ‖(d : ℂ_[p])‖
        ≤ ‖(p : ℂ_[p])‖ ^ (n + 1) * 1 := by gcongr; simp
      _ = ‖(p : ℂ_[p])‖ ^ (n + 1) := mul_one _
      _ ≤ ‖(p : ℂ_[p])‖ ^ n :=
          pow_le_pow_of_le_one (norm_nonneg _) (norm_p_lt_one (p := p)).le (Nat.le_succ n)
  exact ge_of_tendsto (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (norm_p_lt_one (p := p)))
    (Eventually.of_forall hle)

lemma theta_colemanLift (f : ℕ+) (t : LTTateModule p f.val) :
    theta (colemanLift f t) = 0 := by
  have h := thetaPhiInv_colemanLift f t 0
  rw [mul_zero] at h
  have h0 : thetaPhiInv 0 (colemanLift f t) = theta (colemanLift f t) := rfl
  rw [h0] at h
  rw [h]
  apply Subtype.ext
  exact t.seq_zero

lemma xi_dvd_colemanLift (f : ℕ+) (t : LTTateModule p f.val) :
    xi ∣ colemanLift f t :=
  theta_eq_zero_iff_xi_dvd.mp (theta_colemanLift f t)

lemma colemanLift_ne_zero (f : ℕ+) {t : LTTateModule p f.val} (ht1 : t.seq 1 ≠ 0) :
    colemanLift f t ≠ 0 := by
  intro h0
  have h := congrArg Subtype.val (thetaPhiInv_colemanLift f t 1)
  rw [h0, map_zero] at h
  exact ht1 h.symm

/-- If `g : Gp p` fixes `wittFqEmb f`, then `g` fixes `algebraMap (WittFq f) Ainf r` for all `r`. -/
lemma gal_fixes_wittFq_Ainf (f : ℕ+) (g : Gp p)
    (hg : ∀ r : WittFq f, g • wittFqEmb f r = wittFqEmb f r) (r : WittFq f) :
    g • algebraMap (WittFq f) Ainf r = algebraMap (WittFq f) Ainf r := by
  -- First show `g` fixes every `c ∈ flatFq f` inside `OFlat`
  have hg_flat : ∀ c : flatFq f, g • (c : OFlat) = (c : OFlat) := by
    intro c
    have hmem : g • (c : OFlat) ∈ flatFq f := by
      change (g • (c : OFlat)) ^ (p ^ f.val) = g • (c : OFlat)
      rw [← smul_pow']
      exact congrArg (g • ·) c.2
    by_contra hne
    have hdiff_ne : (⟨g • (c : OFlat), hmem⟩ : flatFq f) - c ≠ 0 :=
      sub_ne_zero.mpr fun h => hne (congrArg Subtype.val h)
    have hunit_flat : IsUnit ((⟨g • (c : OFlat), hmem⟩ : flatFq f) - c) :=
      isUnit_iff_ne_zero.mpr hdiff_ne
    have hunit_oflat : IsUnit (g • (c : OFlat) - (c : OFlat)) :=
      hunit_flat.map (flatFq f).subtype
    have hunit_ainf : IsUnit (WittVector.teichmuller p (g • (c : OFlat)) -
        WittVector.teichmuller p (c : OFlat)) := by
      rw [Ainf.isUnit_iff_isUnit_constantCoeff, map_sub, WittVector.constantCoeff_apply,
        WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero,
        WittVector.teichmuller_coeff_zero]
      exact hunit_oflat
    have htheta_unit : IsUnit (theta (WittVector.teichmuller p (g • (c : OFlat)) -
        WittVector.teichmuller p (c : OFlat))) := hunit_ainf.map theta
    have htheta_zero : theta (WittVector.teichmuller p (g • (c : OFlat)) -
        WittVector.teichmuller p (c : OFlat)) = 0 := by
      rw [map_sub, sub_eq_zero]
      apply Subtype.ext
      have h1 : (theta (WittVector.teichmuller p (c : OFlat)) : ℂ_[p]) =
          wittFqEmb f (WittVector.teichmuller p c) := by
        change ((theta (WittVector.teichmuller p (c : OFlat)) : OC) : ℂ_[p]) =
          ((theta (algebraMap (WittFq f) Ainf (WittVector.teichmuller p c)) : OC) : ℂ_[p])
        congr 2
        exact (WittVector.map_teichmuller p (flatFq f).subtype c).symm
      have h2 : (theta (WittVector.teichmuller p (g • (c : OFlat))) : ℂ_[p]) =
          g • (theta (WittVector.teichmuller p (c : OFlat)) : ℂ_[p]) := by
        have hs : WittVector.teichmuller p (g • (c : OFlat)) =
            g • WittVector.teichmuller p (c : OFlat) :=
          (WittVector.map_teichmuller p (MulSemiringAction.toRingHom (Gp p) OFlat g) (c : OFlat)).symm
        rw [hs, theta_smul]
        rfl
      rw [h2, h1, hg]
    rw [htheta_zero] at htheta_unit
    exact not_isUnit_zero htheta_unit
  apply WittVector.ext; intro n
  change g • ((r.coeff n : OFlat)) = (r.coeff n : OFlat)
  exact hg_flat (r.coeff n)

/-- Helper: in `Ainf`, `frobEnd^[r] x - x ^ (p ^ r) ∈ (p)`. -/
private lemma frobEnd_iter_sub_pow_mem_p (r : ℕ) (x : Ainf (p := p)) :
    frobEnd^[r] x - x ^ (p ^ r) ∈ Ideal.span {(p : Ainf)} := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', pow_succ, pow_mul]
    have hstep : frobEnd (frobEnd^[r] x) - (frobEnd^[r] x) ^ p ∈ Ideal.span {(p : Ainf)} := by
      rw [Ideal.mem_span_singleton, Witt.p_dvd_iff, map_sub, map_pow, frobEnd_eq_frobenius,
        WittVector.constantCoeff_apply, WittVector.constantCoeff_apply,
        WittVector.coeff_frobenius_charP, sub_self]
    have hpow : (frobEnd^[r] x) ^ p - (x ^ (p ^ r)) ^ p ∈ Ideal.span {(p : Ainf)} := by
      rw [Ideal.mem_span_singleton, Witt.p_dvd_iff, map_sub, map_pow, map_pow]
      rw [Ideal.mem_span_singleton, Witt.p_dvd_iff, map_sub, sub_eq_zero] at ih
      rw [ih, sub_self]
    have hsum : frobEnd (frobEnd^[r] x) - (x ^ (p ^ r)) ^ p =
        (frobEnd (frobEnd^[r] x) - (frobEnd^[r] x) ^ p) +
          ((frobEnd^[r] x) ^ p - (x ^ (p ^ r)) ^ p) := (sub_add_sub_cancel _ _ _).symm
    rw [hsum]
    exact Ideal.add_mem _ hstep hpow

/-- Helper: `(P.comp Q : PowerSeries R) = (P : PowerSeries R).subst (Q : PowerSeries R)`
when `Q.eval 0 = 0`. -/
private lemma polynomial_coe_comp_eq_subst {R : Type*} [CommRing R] (P Q : Polynomial R)
    (hQ0 : Q.eval 0 = 0) :
    ((P.comp Q : Polynomial R) : PowerSeries R) =
      (P : PowerSeries R).subst (Q : PowerSeries R) := by
  have hQsub : PowerSeries.HasSubst (Q : PowerSeries R) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by
      rw [Polynomial.constantCoeff_coe, Polynomial.coeff_zero_eq_eval_zero]; exact hQ0)
  induction P using Polynomial.induction_on' with
  | add P₁ P₂ h₁ h₂ =>
    rw [Polynomial.add_comp, Polynomial.coe_add, Polynomial.coe_add,
      PowerSeries.subst_add hQsub, h₁, h₂]
  | monomial n r =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp,
      Polynomial.X_comp, Polynomial.coe_mul, Polynomial.coe_mul, Polynomial.coe_C,
      Polynomial.coe_pow, Polynomial.coe_pow, Polynomial.coe_X,
      PowerSeries.subst_mul hQsub, PowerSeries.subst_C, PowerSeries.subst_pow hQsub,
      PowerSeries.subst_X hQsub]
    rfl

/-- **Galois congruence mod `y_t²` in `Ainf`**:
`y_t ^ 2 ∣ g • y_t - algebraMap (WittFq f) Ainf (χ_LT(g)) * y_t`. -/
theorem colemanLift_sq_dvd_gal_sub {Γ : Type*} [Group Γ] [OverGp Γ p] (f : ℕ+)
    (hfix : ∀ (g : Γ) (r : WittFq f), toGp g • wittFqEmb f r = wittFqEmb f r)
    {t : LTTateModule p f.val} (ht1 : t.seq 1 ≠ 0) (g : Γ) :
    (colemanLift f t) ^ 2 ∣
      toGp g • colemanLift f t -
        algebraMap (WittFq f) Ainf (ltCharWitt f hfix t ht1 g : WittFq f) * colemanLift f t := by
  set y : Ainf := colemanLift f t with hy
  set a : WittFq f := (ltCharWitt f hfix t ht1 g : WittFq f)
  set aInf : Ainf := algebraMap (WittFq f) Ainf a
  refine dvd_of_forall_exists_sub_mem_span_pow
    (Ainf.prime_p (p := p)).not_isUnit (Ainf.prime_xi (p := p)).not_isUnit
    (not_p_dvd_colemanLift_sq f ht1) fun m => ?_
  -- Let `u = φ^{-fm}(y) ∈ Ainf`, so `f^[m](u) = y` and `θ(u) = t.seq m`.
  let φEquiv : Ainf ≃ Ainf := Equiv.ofBijective frobEnd frobEnd_bijective
  let u : Ainf := φEquiv.symm^[f.val * m] y
  have hcancel : ∀ (r : ℕ) (z : Ainf), frobEnd^[r] (φEquiv.symm^[r] z) = z := by
    intro r
    induction r with
    | zero => intro z; simp
    | succ r ihr =>
      intro z
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply']
      have h1 : frobEnd (φEquiv.symm (φEquiv.symm^[r] z)) = φEquiv.symm^[r] z :=
        φEquiv.apply_symm_apply _
      rw [h1, ihr]
  have hu_frob : frobEnd^[f.val * m] u = y := hcancel (f.val * m) y
  have hu_iter : (ltIter Ainf (p : Ainf) (p ^ f.val) m).eval u = y := by
    have hgen : ∀ k : ℕ, (ltIter Ainf (p : Ainf) (p ^ f.val) k).eval (φEquiv.symm^[f.val * k] y) = y := by
      intro k
      induction k with
      | zero => simp [ltIter_zero]
      | succ k ih =>
        rw [ltIter_eval_succ]
        have h1 : (p : Ainf) * (φEquiv.symm^[f.val * (k + 1)] y) +
            (φEquiv.symm^[f.val * (k + 1)] y) ^ (p ^ f.val) = φEquiv.symm^[f.val * k] y := by
          apply frobEnd_bijective.injective.iterate (f.val * (k + 1))
          have hmap := map_eval_ltIter (p := p) (frobEnd (A := Ainf) ^ (f.val * (k + 1))) (p ^ f.val) 1
            (φEquiv.symm^[f.val * (k + 1)] y)
          simp only [ltIter_eval_succ, ltIter_zero, Polynomial.eval_X, frobEnd_pow_apply, hcancel] at hmap
          rw [hmap]
          have hmul : f.val * (k + 1) = f.val + f.val * k := by ring
          rw [hmul, Function.iterate_add_apply, hcancel, frobEnd_colemanLift]
        rw [h1, ih]
    exact hgen m
  have hu_theta : theta u = t.seqOC f.pos m := by
    have htheta_eq : ∀ (r : ℕ) (z : Ainf), theta (φEquiv.symm^[r] z) = thetaPhiInv r z := by
      intro r
      induction r with
      | zero => intro z; rfl
      | succ r ih =>
        intro z
        rw [Function.iterate_succ_apply, ih]
        have h1 := thetaPhiInv_succ (n := r) (φEquiv.symm z)
        have h2 : frobEnd (φEquiv.symm z) = z := φEquiv.apply_symm_apply z
        rw [h2] at h1
        exact h1.symm
    rw [htheta_eq, thetaPhiInv_colemanLift]
  -- Choose `K ≥ max 2 (m * (p^f)^m)` such that `‖t.seq m‖ ^ K ≤ ‖p‖`
  have hnorm_lt : ‖t.seq m‖ < 1 := t.norm_seq_lt_one f.pos m
  have htend : Tendsto (fun k : ℕ => ‖t.seq m‖ ^ k) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hnorm_lt
  obtain ⟨K₀, hK₀⟩ := (Metric.tendsto_atTop.mp htend) ‖(p : ℂ_[p])‖ (norm_p_pos (p := p))
  let K : ℕ := max (max K₀ 2) (m * (p ^ f.val) ^ m)
  have hK_ge_K0 : K₀ ≤ K := le_trans (le_max_left _ _) (le_max_left _ _)
  have hK_ge_2 : 2 ≤ K := le_trans (le_max_right _ _) (le_max_left _ _)
  have hK_ge_m : m * (p ^ f.val) ^ m ≤ K := le_max_right _ _
  have hK_norm : ‖t.seq m‖ ^ K ≤ ‖(p : ℂ_[p])‖ := by
    have h := hK₀ K hK_ge_K0
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (norm_nonneg _) _)] at h
    exact h.le
  -- Truncate `E_a = ltEndo a` to a polynomial `P_K ∈ (WittFq f)[X]` of degree `< K`
  let E_a : PowerSeries (WittFq f) := ltEndo (WittFq f) (p : WittFq f) (p ^ f.val) a
  let P_K : Polynomial (WittFq f) := E_a.trunc K
  let P_K_inf : Polynomial Ainf := P_K.map (algebraMap (WittFq f) Ainf)
  -- `u ^ ((p^f)^m) ∈ (p, ξ)` in `Ainf`, so `u ^ K ∈ (p, ξ)^m`.
  have hu_pow_mem : u ^ ((p ^ f.val) ^ m) ∈ Ideal.span {(p : Ainf), xi} := by
    have h1 := frobEnd_iter_sub_pow_mem_p (f.val * m) u
    rw [hu_frob, pow_mul] at h1
    have hp_le : Ideal.span {(p : Ainf)} ≤ Ideal.span {(p : Ainf), xi} :=
      Ideal.span_mono (by simp)
    have hy_mem : y ∈ Ideal.span {(p : Ainf), xi} :=
      Ideal.mem_of_dvd _ (xi_dvd_colemanLift f t) (Ideal.subset_span (by simp))
    have heq : u ^ ((p ^ f.val) ^ m) = y - (y - u ^ ((p ^ f.val) ^ m)) := by ring
    rw [heq]
    exact Ideal.sub_mem _ hy_mem (hp_le h1)
  have huK_mem : u ^ K ∈ Ideal.span {(p : Ainf), xi} ^ m := by
    have hpow : (u ^ ((p ^ f.val) ^ m)) ^ m ∈ Ideal.span {(p : Ainf), xi} ^ m :=
      Ideal.pow_mem_pow hu_pow_mem m
    rw [← pow_mul, mul_comm ((p ^ f.val) ^ m) m] at hpow
    rw [← Nat.add_sub_of_le hK_ge_m, pow_add]
    exact Ideal.mul_mem_right _ _ hpow
  -- Step 1: `toGp g • u - P_K_inf.eval u ∈ (p, ξ)`
  have hgu_sub : toGp g • u - P_K_inf.eval u ∈ Ideal.span {(p : Ainf), xi} := by
    -- Compute `θ(toGp g • u - P_K_inf.eval u)` in `ℂ_[p]`
    have htheta_norm : ‖((theta (toGp g • u - P_K_inf.eval u) : OC) : ℂ_[p])‖ ≤ ‖(p : ℂ_[p])‖ := by
      have h1 : ((theta (toGp g • u) : OC) : ℂ_[p]) = evalSeries (wittFqEmb f).toRingHom E_a (t.seq m) := by
        have hsm : ((theta (toGp g • u) : OC) : ℂ_[p]) = toGp g • ((theta u : OC) : ℂ_[p]) := by
          rw [theta_smul]; rfl
        rw [hsm, hu_theta]
        change toGp g • t.seq m = _
        have hspec := congrArg (fun s : LTTateModule p f.val => s.seq m)
          (ltChar_spec (OverGp.toGp (Γ := Γ) (p := p)) (π := (p : WittFq f)) f.pos
            (wittFqEmb f).toRingHom (norm_wittFqEmb_le_one f) (wittFqEmb_p f) hfix t
            (ltTateSmul_bijective_wittFq f ht1) g)
        exact hspec.symm
      have h2 : ((theta (P_K_inf.eval u) : OC) : ℂ_[p]) =
          ∑ k ∈ Finset.range K, wittFqEmb f (E_a.coeff k) * (t.seq m) ^ k := by
        have hev : theta (P_K_inf.eval u) =
            (P_K.map (theta.comp (algebraMap (WittFq f) Ainf))).eval (theta u) := by
          simp only [P_K_inf, Polynomial.eval_map, Polynomial.hom_eval₂]
        rw [hev, hu_theta]
        have hlt_deg : P_K.natDegree < K := by
          by_cases h0 : P_K = 0
          · rw [h0, Polynomial.natDegree_zero]; omega
          · refine (Polynomial.natDegree_lt_iff_degree_lt h0).mpr ?_
            rw [Polynomial.degree_lt_iff_coeff_zero]
            intro n hn
            rw [PowerSeries.coeff_trunc, ite_eq_right (by omega)]
        have hsum_eval : (P_K.map (theta.comp (algebraMap (WittFq f) Ainf))).eval (t.seqOC f.pos m) =
            ∑ k ∈ Finset.range K,
              theta (algebraMap (WittFq f) Ainf (P_K.coeff k)) * (t.seqOC f.pos m) ^ k := by
          rw [Polynomial.eval_map,
            Polynomial.eval₂_eq_sum_range' (f := theta.comp (algebraMap (WittFq f) Ainf))
              (x := t.seqOC f.pos m) (p := P_K) hlt_deg]
          rfl
        rw [hsum_eval]
        rw [AddSubmonoidClass.coe_finsetSum]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [Subring.coe_mul, Subring.coe_pow, PowerSeries.coeff_trunc,
          ite_eq_left (Finset.mem_range.mp hk)]
        rfl
      rw [map_sub, AddSubgroupClass.coe_sub, h1, h2, evalSeries]
      -- `∑' k, f k - ∑ k < K, f k = ∑' k, f (k + K)`
      have hsum := summable_evalSeries (wittFqEmb f).toRingHom (norm_wittFqEmb_le_one f) E_a hnorm_lt
      rw [← hsum.sum_add_tsum_nat_add K]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [add_sub_cancel_left]
      refine (norm_tsum_le_of_forall_le (pow_nonneg (norm_nonneg _) K)
        (hsum.comp_injective (add_left_injective K)) fun k => ?_).trans hK_norm
      dsimp only [Function.comp_apply]
      rw [norm_mul, norm_pow]
      calc ‖wittFqEmb f (E_a.coeff (k + K))‖ * ‖t.seq m‖ ^ (k + K)
          ≤ 1 * ‖t.seq m‖ ^ (k + K) :=
            mul_le_mul_of_nonneg_right (norm_wittFqEmb_le_one f _) (pow_nonneg (norm_nonneg _) _)
        _ = ‖t.seq m‖ ^ (k + K) := one_mul _
        _ ≤ ‖t.seq m‖ ^ K := pow_le_pow_of_le_one (norm_nonneg _) hnorm_lt.le (Nat.le_add_left K k)
    -- Since `‖theta (g • u - P_K(u))‖ ≤ ‖p‖`, `p ∣ theta (g • u - P_K(u))` in `OC`, hence `g • u - P_K(u) ∈ (p, ξ)`
    have hp_dvd_theta : (p : OC) ∣ theta (toGp g • u - P_K_inf.eval u) := by
      have hdiv_mem : ((theta (toGp g • u - P_K_inf.eval u) : OC) : ℂ_[p]) / (p : ℂ_[p]) ∈ valRingCp p := by
        rw [mem_valRingCp, norm_div]
        exact div_le_one_of_le₀ htheta_norm (norm_nonneg _)
      refine ⟨⟨((theta (toGp g • u - P_K_inf.eval u) : OC) : ℂ_[p]) / (p : ℂ_[p]), hdiv_mem⟩, ?_⟩
      apply Subtype.ext
      change ((theta (toGp g • u - P_K_inf.eval u) : OC) : ℂ_[p]) =
        (p : ℂ_[p]) * (((theta (toGp g • u - P_K_inf.eval u) : OC) : ℂ_[p]) / (p : ℂ_[p]))
      rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)]
    rcases hp_dvd_theta with ⟨dOC, hdOC⟩
    obtain ⟨dInf, hdInf⟩ := theta_surjective (p := p) dOC
    have hxi : xi ∣ (toGp g • u - P_K_inf.eval u) - (p : Ainf) * dInf := by
      rw [← theta_eq_zero_iff_xi_dvd, map_sub, map_mul, map_natCast, hdInf, hdOC, sub_self]
    have heq : toGp g • u - P_K_inf.eval u =
        (p : Ainf) * dInf + ((toGp g • u - P_K_inf.eval u) - (p : Ainf) * dInf) := by ring
    rw [heq]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
      (Ideal.mem_of_dvd _ hxi (Ideal.subset_span (by simp)))
  -- Step 2: Apply `ltIter m` to `hgu_sub`: `toGp g • y - (ltIter m).eval (P_K_inf.eval u) ∈ (p, ξ)^m`
  have hstep2 : toGp g • y - (ltIter Ainf (p : Ainf) (p ^ f.val) m).eval (P_K_inf.eval u) ∈
      Ideal.span {(p : Ainf), xi} ^ m := by
    have h1 := ltIter_sub_mem_pow (p := p) (R := Ainf) (I := Ideal.span {(p : Ainf), xi})
      (Ideal.subset_span (by simp)) f.pos le_rfl m (by simpa [pow_one] using hgu_sub)
    have hg_iter : (ltIter Ainf (p : Ainf) (p ^ f.val) m).eval (toGp g • u) = toGp g • y := by
      rw [← hu_iter]
      have hmap := map_eval_ltIter (p := p) (MulSemiringAction.toRingHom (Gp p) Ainf (toGp g))
        (p ^ f.val) m u
      exact hmap.symm
    rw [hg_iter] at h1
    exact Ideal.pow_le_pow_right (by omega : m ≤ 1 + m) h1
  -- Step 3: Polynomial commutation mod `X^K`: `(ltIter m).comp P_K - P_K.comp (ltIter m)` is divisible by `X^K`
  have hstep3 : (ltIter Ainf (p : Ainf) (p ^ f.val) m).eval (P_K_inf.eval u) - P_K_inf.eval y ∈
      Ideal.span {(p : Ainf), xi} ^ m := by
    let iterW : Polynomial (WittFq f) := ltIter (WittFq f) (p : WittFq f) (p ^ f.val) m
    let diffW : Polynomial (WittFq f) := iterW.comp P_K - P_K.comp iterW
    have hEa_comm : ∀ k : ℕ,
        ((ltIter (WittFq f) (p : WittFq f) (p ^ f.val) k : Polynomial (WittFq f)) : PowerSeries (WittFq f)).subst E_a =
          E_a.subst (ltIter (WittFq f) (p : WittFq f) (p ^ f.val) k : PowerSeries (WittFq f)) := by
      intro k
      induction k with
      | zero =>
        simp only [ltIter_zero, Polynomial.coe_X]
        rw [PowerSeries.subst_X (PowerSeries.HasSubst.of_constantCoeff_zero' (ltEndo_constantCoeff a)),
          PowerSeries.X_subst]
      | succ k ih =>
        have hiter_coe : (ltIter (WittFq f) (p : WittFq f) (p ^ f.val) (k + 1) : PowerSeries (WittFq f)) =
            (ltIter (WittFq f) (p : WittFq f) (p ^ f.val) k : PowerSeries (WittFq f)).subst
              (ltSeries (WittFq f) (p : WittFq f) (p ^ f.val)) := by
          rw [ltIter_succ, ltSeries_eq_ltPoly]
          exact polynomial_coe_comp_eq_subst _ _
            (by simp [ltPoly_eval, zero_pow (pow_ne_zero f.val hp.out.ne_zero)])
        have hEa_sub : PowerSeries.HasSubst E_a :=
          PowerSeries.HasSubst.of_constantCoeff_zero' (ltEndo_constantCoeff a)
        have hlt_sub : PowerSeries.HasSubst (ltSeries (WittFq f) (p : WittFq f) (p ^ f.val)) :=
          ltSeries_hasSubst (Nat.one_le_pow f.val p hp.out.pos)
        have hiter_sub : PowerSeries.HasSubst
            (ltIter (WittFq f) (p : WittFq f) (p ^ f.val) k : PowerSeries (WittFq f)) :=
          PowerSeries.HasSubst.of_constantCoeff_zero' (by
            rw [Polynomial.constantCoeff_coe, Polynomial.coeff_zero_eq_eval_zero]
            exact ltIter_eval_zero _ (Nat.one_le_pow f.val p hp.out.pos) k)
        rw [hiter_coe, PowerSeries.subst_comp_subst_apply hlt_sub hEa_sub,
          ltEndo_commute (R := WittFq f) (π := (p : WittFq f)) (q := p ^ f.val) a,
          ← PowerSeries.subst_comp_subst_apply hEa_sub hlt_sub, ih,
          PowerSeries.subst_comp_subst_apply hiter_sub hlt_sub]
    have hcoeff_zero : ∀ d < K, diffW.coeff d = 0 := by
      intro d hd
      have hPK_0 : (P_K : PowerSeries (WittFq f)).constantCoeff = 0 := by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff, Polynomial.coeff_coe,
          PowerSeries.coeff_trunc, ite_eq_left (by omega : 0 < K),
          PowerSeries.coeff_zero_eq_constantCoeff, ltEndo_constantCoeff]
      have hPK_eval0 : P_K.eval 0 = 0 := by
        rw [← Polynomial.coeff_zero_eq_eval_zero, ← Polynomial.constantCoeff_coe]
        exact hPK_0
      have hPK_sub : PowerSeries.HasSubst (P_K : PowerSeries (WittFq f)) :=
        PowerSeries.HasSubst.of_constantCoeff_zero' hPK_0
      have hEa_sub : PowerSeries.HasSubst E_a :=
        PowerSeries.HasSubst.of_constantCoeff_zero' (ltEndo_constantCoeff a)
      have hiter_eval0 : iterW.eval 0 = 0 :=
        ltIter_eval_zero _ (Nat.one_le_pow f.val p hp.out.pos) m
      have hiter_0 : (iterW : PowerSeries (WittFq f)).constantCoeff = 0 := by
        rw [Polynomial.constantCoeff_coe, Polynomial.coeff_zero_eq_eval_zero]
        exact hiter_eval0
      have hiter_sub : PowerSeries.HasSubst (iterW : PowerSeries (WittFq f)) :=
        PowerSeries.HasSubst.of_constantCoeff_zero' hiter_0
      have hPK_agree : ∀ j < K, PowerSeries.coeff j (P_K : PowerSeries (WittFq f)) = E_a.coeff j := by
        intro j hj
        rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc, ite_eq_left hj]
      have hpow_agree : ∀ (r : ℕ) (j : ℕ), j < K →
          PowerSeries.coeff j ((P_K : PowerSeries (WittFq f)) ^ r) = PowerSeries.coeff j (E_a ^ r) := by
        intro r
        induction r with
        | zero => intro j _; simp
        | succ r ihr =>
          intro j hj
          rw [pow_succ, pow_succ, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
          refine Finset.sum_congr rfl fun ab hab => ?_
          have hsum : ab.1 + ab.2 = j := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
          rw [ihr ab.1 (by omega), hPK_agree ab.2 (by omega)]
      have hL : PowerSeries.coeff d ((iterW : PowerSeries (WittFq f)).subst (P_K : PowerSeries (WittFq f))) =
          PowerSeries.coeff d ((iterW : PowerSeries (WittFq f)).subst E_a) := by
        rw [PowerSeries.coeff_subst' hPK_sub, PowerSeries.coeff_subst' hEa_sub]
        refine finsum_congr fun r => ?_
        rw [hpow_agree r d hd]
      have hR : PowerSeries.coeff d ((P_K : PowerSeries (WittFq f)).subst (iterW : PowerSeries (WittFq f))) =
          PowerSeries.coeff d (E_a.subst (iterW : PowerSeries (WittFq f))) := by
        rw [PowerSeries.coeff_subst' hiter_sub, PowerSeries.coeff_subst' hiter_sub]
        refine finsum_congr fun r => ?_
        by_cases hr : r < K
        · rw [hPK_agree r hr]
        · have hord : (r : ENat) ≤ PowerSeries.order ((iterW : PowerSeries (WittFq f)) ^ r) :=
            PowerSeries.le_order_pow_of_constantCoeff_eq_zero r hiter_0
          have hc0 : PowerSeries.coeff d ((iterW : PowerSeries (WittFq f)) ^ r) = 0 :=
            PowerSeries.coeff_of_lt_order _ (lt_of_lt_of_le (Nat.cast_lt.mpr (by omega)) hord)
          simp [hc0]
      rw [← Polynomial.coeff_coe, Polynomial.coe_sub, map_sub,
        polynomial_coe_comp_eq_subst iterW P_K hPK_eval0,
        polynomial_coe_comp_eq_subst P_K iterW hiter_eval0, hL, hR, hEa_comm m, sub_self]
    have hXK_dvd : Polynomial.X ^ K ∣ diffW := by
      rw [Polynomial.X_pow_dvd_iff]
      exact hcoeff_zero
    rcases hXK_dvd with ⟨Q, hQ⟩
    have hmapQ := congrArg (fun P : Polynomial (WittFq f) =>
      (P.map (algebraMap (WittFq f) Ainf)).eval u) hQ
    have hiter_map : ∀ k : ℕ, (ltIter (WittFq f) (p : WittFq f) (p ^ f.val) k).map
        (algebraMap (WittFq f) Ainf) = ltIter Ainf (p : Ainf) (p ^ f.val) k := by
      intro k
      induction k with
      | zero => simp [ltIter_zero]
      | succ k ih =>
        simp only [ltIter_succ, Polynomial.map_comp, ih]
        congr 1
        simp [ltPoly]
    simp only [diffW, iterW, Polynomial.map_sub, Polynomial.map_comp, Polynomial.map_mul,
      Polynomial.map_pow, Polynomial.map_X, hiter_map m, Polynomial.eval_sub, Polynomial.eval_comp,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, hu_iter] at hmapQ
    change (ltIter Ainf (p : Ainf) (p ^ f.val) m).eval (P_K_inf.eval u) - P_K_inf.eval y =
      u ^ K * (Q.map (algebraMap (WittFq f) Ainf)).eval u at hmapQ
    rw [hmapQ]
    exact Ideal.mul_mem_right _ _ huK_mem
  -- Step 4: `P_K(X) = a X + X^2 * R(X)` in `(WittFq f)[X]`
  have hX2_dvd : Polynomial.X ^ 2 ∣ P_K - Polynomial.C a * Polynomial.X := by
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd
    rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X,
      PowerSeries.coeff_trunc, ite_eq_left (by omega : d < K)]
    match d with
    | 0 => simp [PowerSeries.coeff_zero_eq_constantCoeff, E_a, ltEndo_constantCoeff]
    | 1 => simp [E_a, ltEndo_coeff_one]
    | _ + 2 => omega
  rcases hX2_dvd with ⟨R, hR⟩
  have hPK_y : P_K_inf.eval y - aInf * y = y ^ 2 * (R.map (algebraMap (WittFq f) Ainf)).eval y := by
    have hm := congrArg (fun P : Polynomial (WittFq f) =>
      (P.map (algebraMap (WittFq f) Ainf)).eval y) hR
    simpa [P_K_inf, aInf] using hm
  refine ⟨(R.map (algebraMap (WittFq f) Ainf)).eval y, ?_⟩
  have htotal : toGp g • y - aInf * y - y ^ 2 * (R.map (algebraMap (WittFq f) Ainf)).eval y =
      (toGp g • y - (ltIter Ainf (p : Ainf) (p ^ f.val) m).eval (P_K_inf.eval u)) +
        ((ltIter Ainf (p : Ainf) (p ^ f.val) m).eval (P_K_inf.eval u) - P_K_inf.eval y) := by
    linear_combination hPK_y
  rw [htotal]
  exact Ideal.add_mem _ hstep2 hstep3

end ColemanLift

/-! ### Section 4: Coleman period `colemanPeriod ∈ Amax`, Frobenius/Galois laws, unitness in `Bmax`, and `θ`-nonvanishing -/

section ColemanPeriod

variable {p : ℕ} [hp : ThePrime p]

/-- Elementary bound: `2 * v ≤ 2 ^ v` for `v ≥ 2`. -/
private lemma two_mul_le_two_pow {v : ℕ} (hv : 2 ≤ v) : 2 * v ≤ 2 ^ v := by
  induction v with
  | zero => omega
  | succ v ih =>
    by_cases hv2 : v < 2
    · have : v = 1 := by omega
      subst this; norm_num
    · have := ih (by omega)
      rw [pow_succ]
      omega

/-- For `k ≥ 1`, `padicValNat p k < k`. -/
private lemma padicValNat_lt_self {k : ℕ} (hk : 1 ≤ k) : padicValNat p k < k := by
  have hdvd : p ^ padicValNat p k ∣ k := pow_padicValNat_dvd
  have hle : p ^ padicValNat p k ≤ k := Nat.le_of_dvd (by omega) hdvd
  have hlt : padicValNat p k < p ^ padicValNat p k :=
    lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left hp.out.two_le _)
  omega

/-- For `k ≥ 2 * m + 2`, `padicValNat p k + m ≤ k`. -/
private lemma padicValNat_add_le {m k : ℕ} (hk : 2 * m + 2 ≤ k) :
    padicValNat p k + m ≤ k := by
  by_contra hlt
  push Not at hlt
  set v := padicValNat p k
  have hv2 : 2 ≤ v := by omega
  have hdvd : p ^ v ∣ k := pow_padicValNat_dvd
  have hle : p ^ v ≤ k := Nat.le_of_dvd (by omega) hdvd
  have h2v : 2 * v ≤ p ^ v := (two_mul_le_two_pow hv2).trans (Nat.pow_le_pow_left hp.out.two_le v)
  omega

/-- The scaled `ℤ_[p]`-coefficient `p ^ k * ltLog.coeff k` for `k ≥ 1`. -/
def ltLogScaledCoeff (p f : ℕ) [hp : ThePrime p] (hf : 1 ≤ f) (k : ℕ) : ℤ_[p] :=
  match k with
  | 0 => 0
  | k' + 1 =>
    let valQ : ℚ_[p] := (p : ℚ_[p]) ^ (k' + 1) * (ltLog p f hf).coeff (k' + 1)
    ⟨valQ, by
      show ‖(p : ℚ_[p]) ^ (k' + 1) * (ltLog p f hf).coeff (k' + 1)‖ ≤ 1
      rw [norm_mul, norm_pow]
      have h1 := norm_ltLog_coeff_le (p := p) f hf k'
      have hp_norm : ‖(p : ℚ_[p])‖ = (p : ℝ)⁻¹ := Padic.norm_p
      have hk_norm : ‖((k' + 1 : ℕ) : ℚ_[p])‖ = (p : ℝ) ^ (-(padicValNat p (k' + 1) : ℤ)) :=
        (Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k'))).trans (by
          congr 2; exact Padic.valuation_natCast (k' + 1))
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.pos
      have hinv : ‖((k' + 1 : ℕ) : ℚ_[p])‖⁻¹ = (p : ℝ) ^ padicValNat p (k' + 1) := by
        rw [hk_norm, zpow_neg, inv_inv, zpow_natCast]
      have hlt : padicValNat p (k' + 1) ≤ k' + 1 := (padicValNat_lt_self (p := p) (Nat.succ_pos k')).le
      calc ‖(p : ℚ_[p])‖ ^ (k' + 1) * ‖(ltLog p f hf).coeff (k' + 1)‖
          ≤ ‖(p : ℚ_[p])‖ ^ (k' + 1) * ‖((k' + 1 : ℕ) : ℚ_[p])‖⁻¹ :=
            mul_le_mul_of_nonneg_left h1 (pow_nonneg (norm_nonneg _) _)
        _ = (p : ℝ)⁻¹ ^ (k' + 1) * (p : ℝ) ^ padicValNat p (k' + 1) := by rw [hp_norm, hinv]
        _ ≤ (p : ℝ)⁻¹ ^ (k' + 1) * (p : ℝ) ^ (k' + 1) := by
            gcongr; exact_mod_cast hp.out.one_le
        _ = 1 := by rw [← mul_pow, inv_mul_cancel₀ hp_pos.ne', one_pow]⟩

lemma ltLogScaledCoeff_coe (f : ℕ) (hf : 1 ≤ f) (k : ℕ) :
    ((ltLogScaledCoeff p f hf k : ℤ_[p]) : ℚ_[p]) =
      (p : ℚ_[p]) ^ k * (ltLog p f hf).coeff k := by
  cases k with
  | zero => simp [ltLogScaledCoeff, PowerSeries.coeff_zero_eq_constantCoeff]
  | succ k' => rfl

lemma ltLogScaledCoeff_one (f : ℕ) (hf : 1 ≤ f) :
    ltLogScaledCoeff p f hf 1 = (p : ℤ_[p]) := by
  apply Subtype.ext
  rw [ltLogScaledCoeff_coe, pow_one, ltLog_coeff_one, mul_one]
  simp

lemma p_pow_dvd_ltLogScaledCoeff (f : ℕ) (hf : 1 ≤ f) {m k : ℕ} (hk : 2 * m + 2 ≤ k) :
    (p : ℤ_[p]) ^ m ∣ ltLogScaledCoeff p f hf k := by
  cases k with
  | zero => omega
  | succ k' =>
    have hle : padicValNat p (k' + 1) + m ≤ k' + 1 := padicValNat_add_le hk
    have hnorm : ‖((ltLogScaledCoeff p f hf (k' + 1) : ℤ_[p]) : ℚ_[p]) / (p : ℚ_[p]) ^ m‖ ≤ 1 := by
      rw [ltLogScaledCoeff_coe, norm_div, norm_mul, norm_pow, norm_pow]
      have h1 := norm_ltLog_coeff_le (p := p) f hf k'
      have hp_norm : ‖(p : ℚ_[p])‖ = (p : ℝ)⁻¹ := Padic.norm_p
      have hk_norm : ‖((k' + 1 : ℕ) : ℚ_[p])‖ = (p : ℝ) ^ (-(padicValNat p (k' + 1) : ℤ)) :=
        (Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k'))).trans (by
          congr 2; exact Padic.valuation_natCast (k' + 1))
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.pos
      set v := padicValNat p (k' + 1)
      have hv_le : v ≤ k' + 1 := by omega
      have hinv : ‖((k' + 1 : ℕ) : ℚ_[p])‖⁻¹ = (p : ℝ) ^ v := by
        rw [hk_norm, zpow_neg, inv_inv, zpow_natCast]
      rw [div_le_one (pow_pos (norm_pos_iff.mpr (Nat.cast_ne_zero.mpr hp.out.ne_zero)) m)]
      calc ‖(p : ℚ_[p])‖ ^ (k' + 1) * ‖(ltLog p f hf).coeff (k' + 1)‖
          ≤ ‖(p : ℚ_[p])‖ ^ (k' + 1) * ‖((k' + 1 : ℕ) : ℚ_[p])‖⁻¹ :=
            mul_le_mul_of_nonneg_left h1 (pow_nonneg (norm_nonneg _) _)
        _ = (p : ℝ)⁻¹ ^ (k' + 1) * (p : ℝ) ^ v := by rw [hp_norm, hinv]
        _ = (p : ℝ)⁻¹ ^ ((k' + 1) - v) * ((p : ℝ)⁻¹ ^ v * (p : ℝ) ^ v) := by
            rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hv_le]
        _ = (p : ℝ)⁻¹ ^ ((k' + 1) - v) := by
            rw [← mul_pow, inv_mul_cancel₀ hp_pos.ne', one_pow, mul_one]
        _ ≤ (p : ℝ)⁻¹ ^ m :=
            pow_le_pow_of_le_one (inv_nonneg.mpr hp_pos.le)
              (inv_le_one_of_one_le₀ (by exact_mod_cast hp.out.one_le)) (by omega)
        _ = ‖(p : ℚ_[p])‖ ^ m := by rw [hp_norm]
    refine ⟨⟨((ltLogScaledCoeff p f hf (k' + 1) : ℤ_[p]) : ℚ_[p]) / (p : ℚ_[p]) ^ m, hnorm⟩, ?_⟩
    apply Subtype.ext
    change ((ltLogScaledCoeff p f hf (k' + 1) : ℤ_[p]) : ℚ_[p]) =
      (p : ℚ_[p]) ^ m * (((ltLogScaledCoeff p f hf (k' + 1) : ℤ_[p]) : ℚ_[p]) / (p : ℚ_[p]) ^ m)
    rw [mul_div_cancel₀ _ (pow_ne_zero m (Nat.cast_ne_zero.mpr hp.out.ne_zero))]

/-- Partial sum `∑_{k = 1}^{N} (p^k * ltLog.coeff k) * u^k` in `Amax`. -/
def ltLogPartialAmax (f : ℕ) (hf : 1 ≤ f) (u : Amax (p := p)) (N : ℕ) : Amax :=
  ∑ k ∈ Finset.range N, (ltLogScaledCoeff p f hf (k + 1) : ℤ_[p]) • u ^ (k + 1)

lemma ltLogPartialAmax_cauchy (f : ℕ) (hf : 1 ≤ f) (u : Amax (p := p)) :
    ∀ {m n : ℕ}, m ≤ n →
      ltLogPartialAmax f hf u (2 * m + 2) ≡ ltLogPartialAmax f hf u (2 * n + 2)
        [SMOD (Ideal.span {(p : Amax)} ^ m • (⊤ : Submodule Amax Amax))] := by
  intro m n hmn
  rw [smul_eq_mul, Ideal.mul_top, SModEq.sub_mem, ltLogPartialAmax, ltLogPartialAmax]
  rw [← neg_sub, neg_mem_iff]
  have hle : 2 * m + 2 ≤ 2 * n + 2 := by omega
  have hsub : (∑ k ∈ Finset.range (2 * n + 2),
        (ltLogScaledCoeff p f hf (k + 1) : ℤ_[p]) • u ^ (k + 1)) -
      (∑ k ∈ Finset.range (2 * m + 2),
        (ltLogScaledCoeff p f hf (k + 1) : ℤ_[p]) • u ^ (k + 1)) =
      ∑ k ∈ Finset.Ico (2 * m + 2) (2 * n + 2),
        (ltLogScaledCoeff p f hf (k + 1) : ℤ_[p]) • u ^ (k + 1) := by
    rw [← Finset.sum_range_add_sum_Ico _ hle, add_sub_cancel_left]
  rw [hsub]
  refine Ideal.sum_mem _ fun k hk => ?_
  rw [Finset.mem_Ico] at hk
  obtain ⟨c, hc⟩ := p_pow_dvd_ltLogScaledCoeff (p := p) f hf (m := m) (k := k + 1) (by omega)
  rw [hc, Algebra.smul_def, map_mul, map_pow, map_natCast, mul_assoc, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton]
  exact dvd_mul_right _ _

/-- Evaluation of `ltLog` at `p * u ∈ Amax` as the `p`-adic limit of `ltLogPartialAmax f hf u (2*n + 2)`. -/
def evalLtLogAmax (f : ℕ) (hf : 1 ≤ f) (u : Amax (p := p)) : Amax :=
  ((inferInstance : IsAdicComplete (Ideal.span {(p : Amax)}) Amax).toIsPrecomplete.prec
    (ltLogPartialAmax_cauchy f hf u)).choose

lemma evalLtLogAmax_sub_partial_mem (f : ℕ) (hf : 1 ≤ f) (u : Amax (p := p)) {m N : ℕ}
    (hN : 2 * m + 2 ≤ N) :
    ltLogPartialAmax f hf u N - evalLtLogAmax f hf u ∈ Ideal.span {(p : Amax)} ^ m := by
  have hbase := ((inferInstance : IsAdicComplete (Ideal.span {(p : Amax)}) Amax).toIsPrecomplete.prec
    (ltLogPartialAmax_cauchy f hf u)).choose_spec m
  rw [smul_eq_mul, Ideal.mul_top, SModEq.sub_mem] at hbase
  have htail : ltLogPartialAmax f hf u N - ltLogPartialAmax f hf u (2 * m + 2) ∈
      Ideal.span {(p : Amax)} ^ m := by
    rw [ltLogPartialAmax, ltLogPartialAmax, ← Finset.sum_range_add_sum_Ico _ hN,
      add_sub_cancel_left]
    refine Ideal.sum_mem _ fun k hk => ?_
    rw [Finset.mem_Ico] at hk
    obtain ⟨c, hc⟩ := p_pow_dvd_ltLogScaledCoeff (p := p) f hf (m := m) (k := k + 1) (by omega)
    rw [hc, Algebra.smul_def, map_mul, map_pow, map_natCast, mul_assoc, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton]
    exact dvd_mul_right _ _
  have heq : ltLogPartialAmax f hf u N - evalLtLogAmax f hf u =
      (ltLogPartialAmax f hf u N - ltLogPartialAmax f hf u (2 * m + 2)) +
        (ltLogPartialAmax f hf u (2 * m + 2) - evalLtLogAmax f hf u) := by ring
  rw [heq]
  exact Ideal.add_mem _ htail hbase

/-- `evalLtLogAmax` commutes with any ring endomorphism `σ : Amax →+* Amax` (in particular
`frobEnd` and `Gp p`-action). -/
lemma map_evalLtLogAmax (f : ℕ) (hf : 1 ≤ f) (σ : Amax (p := p) →+* Amax)
    (hσZ : ∀ c : ℤ_[p], σ (algebraMap ℤ_[p] Amax c) = algebraMap ℤ_[p] Amax c)
    (u : Amax) :
    σ (evalLtLogAmax f hf u) = evalLtLogAmax f hf (σ u) := by
  have hhaus := (inferInstance : IsAdicComplete (Ideal.span {(p : Amax)}) Amax).toIsHausdorff
  apply sub_eq_zero.mp
  refine hhaus.haus _ fun m => ?_
  rw [smul_eq_mul, Ideal.mul_top, SModEq.sub_mem, sub_zero]
  have hmap_partial : σ (ltLogPartialAmax f hf u (2 * m + 2)) =
      ltLogPartialAmax f hf (σ u) (2 * m + 2) := by
    simp only [ltLogPartialAmax, map_sum, Algebra.smul_def, map_mul, map_pow, hσZ]
  have h1 : σ (ltLogPartialAmax f hf u (2 * m + 2)) - σ (evalLtLogAmax f hf u) ∈
      Ideal.span {(p : Amax)} ^ m := by
    have hmem := evalLtLogAmax_sub_partial_mem f hf u (le_refl (2 * m + 2))
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hmem ⊢
    rcases hmem with ⟨c, hc⟩
    have hm := congrArg σ hc
    rw [map_sub, map_mul, map_pow, map_natCast] at hm
    exact ⟨σ c, hm⟩
  have h2 := evalLtLogAmax_sub_partial_mem f hf (σ u) (le_refl (2 * m + 2))
  have heq : σ (evalLtLogAmax f hf u) - evalLtLogAmax f hf (σ u) =
      (ltLogPartialAmax f hf (σ u) (2 * m + 2) - evalLtLogAmax f hf (σ u)) -
        (σ (ltLogPartialAmax f hf u (2 * m + 2)) - σ (evalLtLogAmax f hf u)) := by
    rw [hmap_partial]; ring
  rw [heq]
  exact Ideal.sub_mem _ h2 h1

/-- Factorization `p^2 * evalLtLogAmax f hf u = (p * u) * (p^2 + (p * u) * R)` in `Amax`,
used for both nonvanishing in `BdRPlus` and Galois divisibility by `y_t²`. -/
lemma p_sq_mul_evalLtLogAmax_eq (f : ℕ) (hf : 1 ≤ f) (u : Amax (p := p)) :
    ∃ R : Amax, (p : Amax) ^ 2 * evalLtLogAmax f hf u =
      (p : Amax) * u * ((p : Amax) ^ 2 + (p : Amax) * u * R) := by
  let Rpart : ℕ → Amax := fun N =>
    ∑ k ∈ Finset.range N, (ltLogScaledCoeff p f hf (k + 2) : ℤ_[p]) • u ^ k
  have hRcauchy : ∀ {m n : ℕ}, m ≤ n →
      Rpart (2 * m + 2) ≡ Rpart (2 * n + 2)
        [SMOD (Ideal.span {(p : Amax)} ^ m • (⊤ : Submodule Amax Amax))] := by
    intro m n hmn
    rw [smul_eq_mul, Ideal.mul_top, SModEq.sub_mem, ← neg_sub, neg_mem_iff]
    have hle : 2 * m + 2 ≤ 2 * n + 2 := by omega
    have hsub : Rpart (2 * n + 2) - Rpart (2 * m + 2) =
        ∑ k ∈ Finset.Ico (2 * m + 2) (2 * n + 2),
          (ltLogScaledCoeff p f hf (k + 2) : ℤ_[p]) • u ^ k := by
      simp only [Rpart]
      rw [← Finset.sum_range_add_sum_Ico _ hle, add_sub_cancel_left]
    rw [hsub]
    refine Ideal.sum_mem _ fun k hk => ?_
    rw [Finset.mem_Ico] at hk
    obtain ⟨c, hc⟩ := p_pow_dvd_ltLogScaledCoeff (p := p) f hf (m := m) (k := k + 2) (by omega)
    rw [hc, Algebra.smul_def, map_mul, map_pow, map_natCast, mul_assoc, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton]
    exact dvd_mul_right _ _
  obtain ⟨R, hR⟩ := (inferInstance : IsAdicComplete (Ideal.span {(p : Amax)}) Amax).toIsPrecomplete.prec
    hRcauchy
  refine ⟨R, ?_⟩
  have hhaus := (inferInstance : IsAdicComplete (Ideal.span {(p : Amax)}) Amax).toIsHausdorff
  apply sub_eq_zero.mp
  refine hhaus.haus _ fun m => ?_
  rw [smul_eq_mul, Ideal.mul_top, SModEq.sub_mem, sub_zero]
  have hpartial_rel : (p : Amax) ^ 2 * ltLogPartialAmax f hf u (2 * m + 3) =
      (p : Amax) * u * ((p : Amax) ^ 2 + (p : Amax) * u * Rpart (2 * m + 2)) := by
    rw [ltLogPartialAmax, Finset.sum_range_succ', pow_one, ltLogScaledCoeff_one]
    have hsum_eq : (p : Amax) ^ 2 *
        (∑ k ∈ Finset.range (2 * m + 2), (ltLogScaledCoeff p f hf (k + 2) : ℤ_[p]) • u ^ (k + 2)) =
        ((p : Amax) * u) * ((p : Amax) * u * Rpart (2 * m + 2)) := by
      simp only [Rpart, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Algebra.smul_def, Algebra.smul_def, pow_succ, pow_succ]
      ring
    rw [mul_add, hsum_eq, Algebra.smul_def, map_natCast]
    ring
  have h1 : (p : Amax) ^ 2 * evalLtLogAmax f hf u - (p : Amax) ^ 2 * ltLogPartialAmax f hf u (2 * m + 3) ∈
      Ideal.span {(p : Amax)} ^ m := by
    rw [← mul_sub, ← neg_sub]
    exact Ideal.mul_mem_left _ _ (Submodule.neg_mem _
      (evalLtLogAmax_sub_partial_mem f hf u (by omega : 2 * m + 2 ≤ 2 * m + 3)))
  have h2 : Rpart (2 * m + 2) - R ∈ Ideal.span {(p : Amax)} ^ m := by
    have hm := hR m
    rwa [smul_eq_mul, Ideal.mul_top, SModEq.sub_mem] at hm
  have heq : (p : Amax) ^ 2 * evalLtLogAmax f hf u -
      (p : Amax) * u * ((p : Amax) ^ 2 + (p : Amax) * u * R) =
      ((p : Amax) ^ 2 * evalLtLogAmax f hf u - (p : Amax) ^ 2 * ltLogPartialAmax f hf u (2 * m + 3)) +
        ((p : Amax) * u) * ((p : Amax) * u) * (Rpart (2 * m + 2) - R) := by
    rw [hpartial_rel]; ring
  rw [heq]
  exact Ideal.add_mem _ h1 (Ideal.mul_mem_left _ _ h2)

/-- Functional equation in `Amax`: `evalLtLogAmax f hf (p * u + p^(p^f - 1) * u^(p^f)) = p * evalLtLogAmax f hf u`. -/
theorem evalLtLogAmax_ltPoly (f : ℕ) (hf : 1 ≤ f) (u : Amax (p := p)) :
    evalLtLogAmax f hf ((p : Amax) * u + (p : Amax) ^ (p ^ f - 1) * u ^ (p ^ f)) =
      (p : Amax) * evalLtLogAmax f hf u := by
  have hq : 2 ≤ p ^ f := two_le_prime_pow hf
  set u' : Amax := (p : Amax) * u + (p : Amax) ^ (p ^ f - 1) * u ^ (p ^ f)
  have hu'_mul : (p : Amax) * u' = (p : Amax) * ((p : Amax) * u) + ((p : Amax) * u) ^ (p ^ f) := by
    simp only [u', mul_add, mul_pow]
    congr 1
    rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega)]
  have hhaus := (inferInstance : IsAdicComplete (Ideal.span {(p : Amax)}) Amax).toIsHausdorff
  apply sub_eq_zero.mp
  refine hhaus.haus _ fun m => ?_
  rw [smul_eq_mul, Ideal.mul_top, SModEq.sub_mem, sub_zero]
  -- Choose `r = m + 3` and `K = p ^ r`, so `K - 1 ≥ 2 * m + 2`, `K - r ≥ m`, and `p ^ r * LK ∈ ℤ_[p][X]`
  let r : ℕ := m + 3
  let K : ℕ := p ^ r
  have h2r : 2 * m + 3 ≤ 2 ^ r := by
    have := two_mul_le_two_pow (v := m + 3) (by omega)
    change 2 * m + 3 ≤ 2 ^ (m + 3)
    omega
  have hK_ge : 2 * m + 3 ≤ K := h2r.trans (Nat.pow_le_pow_left hp.out.two_le r)
  have hK_sub_r : m ≤ K - r := by omega
  let LK : Polynomial ℚ_[p] := (ltLog p f hf).trunc K
  have hLK_int : ∀ j : ℕ, ‖(p : ℚ_[p]) ^ r * LK.coeff j‖ ≤ 1 := by
    intro j
    rw [PowerSeries.coeff_trunc]
    split_ifs with hj
    · cases j with
      | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff]
      | succ j' =>
        rw [norm_mul, norm_pow]
        have h1 := norm_ltLog_coeff_le (p := p) f hf j'
        have hp_norm : ‖(p : ℚ_[p])‖ = (p : ℝ)⁻¹ := Padic.norm_p
        have hk_norm : ‖((j' + 1 : ℕ) : ℚ_[p])‖ = (p : ℝ) ^ (-(padicValNat p (j' + 1) : ℤ)) :=
          (Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j'))).trans (by
            congr 2; exact Padic.valuation_natCast (j' + 1))
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.pos
        have hinv : ‖((j' + 1 : ℕ) : ℚ_[p])‖⁻¹ = (p : ℝ) ^ padicValNat p (j' + 1) := by
          rw [hk_norm, zpow_neg, inv_inv, zpow_natCast]
        have hv_lt : padicValNat p (j' + 1) ≤ r := by
          have hdvd : p ^ padicValNat p (j' + 1) ∣ j' + 1 := pow_padicValNat_dvd
          have hle : p ^ padicValNat p (j' + 1) ≤ j' + 1 := Nat.le_of_dvd (Nat.succ_pos j') hdvd
          have hlt : p ^ padicValNat p (j' + 1) < p ^ r := lt_of_le_of_lt hle hj
          exact ((Nat.pow_lt_pow_iff_right hp.out.one_lt).mp hlt).le
        calc ‖(p : ℚ_[p])‖ ^ r * ‖(ltLog p f hf).coeff (j' + 1)‖
            ≤ ‖(p : ℚ_[p])‖ ^ r * ‖((j' + 1 : ℕ) : ℚ_[p])‖⁻¹ :=
              mul_le_mul_of_nonneg_left h1 (pow_nonneg (norm_nonneg _) _)
          _ = (p : ℝ)⁻¹ ^ r * (p : ℝ) ^ padicValNat p (j' + 1) := by rw [hp_norm, hinv]
          _ ≤ (p : ℝ)⁻¹ ^ r * (p : ℝ) ^ r := by gcongr; exact_mod_cast hp.out.one_le
          _ = 1 := by rw [← mul_pow, inv_mul_cancel₀ hp_pos.ne', one_pow]
    · simp
  -- Lift `p^r * LK` to `LK_Z : Polynomial ℤ_[p]`
  let coeffZ : ℕ → ℤ_[p] := fun j => ⟨(p : ℚ_[p]) ^ r * LK.coeff j, hLK_int j⟩
  let LK_Z : Polynomial ℤ_[p] :=
    ∑ j ∈ Finset.range K, Polynomial.C (coeffZ j) * Polynomial.X ^ j
  have hLK_Z_map : LK_Z.map (algebraMap ℤ_[p] ℚ_[p]) = Polynomial.C ((p : ℚ_[p]) ^ r) * LK := by
    apply Polynomial.ext; intro j
    rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
    simp only [LK_Z, Polynomial.finsetSum_coeff]
    by_cases hj : j < K
    · rw [Finset.sum_eq_single j]
      · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_left rfl, mul_one]
        rfl
      · intro i _ hij
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right hij.symm, mul_zero]
      · intro hnot; exact absurd (Finset.mem_range.mpr hj) hnot
    · rw [Finset.sum_eq_zero]
      · rw [map_zero, PowerSeries.coeff_trunc, ite_eq_right hj, mul_zero]
      · intro i hi
        have hij : i ≠ j := by
          have := Finset.mem_range.mp hi; omega
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right hij.symm, mul_zero]
  -- `diffZ := LK_Z.comp (ltPoly ℤ_[p] p (p^f)) - C p * LK_Z` is divisible by `X ^ K` in `ℤ_[p][X]`.
  let diffZ : Polynomial ℤ_[p] :=
    LK_Z.comp (ltPoly ℤ_[p] (p : ℤ_[p]) (p ^ f)) - Polynomial.C (p : ℤ_[p]) * LK_Z
  have hXK_dvd : Polynomial.X ^ K ∣ diffZ := by
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd
    -- Check via injective `algebraMap ℤ_[p] ℚ_[p]` using `ltLog_subst_ltSeries`.
    apply (IsFractionRing.injective ℤ_[p] ℚ_[p])
    rw [map_zero, ← Polynomial.coeff_map]
    have hdiff_map : diffZ.map (algebraMap ℤ_[p] ℚ_[p]) =
        Polynomial.C ((p : ℚ_[p]) ^ r) *
          (LK.comp (ltPoly ℚ_[p] (p : ℚ_[p]) (p ^ f)) - Polynomial.C (p : ℚ_[p]) * LK) := by
      simp only [diffZ, Polynomial.map_sub, Polynomial.map_comp, Polynomial.map_mul,
        Polynomial.map_C, hLK_Z_map]
      have hlt_map : (ltPoly ℤ_[p] (p : ℤ_[p]) (p ^ f)).map (algebraMap ℤ_[p] ℚ_[p]) =
          ltPoly ℚ_[p] (p : ℚ_[p]) (p ^ f) := by simp [ltPoly]
      rw [hlt_map, Polynomial.mul_comp, Polynomial.C_comp, map_natCast]
      ring
    rw [hdiff_map, Polynomial.coeff_C_mul]
    suffices h0 : (LK.comp (ltPoly ℚ_[p] (p : ℚ_[p]) (p ^ f)) - Polynomial.C (p : ℚ_[p]) * LK).coeff d = 0 by
      rw [h0, mul_zero]
    -- Compare in `PowerSeries ℚ_[p]` with `ltLog.subst (ltSeries) = p • ltLog`
    rw [← Polynomial.coeff_coe, Polynomial.coe_sub, map_sub]
    have hlt0 : (ltPoly ℚ_[p] (p : ℚ_[p]) (p ^ f)).eval 0 = 0 := by
      simp [ltPoly_eval, zero_pow (pow_ne_zero f hp.out.ne_zero)]
    rw [polynomial_coe_comp_eq_subst LK _ hlt0, ← ltSeries_eq_ltPoly]
    have hsubQ : PowerSeries.HasSubst (ltSeries ℚ_[p] (p : ℚ_[p]) (p ^ f)) :=
      ltSeries_hasSubst (by omega)
    have hL : PowerSeries.coeff d ((LK : PowerSeries ℚ_[p]).subst (ltSeries ℚ_[p] (p : ℚ_[p]) (p ^ f))) =
        PowerSeries.coeff d ((ltLog p f hf).subst (ltSeries ℚ_[p] (p : ℚ_[p]) (p ^ f))) := by
      rw [PowerSeries.coeff_subst' hsubQ, PowerSeries.coeff_subst' hsubQ]
      refine finsum_congr fun j => ?_
      by_cases hj : j < K
      · rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc, ite_eq_left hj]
      · have hord : (j : ENat) ≤ PowerSeries.order ((ltSeries ℚ_[p] (p : ℚ_[p]) (p ^ f)) ^ j) :=
          PowerSeries.le_order_pow_of_constantCoeff_eq_zero j (ltSeries_constantCoeff (by omega))
        have hc0 : PowerSeries.coeff d ((ltSeries ℚ_[p] (p : ℚ_[p]) (p ^ f)) ^ j) = 0 :=
          PowerSeries.coeff_of_lt_order _ (lt_of_lt_of_le (Nat.cast_lt.mpr (by omega)) hord)
        simp [hc0]
    have hR : PowerSeries.coeff d ((Polynomial.C (p : ℚ_[p]) * LK : Polynomial ℚ_[p]) : PowerSeries ℚ_[p]) =
        PowerSeries.coeff d ((p : ℚ_[p]) • ltLog p f hf) := by
      rw [Polynomial.coe_mul, Polynomial.coe_C, ← PowerSeries.smul_eq_C_mul, map_smul, map_smul,
        Polynomial.coeff_coe, PowerSeries.coeff_trunc, ite_eq_left hd]
    rw [hL, hR, ltLog_subst_ltSeries f hf, sub_self]
  -- Evaluate `diffZ = X^K * Q` at `p * u` in `Amax`, and identify with `p^r * (ltLogPartialAmax u' (K-1) - p * ltLogPartialAmax u (K-1))`
  rcases hXK_dvd with ⟨Q, hQ⟩
  have heval_LK : ∀ w : Amax, Polynomial.aeval ((p : Amax) * w) LK_Z =
      (p : Amax) ^ r * ltLogPartialAmax f hf w (K - 1) := by
    intro w
    simp only [LK_Z, map_sum]
    have hK_pos : 1 ≤ K := Nat.one_le_pow r p hp.out.pos
    have hK_eq : K = (K - 1) + 1 := (Nat.sub_add_cancel hK_pos).symm
    conv_lhs => rw [hK_eq, Finset.sum_range_succ']
    have hc0 : coeffZ 0 = 0 := by
      apply Subtype.ext
      change (p : ℚ_[p]) ^ r * LK.coeff 0 = 0
      simp [LK, PowerSeries.coeff_trunc, show 0 < K by omega,
        PowerSeries.coeff_zero_eq_constantCoeff]
    rw [hc0, map_zero, zero_mul, map_zero, add_zero, ltLogPartialAmax, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_lt : j + 1 < K := by
      have := Finset.mem_range.mp hj; omega
    have hcoeff_eq : coeffZ (j + 1) * (p : ℤ_[p]) ^ (j + 1) =
        (p : ℤ_[p]) ^ r * ltLogScaledCoeff p f hf (j + 1) := by
      apply Subtype.ext
      change ((p : ℚ_[p]) ^ r * LK.coeff (j + 1)) * (p : ℚ_[p]) ^ (j + 1) =
        (p : ℚ_[p]) ^ r * ((ltLogScaledCoeff p f hf (j + 1) : ℤ_[p]) : ℚ_[p])
      rw [ltLogScaledCoeff_coe, PowerSeries.coeff_trunc, ite_eq_left hj_lt]
      ring
    have hmap := congrArg (algebraMap ℤ_[p] Amax) hcoeff_eq
    rw [map_mul, map_mul, map_pow, map_pow, map_natCast] at hmap
    rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, mul_pow, ← mul_assoc, hmap,
      Algebra.smul_def, mul_assoc]
  have hdiff_eval : (p : Amax) ^ r *
      (ltLogPartialAmax f hf u' (K - 1) - (p : Amax) * ltLogPartialAmax f hf u (K - 1)) =
      (p : Amax) ^ K * (u ^ K * Polynomial.aeval ((p : Amax) * u) Q) := by
    have h1 := congrArg (Polynomial.aeval ((p : Amax) * u)) hQ
    simp only [diffZ, map_sub, Polynomial.aeval_comp, map_mul, map_pow,
      Polynomial.aeval_X, map_natCast] at h1
    have hlt_eval : Polynomial.aeval ((p : Amax) * u) (ltPoly ℤ_[p] (p : ℤ_[p]) (p ^ f)) =
        (p : Amax) * u' := by
      simp only [ltPoly, map_add, map_mul, Polynomial.aeval_X, map_pow, map_natCast]
      exact hu'_mul.symm
    rw [hlt_eval, heval_LK u', heval_LK u, mul_pow] at h1
    linear_combination h1
  -- Cancel `p ^ r` using `Amax.p_mem_nonZeroDivisors`
  have hcancel : ltLogPartialAmax f hf u' (K - 1) - (p : Amax) * ltLogPartialAmax f hf u (K - 1) =
      (p : Amax) ^ (K - r) * (u ^ K * Polynomial.aeval ((p : Amax) * u) Q) := by
    have hpow : (p : Amax) ^ K = (p : Amax) ^ r * (p : Amax) ^ (K - r) := by
      rw [← pow_add, Nat.add_sub_of_le (by omega : r ≤ K)]
    rw [hpow, mul_assoc] at hdiff_eval
    have hreg : (p : Amax) ^ r ∈ nonZeroDivisors Amax :=
      Submonoid.pow_mem (nonZeroDivisors Amax) (Amax.p_mem_nonZeroDivisors (p := p)) r
    exact (mem_nonZeroDivisors_iff_left.mp hreg)
      (ltLogPartialAmax f hf u' (K - 1) - (p : Amax) * ltLogPartialAmax f hf u (K - 1) -
        (p : Amax) ^ (K - r) * (u ^ K * Polynomial.aeval ((p : Amax) * u) Q))
      (by rw [mul_sub, hdiff_eval, sub_self]) |> sub_eq_zero.mp
  have hmid : ltLogPartialAmax f hf u' (K - 1) - (p : Amax) * ltLogPartialAmax f hf u (K - 1) ∈
      Ideal.span {(p : Amax)} ^ m := by
    rw [hcancel]
    exact Ideal.pow_le_pow_right hK_sub_r
      (by rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]; exact dvd_mul_right _ _)
  have hK1 : 2 * m + 2 ≤ K - 1 := by omega
  have hA := evalLtLogAmax_sub_partial_mem f hf u' hK1
  have hB := evalLtLogAmax_sub_partial_mem f hf u hK1
  have heq : evalLtLogAmax f hf u' - (p : Amax) * evalLtLogAmax f hf u =
      (ltLogPartialAmax f hf u' (K - 1) - (p : Amax) * ltLogPartialAmax f hf u (K - 1)) -
        (ltLogPartialAmax f hf u' (K - 1) - evalLtLogAmax f hf u') +
        (p : Amax) * (ltLogPartialAmax f hf u (K - 1) - evalLtLogAmax f hf u) := by ring
  rw [heq]
  exact Ideal.add_mem _ (Ideal.sub_mem _ hmid hA) (Ideal.mul_mem_left _ _ hB)

/-! ### The Coleman period `colemanPeriod f t ∈ Amax` -/

/-- Since `xi ∣ colemanLift f t` in `Ainf` and `p * xiDivP = xi` in `Amax`, we have
`colemanLift f t = p * colemanQuot f t` in `Amax`. -/
def colemanQuot (f : ℕ+) (t : LTTateModule p f.val) : Amax :=
  Amax.xiDivP * algebraMap Ainf Amax (xi_dvd_colemanLift f t).choose

lemma p_mul_colemanQuot (f : ℕ+) (t : LTTateModule p f.val) :
    (p : Amax) * colemanQuot f t = algebraMap Ainf Amax (colemanLift f t) := by
  rw [colemanQuot, ← mul_assoc, p_mul_X, ← map_mul, ← (xi_dvd_colemanLift f t).choose_spec]

/-- The **Lubin–Tate Coleman period** `t_LT = ltLog(y_t) ∈ Amax`. -/
def colemanPeriod (f : ℕ+) (t : LTTateModule p f.val) : Amax :=
  evalLtLogAmax f.val f.pos (colemanQuot f t)

/-- Helper: `(frobEnd ^ r) x = frobEnd^[r] x` for `x : Amax`. -/
private lemma frobEnd_pow_apply_Amax (r : ℕ) (x : Amax (p := p)) :
    (frobEnd (A := Amax) ^ r) x = frobEnd^[r] x := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [pow_succ', RingHom.coe_mul, Function.comp_apply, ih, Function.iterate_succ_apply']

/-- **Frobenius law for the Coleman period**: `φ^f(t_LT) = p * t_LT` in `Amax`. -/
theorem frobEnd_colemanPeriod (f : ℕ+) (t : LTTateModule p f.val) :
    frobEnd^[f.val] (colemanPeriod f t) = (p : Amax) * colemanPeriod f t := by
  have hq : 2 ≤ p ^ f.val := two_le_prime_pow f.pos
  rw [colemanPeriod, ← frobEnd_pow_apply_Amax]
  have hZ : ∀ c : ℤ_[p], (frobEnd (A := Amax) ^ f.val) (algebraMap ℤ_[p] Amax c) =
      algebraMap ℤ_[p] Amax c := by
    intro c
    rw [frobEnd_pow_apply_Amax]
    induction f.val with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      change ((Multiplicative.ofAdd 1, 1) : FrobGal) • algebraMap ℤ_[p] Amax c = _
      rw [Algebra.algebraMap_eq_smul_one, smul_comm, smul_one]
  rw [map_evalLtLogAmax f.val f.pos (frobEnd (A := Amax) ^ f.val) hZ (colemanQuot f t)]
  -- Show `(frobEnd ^ f) (colemanQuot f t) = p * u + p^(q-1) * u^q` by cancelling `p`
  have hq_frob : (frobEnd (A := Amax) ^ f.val) (colemanQuot f t) =
      (p : Amax) * colemanQuot f t + (p : Amax) ^ (p ^ f.val - 1) * (colemanQuot f t) ^ (p ^ f.val) := by
    have hmul : (p : Amax) * (frobEnd (A := Amax) ^ f.val) (colemanQuot f t) =
        (p : Amax) * ((p : Amax) * colemanQuot f t +
          (p : Amax) ^ (p ^ f.val - 1) * (colemanQuot f t) ^ (p ^ f.val)) := by
      have h1 : (p : Amax) * (frobEnd (A := Amax) ^ f.val) (colemanQuot f t) =
          (frobEnd (A := Amax) ^ f.val) ((p : Amax) * colemanQuot f t) := by
        rw [map_mul, map_natCast]
      rw [h1, p_mul_colemanQuot, frobEnd_pow_apply_Amax]
      -- `frobEnd^[f]` commutes with `algebraMap Ainf Amax`
      have halg : ∀ (r : ℕ) (a : Ainf), frobEnd^[r] (algebraMap Ainf Amax a) =
          algebraMap Ainf Amax (frobEnd^[r] a) := by
        intro r
        induction r with
        | zero => intro a; rfl
        | succ r ih =>
          intro a
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, frobEnd_algebraMap]
      rw [halg, frobEnd_colemanLift, map_add, map_mul, map_pow, map_natCast, ← p_mul_colemanQuot,
        mul_add, mul_pow]
      have hpq : (p : Amax) * ((p : Amax) ^ (p ^ f.val - 1) * (colemanQuot f t) ^ (p ^ f.val)) =
          (p : Amax) ^ (p ^ f.val) * (colemanQuot f t) ^ (p ^ f.val) := by
        rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega)]
      rw [hpq]
    exact (mem_nonZeroDivisors_iff_left.mp (Amax.p_mem_nonZeroDivisors (p := p)))
      ((frobEnd (A := Amax) ^ f.val) (colemanQuot f t) -
        ((p : Amax) * colemanQuot f t +
          (p : Amax) ^ (p ^ f.val - 1) * (colemanQuot f t) ^ (p ^ f.val)))
      (by rw [mul_sub, hmul, sub_self]) |> sub_eq_zero.mp
  rw [hq_frob]
  exact evalLtLogAmax_ltPoly f.val f.pos (colemanQuot f t)

/-- **Galois law for the Coleman period**: `g • t_LT = χ_LT(g) * t_LT` in `Amax`. -/
theorem gal_colemanPeriod {Γ : Type*} [Group Γ] [OverGp Γ p] (f : ℕ+)
    (hfix : ∀ (g : Γ) (r : WittFq f), toGp g • wittFqEmb f r = wittFqEmb f r)
    {t : LTTateModule p f.val} (ht1 : t.seq 1 ≠ 0) (g : Γ) :
    toGp g • colemanPeriod f t =
      algebraMap Ainf Amax (algebraMap (WittFq f) Ainf (ltCharWitt f hfix t ht1 g : WittFq f)) *
        colemanPeriod f t := by
  have hq : 2 ≤ p ^ f.val := two_le_prime_pow f.pos
  set y : Amax := algebraMap Ainf Amax (colemanLift f t)
  set a : WittFq f := (ltCharWitt f hfix t ht1 g : WittFq f)
  set aAmax : Amax := algebraMap Ainf Amax (algebraMap (WittFq f) Ainf a)
  set tLT : Amax := colemanPeriod f t
  set δ : Amax := (p : Amax) ^ 2 * (toGp g • tLT - aAmax * tLT)
  -- `frobEnd^[f] aAmax = aAmax` (since `a ∈ WittFq f` is fixed by `φ^f`)
  have hfrob_a : frobEnd^[f.val] aAmax = aAmax := by
    have halg : ∀ (r : ℕ) (z : Ainf), frobEnd^[r] (algebraMap Ainf Amax z) =
        algebraMap Ainf Amax (frobEnd^[r] z) := by
      intro r
      induction r with
      | zero => intro z; rfl
      | succ r ih => intro z; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, frobEnd_algebraMap]
    rw [halg]
    congr 1
    apply WittVector.ext; intro n
    have hfrob_coeff : ∀ (r : ℕ) (z : Ainf),
        (frobEnd^[r] z).coeff n = (z.coeff n) ^ (p ^ r) := by
      intro r
      induction r with
      | zero => intro z; simp
      | succ r ih =>
        intro z
        rw [Function.iterate_succ_apply', frobEnd_eq_frobenius, WittVector.coeff_frobenius_charP,
          ih, pow_succ, pow_mul]
    rw [hfrob_coeff]
    change ((a.coeff n : OFlat)) ^ (p ^ f.val) = (a.coeff n : OFlat)
    exact (a.coeff n).2
  -- `φ^f(δ) = p * δ`
  have hfrob_δ : frobEnd^[f.val] δ = (p : Amax) * δ := by
    have hpow := frobEnd_pow_apply_Amax f.val
    have hcomm : frobEnd^[f.val] (toGp g • tLT) = toGp g • frobEnd^[f.val] tLT := by
      clear hpow hfrob_a
      induction f.val with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, smul_frobEnd]
    have hgp : toGp g • (p : Amax) = (p : Amax) :=
      map_natCast (MulSemiringAction.toRingHom (Gp p) Amax (toGp g)) p
    rw [← hpow]
    change (frobEnd (A := Amax) ^ f.val) ((p : Amax) ^ 2 * (toGp g • tLT - aAmax * tLT)) = _
    rw [map_mul, map_pow, map_natCast, map_sub, map_mul, hpow, hpow, hpow, hfrob_a, hcomm,
      frobEnd_colemanPeriod, smul_mul', hgp]
    ring
  -- `y ^ 2 ∣ δ` in `Amax`
  have hy2_dvd : y ^ 2 ∣ δ := by
    obtain ⟨R, hR⟩ := p_sq_mul_evalLtLogAmax_eq f.val f.pos (colemanQuot f t)
    rw [p_mul_colemanQuot] at hR
    have ht_eq : (p : Amax) ^ 2 * tLT = y * ((p : Amax) ^ 2 + y * R) := hR
    have hgp : toGp g • (p : Amax) = (p : Amax) :=
      map_natCast (MulSemiringAction.toRingHom (Gp p) Amax (toGp g)) p
    have hgt_eq : (p : Amax) ^ 2 * (toGp g • tLT) =
        (toGp g • y) * ((p : Amax) ^ 2 + (toGp g • y) * (toGp g • R)) := by
      have h := congrArg (toGp g • ·) ht_eq
      simpa [smul_mul', smul_add, smul_pow', hgp] using h
    obtain ⟨dInf, hdInf⟩ := colemanLift_sq_dvd_gal_sub f hfix ht1 g
    have hgy : toGp g • y = aAmax * y + y ^ 2 * algebraMap Ainf Amax dInf := by
      have h := congrArg (algebraMap Ainf Amax) hdInf
      rw [map_sub, map_mul, map_mul, map_pow] at h
      have hsm : algebraMap Ainf Amax (toGp g • colemanLift f t) = toGp g • y := by
        symm
        change toGp g • algebraMap Ainf Amax (colemanLift f t) = _
        rw [Algebra.algebraMap_eq_smul_one, smul_distrib_smul, smul_one,
          ← Algebra.algebraMap_eq_smul_one]
      rw [hsm] at h
      linear_combination h
    refine ⟨(p : Amax) ^ 2 * algebraMap Ainf Amax dInf +
        (aAmax + y * algebraMap Ainf Amax dInf) ^ 2 * (toGp g • R) - aAmax * R, ?_⟩
    have hδ_eq : δ = (p : Amax) ^ 2 * (toGp g • tLT) - aAmax * ((p : Amax) ^ 2 * tLT) := by
      simp only [δ]; ring
    rw [hδ_eq, hgt_eq, ht_eq, hgy]
    ring
  -- `p * y ∣ φ^f(y)` in `Amax`
  have hpy_dvd : (p : Amax) * y ∣ frobEnd^[f.val] y := by
    have halg : ∀ (r : ℕ) (z : Ainf), frobEnd^[r] (algebraMap Ainf Amax z) =
        algebraMap Ainf Amax (frobEnd^[r] z) := by
      intro r
      induction r with
      | zero => intro z; rfl
      | succ r ih => intro z; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, frobEnd_algebraMap]
    rw [halg, frobEnd_colemanLift, map_add, map_mul, map_pow, map_natCast]
    refine ⟨1 + (p : Amax) ^ (p ^ f.val - 2) * (colemanQuot f t) ^ (p ^ f.val - 1), ?_⟩
    have hyq : y ^ (p ^ f.val) = y * ((p : Amax) * colemanQuot f t) ^ (p ^ f.val - 1) := by
      rw [p_mul_colemanQuot, ← pow_succ', Nat.sub_add_cancel (by omega)]
    rw [hyq, mul_pow, mul_add, mul_one]
    congr 1
    have hpow : (p : Amax) ^ (p ^ f.val - 1) = (p : Amax) * (p : Amax) ^ (p ^ f.val - 2) := by
      rw [← pow_succ']
      congr 1
      omega
    rw [hpow]
    ring
  -- By induction on `n`, `p ^ n * y ^ 2 ∣ δ`
  have h_dvd : ∀ n : ℕ, (p : Amax) ^ n * y ^ 2 ∣ δ := by
    intro n
    induction n with
    | zero => simpa using hy2_dvd
    | succ n ih =>
      rcases ih with ⟨z, hz⟩
      rcases hpy_dvd with ⟨v, hv⟩
      refine ⟨v ^ 2 * frobEnd^[f.val] z, ?_⟩
      apply sub_eq_zero.mp
      apply mem_nonZeroDivisors_iff_left.mp (Amax.p_mem_nonZeroDivisors (p := p))
      have h1 := congrArg (frobEnd (A := Amax) ^ f.val) hz
      rw [frobEnd_pow_apply_Amax, hfrob_δ, map_mul, map_mul, map_pow, map_pow, map_natCast,
        frobEnd_pow_apply_Amax, frobEnd_pow_apply_Amax, hv] at h1
      rw [mul_sub, h1]
      ring
  have hδ0 : δ = 0 := by
    have hhaus := (inferInstance : IsAdicComplete (Ideal.span {(p : Amax)}) Amax).toIsHausdorff
    refine hhaus.haus δ fun n => ?_
    rw [smul_eq_mul, Ideal.mul_top, SModEq.sub_mem, sub_zero, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton]
    exact dvd_of_mul_right_dvd (h_dvd n)
  have hp2_reg : (p : Amax) ^ 2 ∈ nonZeroDivisors Amax :=
    Submonoid.pow_mem (nonZeroDivisors Amax) (Amax.p_mem_nonZeroDivisors (p := p)) 2
  exact sub_eq_zero.mp ((mem_nonZeroDivisors_iff_left.mp hp2_reg) _ hδ0)

/-- `colemanPeriod f t` is nonzero in `Amax` (when `t.seq 1 ≠ 0`), proved by mapping
`p^2 * t_LT = y * (p^2 + y * R)` into `BdRPlus`. -/
theorem colemanPeriod_ne_zero (f : ℕ+) {t : LTTateModule p f.val} (ht1 : t.seq 1 ≠ 0) :
    colemanPeriod f t ≠ 0 := by
  intro h0
  obtain ⟨R, hR⟩ := p_sq_mul_evalLtLogAmax_eq f.val f.pos (colemanQuot f t)
  rw [p_mul_colemanQuot] at hR
  change (p : Amax) ^ 2 * colemanPeriod f t = _ at hR
  rw [h0, mul_zero] at hR
  have hBdR := congrArg (algebraMap Amax BdRPlus) hR
  rw [map_zero, map_mul, map_add, map_pow, map_natCast, map_mul] at hBdR
  -- `algebraMap Ainf BdRPlus (colemanLift f t) ≠ 0`
  have hy_ne : algebraMap Amax BdRPlus (algebraMap Ainf Amax (colemanLift f t)) ≠ 0 := by
    rw [← IsScalarTower.algebraMap_apply Ainf Amax BdRPlus]
    intro hy0
    have hinj : Function.Injective (algebraMap Ainf BdRPlus) := by
      intro x₁ x₂ h
      rw [IsScalarTower.algebraMap_apply Ainf BPlus BdRPlus,
        IsScalarTower.algebraMap_apply Ainf BPlus BdRPlus] at h
      exact (FaithfulSMul.algebraMap_injective Ainf BPlus)
        ((FaithfulSMul.algebraMap_injective BPlus BdRPlus) h)
    exact colemanLift_ne_zero f ht1 (hinj (by simpa using hy0))
  -- `p^2 + y * R ≠ 0` in `BdRPlus` because `thetaBdR (p^2 + y * R) = p^2 ≠ 0`.
  have hfac_ne : (p : BdRPlus) ^ 2 +
      algebraMap Amax BdRPlus (algebraMap Ainf Amax (colemanLift f t)) *
        algebraMap Amax BdRPlus R ≠ 0 := by
    intro hf0
    have hth := congrArg thetaBdR hf0
    rw [map_zero, map_add, map_pow, map_natCast, map_mul,
      ← IsScalarTower.algebraMap_apply Ainf Amax BdRPlus] at hth
    have hy_th : thetaBdR (algebraMap Ainf BdRPlus (colemanLift f t)) = 0 := by
      rw [thetaBdR_eq_zero_iff]
      exact map_dvd (algebraMap Ainf BdRPlus) (xi_dvd_colemanLift f t)
    rw [hy_th, zero_mul, add_zero] at hth
    exact pow_ne_zero 2 (Nat.cast_ne_zero.mpr hp.out.ne_zero) hth
  exact mul_ne_zero hy_ne hfac_ne hBdR.symm

/-- `tPeriod` divides `colemanPeriod f t` in `BdRPlus`. -/
lemma tPeriod_dvd_colemanPeriod (f : ℕ+) (t : LTTateModule p f.val) :
    tPeriod ∣ algebraMap Amax BdRPlus (colemanPeriod f t) := by
  rw [← BdRPlus.associated_xi_tPeriod.dvd_iff_dvd_left, ← thetaBdR_eq_zero_iff]
  obtain ⟨R, hR⟩ := p_sq_mul_evalLtLogAmax_eq f.val f.pos (colemanQuot f t)
  rw [p_mul_colemanQuot] at hR
  have hth := congrArg (fun x : Amax => thetaBdR (algebraMap Amax BdRPlus x)) hR
  simp only [map_mul, map_pow, map_natCast, ← IsScalarTower.algebraMap_apply Ainf Amax BdRPlus] at hth
  have hy_th : thetaBdR (algebraMap Ainf BdRPlus (colemanLift f t)) = 0 := by
    rw [thetaBdR_eq_zero_iff]
    exact map_dvd (algebraMap Ainf BdRPlus) (xi_dvd_colemanLift f t)
  rw [hy_th, zero_mul] at hth
  exact (mul_eq_zero.mp hth).resolve_left (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hp.out.ne_zero))

/-- **Norm product relation, unitness in `Bmax`, and nonvanishing of `θ(t_LT / tPeriod)` and
`θ(φ^r(t_LT))` (`1 ≤ r < f`)**:
1. `colemanPeriod f t` is a unit in `Bmax`.
2. Writing `colemanPeriod f t = tPeriod * v₀` in `BdRPlus`, `thetaBdR v₀ ≠ 0`.
3. For every `r : Fin f.val` with `r.val ≠ 0`, `thetaBdR (φ^r(colemanPeriod f t)) ≠ 0`. -/
theorem colemanPeriod_unit_and_theta_ne_zero (f : ℕ+) {t : LTTateModule p f.val} (ht1 : t.seq 1 ≠ 0) :
    IsUnit (algebraMap Amax Bmax (colemanPeriod f t)) ∧
    (∃ v₀ : BdRPlus, algebraMap Amax BdRPlus (colemanPeriod f t) = tPeriod * v₀ ∧
      thetaBdR v₀ ≠ 0) ∧
    (∀ r : Fin f.val, r.val ≠ 0 →
      thetaBdR (algebraMap Amax BdRPlus (frobEnd^[r.val] (colemanPeriod f t))) ≠ 0) := by
  set tLT : Amax := colemanPeriod f t
  -- Norm product `T = ∏ r : Fin f, φ^r(tLT) ∈ Amax`
  let T : Amax := ∏ r : Fin f.val, frobEnd^[r.val] tLT
  -- `φ(T) = p * T`
  have hfrob_T : frobEnd T = (p : Amax) * T := by
    simp only [T, map_prod]
    have hsplit_L : (∏ r : Fin f.val, frobEnd (frobEnd^[r.val] tLT)) =
        (∏ r ∈ Finset.range f.val, frobEnd^[r + 1] tLT) := by
      rw [Fin.prod_univ_eq_prod_range (fun k => frobEnd (frobEnd^[k] tLT))]
      refine Finset.prod_congr rfl fun k _ => (Function.iterate_succ_apply' frobEnd k tLT).symm
    have hsplit_R : (∏ r : Fin f.val, frobEnd^[r.val] tLT) =
        (∏ r ∈ Finset.range f.val, frobEnd^[r] tLT) :=
      Fin.prod_univ_eq_prod_range (fun k => frobEnd^[k] tLT) f.val
    rw [hsplit_L, hsplit_R]
    have hf1 : f.val = (f.val - 1) + 1 := (Nat.sub_add_cancel f.pos).symm
    conv_lhs => rw [hf1, Finset.prod_range_succ, ← hf1, frobEnd_colemanPeriod]
    conv_rhs => rw [hf1, Finset.prod_range_succ', Function.iterate_zero_apply]
    ring
  -- `tPeriodAmax` is a unit in `Bmax`
  have h_mu_unit : IsUnit (algebraMap Ainf Bmax mu) := by
    simpa only [one_smul] using isUnit_smul_of_dvd_mu (1 : FrobGal) (dvd_refl mu)
  obtain ⟨uT, huT⟩ : IsUnit (algebraMap Amax Bmax tPeriodAmax) := by
    refine (associated_mu_mul_p_tPeriodAmax.map (algebraMap Amax Bmax)).isUnit ?_
    rw [map_mul, map_natCast, ← IsScalarTower.algebraMap_apply, ← Bmax.coe_pUnit]
    exact h_mu_unit.mul Bmax.pUnit.isUnit
  have hfrob_tPeriod : frobEnd (tPeriodAmax (p := p)) = (p : Amax) * tPeriodAmax :=
    exists_tPeriod.choose_spec.2.1
  have hfrob_Amax_Bmax : ∀ x : Amax,
      frobEnd (algebraMap Amax Bmax x) = algebraMap Amax Bmax (frobEnd x) := fun x => by
    rw [IsScalarTower.algebraMap_apply Amax BPlus Bmax, frobEnd_algebraMap, frobEnd_algebraMap]
    exact (IsScalarTower.algebraMap_apply Amax BPlus Bmax (frobEnd x)).symm
  -- Ratio `y_rat = T * uT⁻¹ ∈ Bmax` is `φ`-fixed
  let y_rat : Bmax := algebraMap Amax Bmax T * (uT⁻¹ : Bmaxˣ)
  have hy_rat_frob : frobEnd y_rat = y_rat := by
    have h1 : frobEnd (algebraMap Amax Bmax tPeriodAmax) =
        (p : Bmax) * algebraMap Amax Bmax tPeriodAmax := by
      rw [hfrob_Amax_Bmax, hfrob_tPeriod, map_mul, map_natCast]
    have h2 : frobEnd (algebraMap Amax Bmax T) = (p : Bmax) * algebraMap Amax Bmax T := by
      rw [hfrob_Amax_Bmax, hfrob_T, map_mul, map_natCast]
    have hmul : frobEnd y_rat * ((p : Bmax) * (uT : Bmax)) = y_rat * ((p : Bmax) * (uT : Bmax)) := by
      calc frobEnd y_rat * ((p : Bmax) * (uT : Bmax))
          = frobEnd y_rat * frobEnd (uT : Bmax) := by rw [huT, h1]
        _ = frobEnd (y_rat * (uT : Bmax)) := (map_mul frobEnd _ _).symm
        _ = frobEnd (algebraMap Amax Bmax T) := by simp [y_rat, mul_assoc]
        _ = (p : Bmax) * algebraMap Amax Bmax T := h2
        _ = y_rat * ((p : Bmax) * (uT : Bmax)) := by
            simp only [y_rat]
            calc (p : Bmax) * algebraMap Amax Bmax T
                = algebraMap Amax Bmax T * ((uT⁻¹ : Bmaxˣ) * (uT : Bmax)) * (p : Bmax) := by
                    simp [mul_comm]
              _ = algebraMap Amax Bmax T * (uT⁻¹ : Bmaxˣ) * ((p : Bmax) * (uT : Bmax)) := by ring
    have hpu : IsUnit ((p : Bmax) * (uT : Bmax)) := by
      rw [← Bmax.coe_pUnit]
      exact Bmax.pUnit.isUnit.mul uT.isUnit
    exact hpu.mul_right_cancel hmul
  -- Write `tLT = tPeriod * v₀` in `BdRPlus`
  obtain ⟨v₀, hv₀⟩ := tPeriod_dvd_colemanPeriod f t
  let W_prod : BdRPlus :=
    v₀ * ∏ r ∈ (Finset.univ : Finset (Fin f.val)).erase ⟨0, f.pos⟩,
      algebraMap Amax BdRPlus (frobEnd^[r.val] tLT)
  have hT_BdR : algebraMap Amax BdRPlus T = tPeriod * W_prod := by
    simp only [T, map_prod]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ⟨0, f.pos⟩)]
    simp only [Function.iterate_zero_apply]
    rw [hv₀]
    simp only [W_prod, mul_assoc]
  have hy_rat_BdR : (algebraMap Bmax BdR y_rat) = algebraMap BdRPlus BdR W_prod := by
    have htP_ne : (algebraMap BdRPlus BdR tPeriod) ≠ 0 := by
      rw [ne_eq, map_eq_zero_iff _ (IsFractionRing.injective BdRPlus BdR)]
      exact prime_tPeriod.ne_zero
    apply mul_right_cancel₀ htP_ne
    have hL : algebraMap Bmax BdR y_rat * algebraMap BdRPlus BdR tPeriod =
        algebraMap Amax BdR T := by
      have htP_eq : algebraMap BdRPlus BdR tPeriod = algebraMap Bmax BdR (uT : Bmax) := by
        rw [tPeriod_def, huT, ← IsScalarTower.algebraMap_apply Amax BdRPlus BdR,
          ← IsScalarTower.algebraMap_apply Amax Bmax BdR]
      rw [htP_eq, ← map_mul]
      simp only [y_rat, mul_assoc, Units.inv_mul, mul_one,
        ← IsScalarTower.algebraMap_apply Amax Bmax BdR]
    rw [hL, ← map_mul, mul_comm W_prod tPeriod, ← hT_BdR,
      ← IsScalarTower.algebraMap_apply Amax BdRPlus BdR]
  -- Apply `Bmax.exists_padic_eq_of_frobEnd_fixed_chartFree`.
  obtain ⟨aQ, haQ⟩ := Bmax.exists_padic_eq_of_frobEnd_fixed_chartFree hy_rat_frob hy_rat_BdR
  change algebraMap ℚ_[p] Bmax aQ = y_rat at haQ
  -- Show `aQ ≠ 0` because `T ≠ 0` in `Bmax`
  have hT_ne : algebraMap Amax Bmax T ≠ 0 := by
    simp only [T, map_prod]
    rw [Finset.prod_ne_zero_iff]
    intro r _ hr0
    have hfr := congrArg (fun x : Bmax => frobEnd^[f.val - r.val] x) hr0
    have h0_iter : ∀ k : ℕ, frobEnd^[k] (0 : Bmax) = 0 := by
      intro k; induction k with | zero => rfl | succ k ih => rw [Function.iterate_succ_apply', ih, map_zero]
    rw [h0_iter] at hfr
    have halg_frob : ∀ (k : ℕ) (x : Amax), frobEnd^[k] (algebraMap Amax Bmax x) =
        algebraMap Amax Bmax (frobEnd^[k] x) := by
      intro k
      induction k with
      | zero => intro x; rfl
      | succ k ih => intro x; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hfrob_Amax_Bmax]
    rw [halg_frob, ← Function.iterate_add_apply, Nat.sub_add_cancel r.isLt.le,
      frobEnd_colemanPeriod, map_mul, map_natCast] at hfr
    have htLT0 : algebraMap Amax Bmax tLT = 0 :=
      (Bmax.coe_pUnit (p := p) ▸ Bmax.pUnit.isUnit).mul_right_eq_zero.mp hfr
    have hinj : Function.Injective (algebraMap Amax Bmax) := by
      intro x₁ x₂ h
      rw [IsScalarTower.algebraMap_apply Amax BPlus Bmax,
        IsScalarTower.algebraMap_apply Amax BPlus Bmax] at h
      have hB : algebraMap Amax BPlus x₁ = algebraMap Amax BPlus x₂ := injective_BPlus_Bmax h
      exact IsLocalization.injective (M := Submonoid.powers (p : Amax)) BPlus
        (Submonoid.powers_le.mpr (Amax.p_mem_nonZeroDivisors (p := p))) hB
    exact colemanPeriod_ne_zero f ht1 (hinj (by simpa using htLT0))
  have haQ_ne : aQ ≠ 0 := by
    intro ha0
    rw [ha0, map_zero] at haQ
    have : algebraMap Amax Bmax T = 0 := by
      have h1 : y_rat * (uT : Bmax) = algebraMap Amax Bmax T := by
        simp [y_rat, mul_assoc]
      rw [← h1, ← haQ, zero_mul]
    exact hT_ne this
  -- 1. `tLT` is a unit in `Bmax`.
  have htLT_unit : IsUnit (algebraMap Amax Bmax tLT) := by
    have hT_unit : IsUnit (algebraMap Amax Bmax T) := by
      have h1 : algebraMap Amax Bmax T = algebraMap ℚ_[p] Bmax aQ * (uT : Bmax) := by
        rw [haQ]; simp [y_rat, mul_assoc]
      rw [h1]
      exact (isUnit_iff_ne_zero.mpr haQ_ne).map (algebraMap ℚ_[p] Bmax) |>.mul uT.isUnit
    have hfac : algebraMap Amax Bmax T = algebraMap Amax Bmax tLT *
        ∏ r ∈ (Finset.univ : Finset (Fin f.val)).erase ⟨0, f.pos⟩,
          algebraMap Amax Bmax (frobEnd^[r.val] tLT) := by
      simp only [T, map_prod]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ⟨0, f.pos⟩)]
      rfl
    rw [hfac] at hT_unit
    exact isUnit_of_mul_isUnit_left hT_unit
  -- 2 & 3. `W_prod = algebraMap ℚ_[p] BdRPlus aQ` in `BdRPlus`, so `thetaBdR W_prod = aQ ≠ 0`.
  have hW_eq : W_prod = algebraMap ℚ_[p] BdRPlus aQ := by
    apply IsFractionRing.injective BdRPlus BdR
    rw [← hy_rat_BdR, ← haQ, ← IsScalarTower.algebraMap_apply ℚ_[p] Bmax BdR,
      ← IsScalarTower.algebraMap_apply ℚ_[p] BdRPlus BdR]
  have hW_theta_ne : thetaBdR W_prod ≠ 0 := by
    rw [hW_eq, AlgHom.commutes thetaBdR aQ]
    exact (map_ne_zero_iff (algebraMap ℚ_[p] ℂ_[p]) (RingHom.injective _)).mpr haQ_ne
  rw [show W_prod = v₀ * ∏ r ∈ (Finset.univ : Finset (Fin f.val)).erase ⟨0, f.pos⟩,
    algebraMap Amax BdRPlus (frobEnd^[r.val] tLT) from rfl, map_mul, map_prod] at hW_theta_ne
  refine ⟨htLT_unit, ⟨v₀, hv₀, left_ne_zero_of_mul hW_theta_ne⟩, fun r hr0 => ?_⟩
  have hprod_ne := right_ne_zero_of_mul hW_theta_ne
  have hmem : r ∈ (Finset.univ : Finset (Fin f.val)).erase ⟨0, f.pos⟩ :=
    Finset.mem_erase.mpr ⟨fun h => hr0 (congrArg Fin.val h), Finset.mem_univ r⟩
  exact Finset.prod_ne_zero_iff.mp hprod_ne r hmem

end ColemanPeriod

/-! ### Section 5: Vandermonde splitting, crystalline unit period, labelled HT weights, and `[ghsweights, Lemma 5.1.6(i)]` for general `f ≥ 1` -/

section PrescribedWeightGeneral

variable {p : ℕ} [hp : ThePrime p]

/-- Frobenius automorphism `σ_W : WittFq f ≃ₐ[ℤ_[p]] WittFq f`. -/
def wittFqFrob (f : ℕ+) : WittFq f ≃ₐ[ℤ_[p]] WittFq f :=
  { WittVector.frobeniusEquiv (p := p) (R := flatFq f) with
    commutes' := fun c => by
      -- Both `WittVector.frobenius ∘ algebraMap ℤ_[p] (WittFq f)` and `algebraMap ℤ_[p] (WittFq f)`
      -- are ring homs agreeing on `ℕ`, hence equal by `p`-adic approximation (`c.appr n`).
      change WittVector.frobenius (algebraMap ℤ_[p] (WittFq f) c) = algebraMap ℤ_[p] (WittFq f) c
      apply sub_eq_zero.mp
      apply WittVector.ext; intro n
      have htr : WittVector.truncate (n + 1)
          (WittVector.frobenius (algebraMap ℤ_[p] (WittFq f) c) - algebraMap ℤ_[p] (WittFq f) c) = 0 := by
        rw [← wittFq_p_pow_dvd_iff_truncate_eq_zero]
        have happr : (p : ℤ_[p]) ^ (n + 1) ∣ c - (c.appr (n + 1) : ℤ_[p]) :=
          Ideal.mem_span_singleton.mp (by simpa [Ideal.span_singleton_pow] using c.appr_spec (n + 1))
        rcases happr with ⟨d, hd⟩
        have h1 : algebraMap ℤ_[p] (WittFq f) c - (c.appr (n + 1) : WittFq f) =
            (p : WittFq f) ^ (n + 1) * algebraMap ℤ_[p] (WittFq f) d := by
          have hm := congrArg (algebraMap ℤ_[p] (WittFq f)) hd
          simpa [map_sub, map_mul, map_pow, map_natCast] using hm
        have h2 : WittVector.frobenius (algebraMap ℤ_[p] (WittFq f) c) - (c.appr (n + 1) : WittFq f) =
            (p : WittFq f) ^ (n + 1) * WittVector.frobenius (algebraMap ℤ_[p] (WittFq f) d) := by
          have hm := congrArg (WittVector.frobenius (p := p) (R := flatFq f)) h1
          simpa [map_sub, map_mul, map_pow, map_natCast] using hm
        refine ⟨WittVector.frobenius (algebraMap ℤ_[p] (WittFq f) d) - algebraMap ℤ_[p] (WittFq f) d, ?_⟩
        linear_combination h2 - h1
      have hc := congrArg (fun v : TruncatedWittVector p (n + 1) (flatFq f) =>
        v.coeff ⟨n, Nat.lt_succ_self n⟩) htr
      rw [WittVector.coeff_truncate, TruncatedWittVector.coeff_zero] at hc
      rw [hc, WittVector.zero_coeff] }

lemma wittFqFrob_iterate_apply (f : ℕ+) (r : ℕ) (w : WittFq f) (n : ℕ) :
    ((wittFqFrob f)^[r] w).coeff n = (w.coeff n) ^ (p ^ r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    change (WittVector.frobenius ((wittFqFrob f)^[r] w)).coeff n = _
    rw [WittVector.coeff_frobenius_charP, ih, pow_succ, pow_mul]

lemma wittFqFrob_iterate_f (f : ℕ+) (w : WittFq f) :
    (wittFqFrob f)^[f.val] w = w := by
  apply WittVector.ext; intro n
  rw [wittFqFrob_iterate_apply]
  apply Subtype.ext
  exact (w.coeff n).2

lemma algebraMap_wittFqFrob (f : ℕ+) (r : ℕ) (w : WittFq f) :
    algebraMap (WittFq f) Ainf ((wittFqFrob f)^[r] w) =
      frobEnd^[r] (algebraMap (WittFq f) Ainf w) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    apply WittVector.ext; intro n
    rw [frobEnd_eq_frobenius, WittVector.coeff_frobenius_charP]
    change (((WittVector.frobenius ((wittFqFrob f)^[r] w)).coeff n : flatFq f) : OFlat) = _
    rw [WittVector.coeff_frobenius_charP]
    rfl

/-- The `r`-th `ℤ_[p]`-algebra embedding `WittFq f →ₐ[ℤ_[p]] ℂ_[p]` (`r : Fin f.val`),
obtained by precomposing `wittFqEmb f` with `σ_W^r`. -/
def wittFqEmbAt (f : ℕ+) (r : Fin f.val) : WittFq f →ₐ[ℤ_[p]] ℂ_[p] :=
  (wittFqEmb f).comp (((wittFqFrob f : WittFq f ≃ₐ[ℤ_[p]] WittFq f) ^ r.val).toAlgHom)

lemma wittFqEmbAt_apply (f : ℕ+) (r : Fin f.val) (w : WittFq f) :
    wittFqEmbAt f r w = wittFqEmb f ((wittFqFrob f)^[r.val] w) := by
  simp only [wittFqEmbAt, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
  congr 1
  have hpow : ∀ (k : ℕ) (x : WittFq f), ((wittFqFrob f) ^ k) x = (wittFqFrob f)^[k] x := by
    intro k
    induction k with
    | zero => intro x; rfl
    | succ k ih => intro x; rw [pow_succ', AlgEquiv.mul_apply, ih, Function.iterate_succ_apply']
  exact hpow r.val w

lemma wittFqEmbAt_eq_thetaBdR (f : ℕ+) (r : Fin f.val) (w : WittFq f) :
    wittFqEmbAt f r w =
      thetaBdR (algebraMap Ainf BdRPlus (frobEnd^[r.val] (algebraMap (WittFq f) Ainf w))) := by
  rw [wittFqEmbAt_apply, ← algebraMap_wittFqFrob]
  change ((theta (algebraMap (WittFq f) Ainf ((wittFqFrob f)^[r.val] w)) : OC) : ℂ_[p]) = _
  rw [IsScalarTower.algebraMap_apply Ainf BPlus BdRPlus, thetaBdR_algebraMap_BPlus,
    IsScalarTower.algebraMap_apply Ainf Amax BPlus, thetaBPlus_algebraMap_Amax,
    thetaAmax_algebraMap]

lemma gal_fixes_wittFqEmbAt (f : ℕ+) (g : Gp p)
    (hg : ∀ w : WittFq f, g • wittFqEmb f w = wittFqEmb f w) (r : Fin f.val) (w : WittFq f) :
    g • wittFqEmbAt f r w = wittFqEmbAt f r w := by
  rw [wittFqEmbAt_apply]
  exact hg _

/-! ### `ℤ_[p]`-basis of `WittFq f` and Vandermonde splitting `Bmax ⊗[ℤ_[p]] WittFq f ≃ₐ[Bmax] (Fin f → Bmax)` -/

/-- Helper: for any sequence `d : ℕ → ℤ_[p]`, `∑' k, p^k * d k` converges in `ℤ_[p]`
and approximates its partial sums modulo `p^n`. -/
private lemma padicInt_tsum_pow_dvd (d : ℕ → ℤ_[p]) :
    ∃ c : ℤ_[p], ∀ n : ℕ, (p : ℤ_[p]) ^ n ∣ (∑ k ∈ Finset.range n, (p : ℤ_[p]) ^ k * d k) - c := by
  have hp_lt : ‖(p : ℚ_[p])‖ < 1 := Padic.norm_p_lt_one
  have hnorm_sum : Summable (fun k : ℕ => ‖(p : ℚ_[p]) ^ k * (d k : ℚ_[p])‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
      (summable_geometric_of_lt_one (norm_nonneg _) hp_lt)
    rw [norm_mul, norm_pow]
    calc ‖(p : ℚ_[p])‖ ^ k * ‖(d k : ℚ_[p])‖ ≤ ‖(p : ℚ_[p])‖ ^ k * 1 :=
          mul_le_mul_of_nonneg_left (d k).2 (pow_nonneg (norm_nonneg _) k)
      _ = ‖(p : ℚ_[p])‖ ^ k := mul_one _
  have hsum : Summable (fun k : ℕ => (p : ℚ_[p]) ^ k * (d k : ℚ_[p])) := hnorm_sum.of_norm
  have hnorm_tsum : ∀ (g : ℕ → ℚ_[p]), Summable g → (∀ k, ‖g k‖ ≤ 1) → ‖∑' k, g k‖ ≤ 1 := by
    intro g hg hb
    have hfin : ∀ s : Finset ℕ, ‖∑ k ∈ s, g k‖ ≤ 1 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hb a) ih)
    have hmem : (∑' k, g k) ∈ Metric.closedBall (0 : ℚ_[p]) 1 :=
      Metric.isClosed_closedBall.mem_of_tendsto hg.hasSum
        (Eventually.of_forall fun s => by rw [Metric.mem_closedBall, dist_zero_right]; exact hfin s)
    simpa [Metric.mem_closedBall, dist_zero_right] using hmem
  have hterm_le : ∀ (n k : ℕ), ‖(p : ℚ_[p]) ^ k * (d (k + n) : ℚ_[p])‖ ≤ 1 := by
    intro n k
    rw [norm_mul, norm_pow]
    calc ‖(p : ℚ_[p])‖ ^ k * ‖(d (k + n) : ℚ_[p])‖
        ≤ 1 * 1 := mul_le_mul (pow_le_one₀ (norm_nonneg _) hp_lt.le) (d _).2 (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  let c : ℤ_[p] := ⟨∑' k : ℕ, (p : ℚ_[p]) ^ k * (d k : ℚ_[p]),
    hnorm_tsum _ hsum (fun k => by simpa using hterm_le 0 k)⟩
  refine ⟨c, fun n => ?_⟩
  have htail_norm : Summable (fun k : ℕ => ‖(p : ℚ_[p]) ^ k * (d (k + n) : ℚ_[p])‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
      (summable_geometric_of_lt_one (norm_nonneg _) hp_lt)
    rw [norm_mul, norm_pow]
    calc ‖(p : ℚ_[p])‖ ^ k * ‖(d (k + n) : ℚ_[p])‖ ≤ ‖(p : ℚ_[p])‖ ^ k * 1 :=
          mul_le_mul_of_nonneg_left (d _).2 (pow_nonneg (norm_nonneg _) k)
      _ = ‖(p : ℚ_[p])‖ ^ k := mul_one _
  have htail_sum : Summable (fun k : ℕ => (p : ℚ_[p]) ^ k * (d (k + n) : ℚ_[p])) := htail_norm.of_norm
  let tail : ℤ_[p] := ⟨∑' k : ℕ, (p : ℚ_[p]) ^ k * (d (k + n) : ℚ_[p]),
    hnorm_tsum _ htail_sum (hterm_le n)⟩
  refine ⟨-tail, ?_⟩
  apply IsFractionRing.injective ℤ_[p] ℚ_[p]
  simp only [map_sub, map_sum, map_mul, map_neg, map_pow, map_natCast]
  change (∑ k ∈ Finset.range n, (p : ℚ_[p]) ^ k * (d k : ℚ_[p])) -
      (∑' k : ℕ, (p : ℚ_[p]) ^ k * (d k : ℚ_[p])) =
      (p : ℚ_[p]) ^ n * -(∑' k : ℕ, (p : ℚ_[p]) ^ k * (d (k + n) : ℚ_[p]))
  rw [← hsum.sum_add_tsum_nat_add n, sub_add_cancel_left, mul_neg, neg_inj, ← tsum_mul_left]
  congr 1; funext k
  rw [pow_add]; ring

/-- Pick a primitive `(p^f - 1)`-th root of unity `ζ₀ ∈ flatFq f`, generating `(flatFq f)ˣ`. -/
private lemma exists_wittFq_power_basis_and_units (f : ℕ+) :
    ∃ ζ : WittFq f,
      (∃ b : Module.Basis (Fin f.val) ℤ_[p] (WittFq f), ∀ j : Fin f.val, b j = ζ ^ j.val) ∧
      (∀ r₁ r₂ : Fin f.val, r₁ ≠ r₂ →
        IsUnit (frobEnd^[r₂.val] (algebraMap (WittFq f) Ainf ζ) -
          frobEnd^[r₁.val] (algebraMap (WittFq f) Ainf ζ))) := by
  classical
  -- Step 1: pick a cyclic generator `ζ₀ : (flatFq f)ˣ`
  obtain ⟨ζ₀, hζ₀⟩ := IsCyclic.exists_generator (α := (flatFq f)ˣ)
  let α : flatFq f := (ζ₀ : flatFq f)
  -- `orderOf ζ₀ = p^f - 1`
  have hord : orderOf ζ₀ = p ^ f.val - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hζ₀, Nat.card_eq_fintype_card,
      Fintype.card_units, card_flatFq_eq f]
  -- Pairwise distinctness of Frobenius conjugates `α^(p^r)` (`r : Fin f`)
  have hconj_ne : ∀ r₁ r₂ : Fin f.val, r₁ ≠ r₂ → α ^ (p ^ r₂.val) ≠ α ^ (p ^ r₁.val) := by
    intro r₁ r₂ hne heq
    wlog hlt : r₁.val < r₂.val generalizing r₁ r₂
    · exact this r₂ r₁ hne.symm heq.symm (by omega)
    have hpow_eq : (α ^ (p ^ (r₂.val - r₁.val))) ^ (p ^ r₁.val) = α ^ (p ^ r₁.val) := by
      rw [← pow_mul, ← pow_add, Nat.sub_add_cancel hlt.le]; exact heq
    have h1 : α ^ (p ^ (r₂.val - r₁.val)) = α := by
      have hinj : Function.Injective (fun x : flatFq f => x ^ (p ^ r₁.val)) := by
        have hfr : (fun x : flatFq f => x ^ (p ^ r₁.val)) = (frobenius (flatFq f) p)^[r₁.val] := by
          clear hpow_eq heq hlt hne
          induction r₁.val with
          | zero => funext x; simp
          | succ k ih =>
            funext x
            rw [Function.iterate_succ_apply', ← ih, frobenius_def, pow_succ, pow_mul]
        rw [hfr]
        exact (frobenius_inj (flatFq f) p).iterate r₁.val
      exact hinj hpow_eq
    have hα_ne : α ≠ 0 := ζ₀.ne_zero
    have h2 : α ^ (p ^ (r₂.val - r₁.val) - 1) = 1 := by
      apply mul_left_cancel₀ hα_ne
      rw [mul_one, ← pow_succ', Nat.sub_add_cancel (Nat.one_le_pow _ _ hp.out.pos)]
      exact h1
    have hu : ζ₀ ^ (p ^ (r₂.val - r₁.val) - 1) = 1 := Units.ext (by simpa [α] using h2)
    have hdvd : orderOf ζ₀ ∣ p ^ (r₂.val - r₁.val) - 1 := orderOf_dvd_of_pow_eq_one hu
    rw [hord] at hdvd
    have hpos : 0 < p ^ (r₂.val - r₁.val) - 1 := by
      have hge : 2 ≤ p ^ (r₂.val - r₁.val) := two_le_prime_pow (by omega)
      omega
    have hle : p ^ f.val - 1 ≤ p ^ (r₂.val - r₁.val) - 1 := Nat.le_of_dvd hpos hdvd
    have hlt_pow : p ^ (r₂.val - r₁.val) < p ^ f.val :=
      Nat.pow_lt_pow_right hp.out.one_lt (by omega)
    omega
  -- Step 2: `1, α, ..., α^(f-1)` is a `ZMod p`-basis of `flatFq f`
  let : Algebra (ZMod p) (flatFq f) := ZMod.algebra (flatFq f) p
  have hadj : Algebra.adjoin (ZMod p) ({α} : Set (flatFq f)) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    by_cases hx : x = 0
    · rw [hx]; exact Subalgebra.zero_mem _
    · let xu : (flatFq f)ˣ := Units.mk0 x hx
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hζ₀ xu)
      obtain ⟨m, hm⟩ : ∃ m : ℕ, ζ₀ ^ m = xu := by
        refine ⟨(k % (orderOf ζ₀ : ℤ)).toNat, ?_⟩
        have hmod_nonneg : 0 ≤ k % (orderOf ζ₀ : ℤ) :=
          Int.emod_nonneg k (by exact_mod_cast (orderOf_pos ζ₀).ne')
        rw [← zpow_natCast, Int.toNat_of_nonneg hmod_nonneg, zpow_mod_orderOf, hk]
      have hx_eq : x = α ^ m := by
        have := congrArg Units.val hm
        simpa [α, xu] using this.symm
      rw [hx_eq]
      exact Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_singleton α)) m
  have hint : IsIntegral (ZMod p) α := Algebra.IsIntegral.isIntegral α
  let pb : PowerBasis (ZMod p) (flatFq f) :=
    (Algebra.adjoin.powerBasis hint).map
      ((Subalgebra.equivOfEq _ _ hadj).trans Subalgebra.topEquiv)
  have hpb_dim : pb.dim = f.val := by
    have hcard := Fintype.card_congr pb.basis.equivFun.toEquiv
    rw [Fintype.card_fun, Fintype.card_fin, ZMod.card, card_flatFq_eq f] at hcard
    exact (Nat.pow_right_injective hp.out.two_le) hcard.symm
  have hpb_gen : pb.gen = α := rfl
  let bMod : Module.Basis (Fin f.val) (ZMod p) (flatFq f) :=
    pb.basis.reindex (finCongr hpb_dim)
  have hbMod_apply : ∀ j : Fin f.val, bMod j = α ^ j.val := by
    intro j
    simp [bMod, hpb_gen]
  -- Step 3: Lift to `ζ := teichmuller p α ∈ WittFq f`
  let ζ : WittFq f := WittVector.teichmuller p α
  have hζ_coeff0 : ∀ j : ℕ, (ζ ^ j).coeff 0 = α ^ j := by
    intro j
    rw [← WittVector.constantCoeff_apply, map_pow, WittVector.constantCoeff_apply,
      WittVector.teichmuller_coeff_zero]
  -- `ZMod p` reduction of `algebraMap ℤ_[p] (WittFq f) c`
  have hconst_alg : ∀ c : ℤ_[p],
      (algebraMap ℤ_[p] (WittFq f) c).coeff 0 = algebraMap (ZMod p) (flatFq f) (PadicInt.toZMod c) := by
    intro c
    have happr : (p : ℤ_[p]) ∣ c - (c.appr 1 : ℤ_[p]) := by
      simpa using Ideal.mem_span_singleton.mp (by simpa using c.appr_spec 1)
    rcases happr with ⟨d, hd⟩
    have hL : (algebraMap ℤ_[p] (WittFq f) c).coeff 0 = (c.appr 1 : flatFq f) := by
      have hm := congrArg (fun x : ℤ_[p] => WittVector.constantCoeff (algebraMap ℤ_[p] (WittFq f) x)) hd
      rw [map_sub, map_sub, map_mul, map_mul, map_natCast, map_natCast, map_natCast, map_natCast,
        CharP.cast_eq_zero (flatFq f) p, zero_mul, sub_eq_zero, WittVector.constantCoeff_apply] at hm
      exact hm
    have hR : algebraMap (ZMod p) (flatFq f) (PadicInt.toZMod c) = (c.appr 1 : flatFq f) := by
      have hm := congrArg PadicInt.toZMod hd
      rw [map_sub, map_mul, map_natCast, map_natCast, ZMod.natCast_self, zero_mul, sub_eq_zero] at hm
      rw [hm, map_natCast]
    rw [hL, hR]
  -- Linear independence of `j ↦ ζ^j` over `ℤ_[p]`
  have hindep : LinearIndependent ℤ_[p] (fun j : Fin f.val => ζ ^ j.val) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    by_contra hne
    push Not at hne
    let S : Finset (Fin f.val) := Finset.univ.filter (fun j => g j ≠ 0)
    have hS : S.Nonempty := by
      rcases hne with ⟨j₀, hj₀⟩
      exact ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀⟩⟩
    obtain ⟨i₀, hi₀, hmin⟩ := Finset.exists_min_image S (fun j => (g j).valuation) hS
    set m : ℕ := (g i₀).valuation
    have hdvd_g : ∀ j : Fin f.val, (p : ℤ_[p]) ^ m ∣ g j := by
      intro j
      by_cases hj : g j = 0
      · rw [hj]; exact dvd_zero _
      · have hle : m ≤ (g j).valuation := hmin j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
        have hspec := PadicInt.unitCoeff_spec hj
        rw [hspec]
        exact dvd_mul_of_dvd_right (pow_dvd_pow _ hle) _
    choose c hc using hdvd_g
    have hsum0 : ∑ j : Fin f.val, c j • ζ ^ j.val = 0 := by
      have hmul : (p : WittFq f) ^ m * (∑ j : Fin f.val, c j • ζ ^ j.val) = 0 := by
        rw [Finset.mul_sum]
        calc ∑ j : Fin f.val, (p : WittFq f) ^ m * (c j • ζ ^ j.val)
            = ∑ j : Fin f.val, g j • ζ ^ j.val := by
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [hc j, Algebra.smul_def, Algebra.smul_def, map_mul, map_pow, map_natCast, mul_assoc]
          _ = 0 := hg
      have hreg : IsSMulRegular (WittFq f) ((p : WittFq f) ^ m) :=
        (LubinTateBase.reg_pi (R := WittFq f) (π := (p : WittFq f)) (q := p ^ f.val)).pow m
      exact hreg (by simpa [smul_eq_mul, mul_zero] using hmul)
    have hmod0 : ∑ j : Fin f.val, PadicInt.toZMod (c j) • bMod j = 0 := by
      have h0 := congrArg (WittVector.constantCoeff (p := p) (R := flatFq f)) hsum0
      rw [map_sum, map_zero] at h0
      rw [← h0]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Algebra.smul_def, Algebra.smul_def, map_mul, WittVector.constantCoeff_apply, hconst_alg,
        WittVector.constantCoeff_apply, hζ_coeff0, hbMod_apply]
    have hc0 : PadicInt.toZMod (c i₀) = 0 :=
      Fintype.linearIndependent_iff.mp bMod.linearIndependent (fun j => PadicInt.toZMod (c j)) hmod0 i₀
    have hgi0_ne : g i₀ ≠ 0 := (Finset.mem_filter.mp hi₀).2
    have hp_dvd_ci0 : (p : ℤ_[p]) ∣ c i₀ := by
      rwa [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod]
    rcases hp_dvd_ci0 with ⟨d, hd⟩
    have hpm1 : (p : ℤ_[p]) ^ (m + 1) ∣ g i₀ := by
      rw [hc i₀, hd, ← mul_assoc, ← pow_succ]; exact dvd_mul_right _ _
    have hval_ge : m + 1 ≤ (g i₀).valuation := by
      rcases hpm1 with ⟨e, he⟩
      have he_ne : e ≠ 0 := fun h => hgi0_ne (by rw [he, h, mul_zero])
      rw [he, PadicInt.valuation_mul (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)) he_ne,
        PadicInt.valuation_pow (p : ℤ_[p]) (m + 1), PadicInt.valuation_p, mul_one]
      omega
    omega
  -- Spanning of `j ↦ ζ^j` over `ℤ_[p]` via `p`-adic approximation
  have hspan : Submodule.span ℤ_[p] (Set.range fun j : Fin f.val => ζ ^ j.val) = ⊤ := by
    rw [eq_top_iff]
    intro w _
    have hstep : ∀ x : WittFq f, ∃ (a : Fin f.val → ℤ_[p]) (x' : WittFq f),
        x = (∑ j : Fin f.val, a j • ζ ^ j.val) + (p : WittFq f) * x' := by
      intro x
      let a : Fin f.val → ℤ_[p] := fun j => (bMod.repr (x.coeff 0) j).val
      have hdvd : (p : WittFq f) ∣ x - ∑ j : Fin f.val, a j • ζ ^ j.val := by
        rw [Witt.p_dvd_iff, map_sub, map_sum, sub_eq_zero]
        have hrepr := (bMod.sum_repr (x.coeff 0)).symm
        rw [WittVector.constantCoeff_apply, hrepr]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Algebra.smul_def, Algebra.smul_def, map_mul, WittVector.constantCoeff_apply, hconst_alg,
          WittVector.constantCoeff_apply, hζ_coeff0, hbMod_apply]
        congr 2
        simp [a]
      rcases hdvd with ⟨x', hx'⟩
      exact ⟨a, x', eq_add_of_sub_eq' hx'⟩
    choose stepA stepNext hstep_eq using hstep
    let rem : ℕ → WittFq f := fun n => stepNext^[n] w
    let dig : ℕ → Fin f.val → ℤ_[p] := fun n => stepA (rem n)
    have hrem_eq : ∀ n : ℕ, w = (∑ k ∈ Finset.range n, (p : ℤ_[p]) ^ k •
        (∑ j : Fin f.val, dig k j • ζ ^ j.val)) + (p : WittFq f) ^ n * rem n := by
      intro n
      induction n with
      | zero => simp [rem]
      | succ n ih =>
        have hs := hstep_eq (rem n)
        have hsucc : rem (n + 1) = stepNext (rem n) := Function.iterate_succ_apply' stepNext n w
        rw [← hsucc] at hs
        calc w = (∑ k ∈ Finset.range n, (p : ℤ_[p]) ^ k •
              (∑ j : Fin f.val, dig k j • ζ ^ j.val)) + (p : WittFq f) ^ n * rem n := ih
          _ = (∑ k ∈ Finset.range n, (p : ℤ_[p]) ^ k •
              (∑ j : Fin f.val, dig k j • ζ ^ j.val)) +
              ((p : WittFq f) ^ n * (∑ j : Fin f.val, dig n j • ζ ^ j.val) +
                (p : WittFq f) ^ (n + 1) * rem (n + 1)) := by
              rw [hs, mul_add, ← mul_assoc, ← pow_succ]
          _ = (∑ k ∈ Finset.range (n + 1), (p : ℤ_[p]) ^ k •
              (∑ j : Fin f.val, dig k j • ζ ^ j.val)) + (p : WittFq f) ^ (n + 1) * rem (n + 1) := by
              rw [Finset.sum_range_succ, add_assoc, Algebra.smul_def, map_pow, map_natCast]
    have hcoeff_lim : ∀ j : Fin f.val, ∃ c : ℤ_[p], ∀ n : ℕ,
        (p : ℤ_[p]) ^ n ∣ (∑ k ∈ Finset.range n, (p : ℤ_[p]) ^ k * dig k j) - c :=
      fun j => padicInt_tsum_pow_dvd (fun k => dig k j)
    choose c hc using hcoeff_lim
    -- Show `w = ∑ j, c j • ζ ^ j` by checking `p^n ∣ w - ∑ j, c j • ζ ^ j` for all `n`
    have hw_eq : w = ∑ j : Fin f.val, c j • ζ ^ j.val := by
      apply sub_eq_zero.mp
      apply WittVector.ext; intro n
      have hdvd : (p : WittFq f) ^ (n + 1) ∣ w - ∑ j : Fin f.val, c j • ζ ^ j.val := by
        have hr := hrem_eq (n + 1)
        have hswap : (∑ k ∈ Finset.range (n + 1), (p : ℤ_[p]) ^ k •
            (∑ j : Fin f.val, dig k j • ζ ^ j.val)) =
            ∑ j : Fin f.val, (∑ k ∈ Finset.range (n + 1), (p : ℤ_[p]) ^ k * dig k j) • ζ ^ j.val := by
          simp only [Finset.smul_sum, smul_smul, Finset.sum_smul]
          exact Finset.sum_comm
        rw [hr, hswap, add_sub_right_comm, ← Finset.sum_sub_distrib]
        refine dvd_add ?_ (dvd_mul_right _ _)
        refine Finset.dvd_sum fun j _ => ?_
        rw [← sub_smul]
        rcases hc j (n + 1) with ⟨d, hd⟩
        rw [hd, Algebra.smul_def, map_mul, map_pow, map_natCast, mul_assoc]
        exact dvd_mul_right _ _
      have htr := (wittFq_p_pow_dvd_iff_truncate_eq_zero _ (n + 1)).mp hdvd
      have hcn := congrArg (fun v : TruncatedWittVector p (n + 1) (flatFq f) =>
        v.coeff ⟨n, Nat.lt_succ_self n⟩) htr
      rw [WittVector.coeff_truncate, TruncatedWittVector.coeff_zero] at hcn
      rw [hcn, WittVector.zero_coeff]
    rw [hw_eq]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  -- Step 4: Assemble `Basis` and unitness of Vandermonde differences in `Ainf`
  refine ⟨ζ, ⟨Module.Basis.mk hindep hspan.ge, fun j => by simp⟩, fun r₁ r₂ hne => ?_⟩
  rw [Ainf.isUnit_iff_isUnit_constantCoeff, map_sub]
  have hfrob_c0 : ∀ r : Fin f.val,
      WittVector.constantCoeff (frobEnd^[r.val] (algebraMap (WittFq f) Ainf ζ)) =
        ((α ^ (p ^ r.val) : flatFq f) : OFlat) := by
    intro r
    rw [← algebraMap_wittFqFrob, WittVector.constantCoeff_apply]
    change (((((wittFqFrob f)^[r.val] ζ).coeff 0 : flatFq f) : OFlat)) = _
    rw [wittFqFrob_iterate_apply, WittVector.teichmuller_coeff_zero]
  rw [hfrob_c0 r₂, hfrob_c0 r₁]
  have hne_α : α ^ (p ^ r₂.val) - α ^ (p ^ r₁.val) ≠ 0 := sub_ne_zero.mpr (hconj_ne r₁ r₂ hne)
  exact (isUnit_iff_ne_zero.mpr hne_α).map (flatFq f).subtype

/-- The `Bmax`-algebra isomorphism `Bmax ⊗[ℤ_[p]] WittFq f ≃ₐ[Bmax] (Fin f → Bmax)` sending
`b ⊗ w` to `r ↦ b * φ^r(w)`. -/
def bmaxTensorWittFqEquiv (f : ℕ+) :
    Bmax ⊗[ℤ_[p]] WittFq f ≃ₐ[Bmax] (Fin f.val → Bmax) := by
  let ψ : WittFq f →ₐ[ℤ_[p]] (Fin f.val → Bmax) :=
    { toFun := fun w r => frobEnd^[r.val] (algebraMap Ainf Bmax (algebraMap (WittFq f) Ainf w))
      map_one' := by
        funext r
        simp only [map_one, Pi.one_apply]
        induction r.val with
        | zero => rfl
        | succ k ih => rw [Function.iterate_succ_apply', ih, map_one]
      map_mul' := fun w₁ w₂ => by
        funext r
        simp only [map_mul, Pi.mul_apply]
        induction r.val with
        | zero => rfl
        | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
            Function.iterate_succ_apply', ih, map_mul]
      map_zero' := by
        funext r
        simp only [map_zero, Pi.zero_apply]
        induction r.val with
        | zero => rfl
        | succ k ih => rw [Function.iterate_succ_apply', ih, map_zero]
      map_add' := fun w₁ w₂ => by
        funext r
        simp only [map_add, Pi.add_apply]
        induction r.val with
        | zero => rfl
        | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
            Function.iterate_succ_apply', ih, map_add]
      commutes' := fun c => by
        funext r
        change frobEnd^[r.val] (algebraMap Ainf Bmax (algebraMap (WittFq f) Ainf (algebraMap ℤ_[p] (WittFq f) c))) =
          algebraMap ℤ_[p] Bmax c
        rw [← IsScalarTower.algebraMap_apply ℤ_[p] (WittFq f) Ainf,
          ← IsScalarTower.algebraMap_apply ℤ_[p] Ainf Bmax]
        induction r.val with
        | zero => rfl
        | succ k ih =>
          rw [Function.iterate_succ_apply', ih]
          change ((Multiplicative.ofAdd 1, 1) : FrobGal) • algebraMap ℤ_[p] Bmax c = _
          rw [Algebra.algebraMap_eq_smul_one, smul_comm, smul_one] }
  let Φ : Bmax ⊗[ℤ_[p]] WittFq f →ₐ[Bmax] (Fin f.val → Bmax) :=
    Algebra.TensorProduct.lift (Algebra.ofId Bmax (Fin f.val → Bmax)) ψ (fun _ _ => Commute.all _ _)
  -- Show `Φ` is bijective via Vandermonde matrix in the `Bmax`-basis `1 ⊗ ζ^j`
  have hbij : Function.Bijective Φ := by
    obtain ⟨ζ, ⟨b, hb⟩, hunit_diff⟩ := exists_wittFq_power_basis_and_units (p := p) f
    let eDom : Module.Basis (Fin f.val) Bmax (Bmax ⊗[ℤ_[p]] WittFq f) := b.baseChange Bmax
    let eCod : Module.Basis (Fin f.val) Bmax (Fin f.val → Bmax) := Pi.basisFun Bmax (Fin f.val)
    let v : Fin f.val → Bmax := fun r =>
      frobEnd^[r.val] (algebraMap Ainf Bmax (algebraMap (WittFq f) Ainf ζ))
    have hmat : LinearMap.toMatrix eDom eCod Φ.toLinearMap = Matrix.vandermonde v := by
      ext r j
      rw [LinearMap.toMatrix_apply, Matrix.vandermonde_apply]
      simp only [eDom, eCod, Module.Basis.baseChange_apply, Pi.basisFun_repr, AlgHom.toLinearMap_apply,
        Φ, Algebra.TensorProduct.lift_tmul, map_one, one_mul, hb j]
      rw [map_pow, Pi.pow_apply]
      rfl
    have hdet_unit : IsUnit (LinearMap.toMatrix eDom eCod Φ.toLinearMap).det := by
      rw [hmat, Matrix.det_vandermonde]
      refine IsUnit.prod_iff.mpr fun r₁ _ => IsUnit.prod_iff.mpr fun r₂ hr₂ => ?_
      rw [Finset.mem_Ioi] at hr₂
      have hu := (hunit_diff r₁ r₂ hr₂.ne).map (algebraMap Ainf Bmax)
      have halg_frob : ∀ (k : ℕ) (a : Ainf),
          algebraMap Ainf Bmax (frobEnd^[k] a) = frobEnd^[k] (algebraMap Ainf Bmax a) := by
        intro k
        induction k with
        | zero => intro a; rfl
        | succ k ih =>
          intro a
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih,
            IsScalarTower.algebraMap_apply Ainf BPlus Bmax,
            IsScalarTower.algebraMap_apply Ainf BPlus Bmax,
            frobEnd_algebraMap, frobEnd_algebraMap]
      rw [map_sub, halg_frob, halg_frob] at hu
      exact hu
    have hM : IsUnit (LinearMap.toMatrix eDom eCod Φ.toLinearMap) :=
      (Matrix.isUnit_iff_isUnit_det _).mpr hdet_unit
    rcases hM with ⟨uM, huM⟩
    let G : (Fin f.val → Bmax) →ₗ[Bmax] Bmax ⊗[ℤ_[p]] WittFq f :=
      Matrix.toLin eCod eDom (uM⁻¹ : (Matrix (Fin f.val) (Fin f.val) Bmax)ˣ)
    have hGF : G.comp Φ.toLinearMap = LinearMap.id := by
      have h1 : G.comp Φ.toLinearMap =
          Matrix.toLin eDom eDom ((uM⁻¹ : (Matrix (Fin f.val) (Fin f.val) Bmax)ˣ) *
            LinearMap.toMatrix eDom eCod Φ.toLinearMap) := by
        rw [Matrix.toLin_mul eDom eCod eDom, Matrix.toLin_toMatrix]
      rw [h1, ← huM, Units.inv_mul, Matrix.toLin_one]
    have hFG : Φ.toLinearMap.comp G = LinearMap.id := by
      have h1 : Φ.toLinearMap.comp G =
          Matrix.toLin eCod eCod (LinearMap.toMatrix eDom eCod Φ.toLinearMap *
            (uM⁻¹ : (Matrix (Fin f.val) (Fin f.val) Bmax)ˣ)) := by
        rw [Matrix.toLin_mul eCod eDom eCod, Matrix.toLin_toMatrix]
      rw [h1, ← huM, Units.mul_inv, Matrix.toLin_one]
    exact ⟨Function.LeftInverse.injective (g := G) (fun x => LinearMap.congr_fun hGF x),
      fun y => ⟨G y, LinearMap.congr_fun hFG y⟩⟩
  exact AlgEquiv.ofBijective Φ hbij

lemma bmaxTensorWittFqEquiv_tmul (f : ℕ+) (b : Bmax (p := p)) (w : WittFq f) (r : Fin f.val) :
    bmaxTensorWittFqEquiv f (b ⊗ₜ[ℤ_[p]] w) r =
      b * frobEnd^[r.val] (algebraMap Ainf Bmax (algebraMap (WittFq f) Ainf w)) := by
  simp [bmaxTensorWittFqEquiv]

/-! ### Unit crystalline period and labelled Hodge–Tate weights of `χ_LT⁻¹` -/

/-- The inverse Lubin–Tate character `(ltCharWitt f hfix t ht1)⁻¹` admits a unit
crystalline period in `(Bmax ⊗[ℤ_[p]] WittFq f)ˣ`. -/
theorem coleman_hasCrystallineUnitPeriod {Γ : Type*} [Group Γ] [OverGp Γ p] (f : ℕ+)
    (hfix : ∀ (g : Γ) (r : WittFq f), toGp g • wittFqEmb f r = wittFqEmb f r)
    {t : LTTateModule p f.val} (ht1 : t.seq 1 ≠ 0) :
    HasCrystallineUnitPeriod ((ltCharWitt f hfix t ht1)⁻¹) := by
  obtain ⟨ht_unit, _, _⟩ := colemanPeriod_unit_and_theta_ne_zero f ht1
  let u₀ : Bmaxˣ := ht_unit.unit
  have hu₀ : (u₀ : Bmax) = algebraMap Amax Bmax (colemanPeriod f t) := ht_unit.unit_spec
  -- Build the `f`-tuple of units `r ↦ φ^r(u₀)` in `(Fin f → Bmax)ˣ`
  have hfrob_pow_Bmax : ∀ (k : ℕ) (x : Bmax), (frobEnd (A := Bmax) ^ k) x = frobEnd^[k] x := by
    intro k
    induction k with
    | zero => intro x; rfl
    | succ k ih => intro x; rw [pow_succ', RingHom.coe_mul, Function.comp_apply, ih, Function.iterate_succ_apply']
  let uTuple : (Fin f.val → Bmax)ˣ :=
    { val := fun r => frobEnd^[r.val] (u₀ : Bmax)
      inv := fun r => frobEnd^[r.val] (u₀⁻¹ : Bmaxˣ)
      val_inv := by
        funext r
        simp only [Pi.mul_apply, Pi.one_apply, ← hfrob_pow_Bmax, ← map_mul, Units.mul_inv, map_one]
      inv_val := by
        funext r
        simp only [Pi.mul_apply, Pi.one_apply, ← hfrob_pow_Bmax, ← map_mul, Units.inv_mul, map_one] }
  let uPeriod : (Bmax ⊗[ℤ_[p]] WittFq f)ˣ :=
    Units.map (bmaxTensorWittFqEquiv f).symm.toRingHom.toMonoidHom uTuple
  refine ⟨uPeriod, fun g => ?_⟩
  -- Check equality by applying the injective map `bmaxTensorWittFqEquiv f`
  apply (bmaxTensorWittFqEquiv f).injective
  funext r
  -- Compute `bmaxTensorWittFqEquiv f (tensorAction Bmax (toGp g) (charRep ψ g) x) r` for any `x`
  have hact : ∀ x : Bmax ⊗[ℤ_[p]] WittFq f,
      bmaxTensorWittFqEquiv f (tensorAction Bmax (toGp g) (charRep ((ltCharWitt f hfix t ht1)⁻¹) g) x) r =
        (toGp g • bmaxTensorWittFqEquiv f x r) *
          frobEnd^[r.val] (algebraMap Ainf Bmax (algebraMap (WittFq f) Ainf
            (((ltCharWitt f hfix t ht1)⁻¹ g : (WittFq f)ˣ) : WittFq f))) := by
    intro x
    induction x with
    | add x₁ x₂ hx₁ hx₂ =>
      simp only [map_add, Pi.add_apply, smul_add, add_mul, hx₁, hx₂]
    | tmul b w =>
      simp only [tensorAction, TensorProduct.map_tmul, DistribSMul.toLinearMap_apply,
        LinearMap.restrictScalars_apply, charRep_apply, bmaxTensorWittFqEquiv_tmul,
        map_mul, smul_mul']
      -- `toGp g` fixes `frobEnd^[r] (algebraMap Ainf Bmax (algebraMap (WittFq f) Ainf w))`
      have hgw : toGp g • frobEnd^[r.val] (algebraMap Ainf Bmax (algebraMap (WittFq f) Ainf w)) =
          frobEnd^[r.val] (algebraMap Ainf Bmax (algebraMap (WittFq f) Ainf w)) := by
        have hcomm : ∀ (k : ℕ) (z : Bmax), toGp g • frobEnd^[k] z = frobEnd^[k] (toGp g • z) := by
          intro k
          induction k with
          | zero => intro z; rfl
          | succ k ih => intro z; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', smul_frobEnd, ih]
        rw [hcomm]
        congr 1
        have h1 : toGp g • algebraMap Ainf Bmax (algebraMap (WittFq f) Ainf w) =
            algebraMap Ainf Bmax (toGp g • algebraMap (WittFq f) Ainf w) := by
          rw [IsScalarTower.algebraMap_apply Ainf BPlus Bmax,
            IsScalarTower.algebraMap_apply Ainf BPlus Bmax]
          rw [Algebra.algebraMap_eq_smul_one, smul_distrib_smul, smul_one,
            ← Algebra.algebraMap_eq_smul_one]
          congr 1
          rw [Algebra.algebraMap_eq_smul_one, smul_distrib_smul, smul_one,
            ← Algebra.algebraMap_eq_smul_one]
        rw [h1, gal_fixes_wittFq_Ainf f (toGp g) (hfix g) w]
      rw [hgw, ← hfrob_pow_Bmax, ← hfrob_pow_Bmax, ← hfrob_pow_Bmax, map_mul]
      ring
  rw [hact (uPeriod : Bmax ⊗[ℤ_[p]] WittFq f)]
  have hu_apply : bmaxTensorWittFqEquiv f (uPeriod : Bmax ⊗[ℤ_[p]] WittFq f) r =
      frobEnd^[r.val] (u₀ : Bmax) := by
    change bmaxTensorWittFqEquiv f ((bmaxTensorWittFqEquiv f).symm (uTuple : Fin f.val → Bmax)) r = _
    rw [(bmaxTensorWittFqEquiv f).apply_symm_apply]
  rw [hu_apply]
  -- Use `gal_colemanPeriod`: `toGp g • u₀ = χ_LT(g) * u₀`
  have hgu0 : toGp g • (u₀ : Bmax) =
      algebraMap Ainf Bmax (algebraMap (WittFq f) Ainf (ltCharWitt f hfix t ht1 g : WittFq f)) *
        (u₀ : Bmax) := by
    rw [hu₀]
    have hgal := congrArg (algebraMap Amax Bmax) (gal_colemanPeriod f hfix ht1 g)
    rw [map_mul, ← IsScalarTower.algebraMap_apply Ainf Amax Bmax] at hgal
    have hsm : toGp g • algebraMap Amax Bmax (colemanPeriod f t) =
        algebraMap Amax Bmax (toGp g • colemanPeriod f t) := by
      rw [IsScalarTower.algebraMap_apply Amax BPlus Bmax,
        IsScalarTower.algebraMap_apply Amax BPlus Bmax]
      rw [Algebra.algebraMap_eq_smul_one, smul_distrib_smul, smul_one,
        ← Algebra.algebraMap_eq_smul_one]
      congr 1
      rw [Algebra.algebraMap_eq_smul_one, smul_distrib_smul, smul_one,
        ← Algebra.algebraMap_eq_smul_one]
    rw [hsm, hgal]
  have hcomm : ∀ (k : ℕ) (z : Bmax), toGp g • frobEnd^[k] z = frobEnd^[k] (toGp g • z) := by
    intro k
    induction k with
    | zero => intro z; rfl
    | succ k ih => intro z; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', smul_frobEnd, ih]
  rw [hcomm, hgu0, ← hfrob_pow_Bmax, ← hfrob_pow_Bmax, ← hfrob_pow_Bmax, map_mul]
  have hinv : (ltCharWitt f hfix t ht1 g : WittFq f) *
      (((ltCharWitt f hfix t ht1)⁻¹ g : (WittFq f)ˣ) : WittFq f) = 1 := by
    rw [MonoidHom.inv_apply, Units.mul_inv]
  have hmul1 : (frobEnd (A := Bmax) ^ r.val)
        (algebraMap Ainf Bmax (algebraMap (WittFq f) Ainf (ltCharWitt f hfix t ht1 g : WittFq f))) *
      (frobEnd (A := Bmax) ^ r.val)
        (algebraMap Ainf Bmax (algebraMap (WittFq f) Ainf (((ltCharWitt f hfix t ht1)⁻¹ g : (WittFq f)ˣ) : WittFq f))) = 1 := by
    rw [← map_mul, ← map_mul, ← map_mul, hinv, map_one, map_one, map_one]
  calc (frobEnd (A := Bmax) ^ r.val)
          (algebraMap Ainf Bmax (algebraMap (WittFq f) Ainf (ltCharWitt f hfix t ht1 g : WittFq f))) *
        (frobEnd (A := Bmax) ^ r.val) (u₀ : Bmax) *
        (frobEnd (A := Bmax) ^ r.val)
          (algebraMap Ainf Bmax (algebraMap (WittFq f) Ainf (((ltCharWitt f hfix t ht1)⁻¹ g : (WittFq f)ˣ) : WittFq f)))
      = ((frobEnd (A := Bmax) ^ r.val)
            (algebraMap Ainf Bmax (algebraMap (WittFq f) Ainf (ltCharWitt f hfix t ht1 g : WittFq f))) *
          (frobEnd (A := Bmax) ^ r.val)
            (algebraMap Ainf Bmax (algebraMap (WittFq f) Ainf (((ltCharWitt f hfix t ht1)⁻¹ g : (WittFq f)ˣ) : WittFq f)))) *
          (frobEnd (A := Bmax) ^ r.val) (u₀ : Bmax) := by ring
    _ = (frobEnd (A := Bmax) ^ r.val) (u₀ : Bmax) := by rw [hmul1, one_mul]

/-- **Labelled Hodge–Tate weights of `(ltCharWitt f hfix t ht1)⁻¹`**:
weight `1` at `wittFqEmbAt f ⟨0, f.pos⟩` and weight `0` at `wittFqEmbAt f r` for `r.val ≠ 0`. -/
theorem coleman_hasHTWeightAt {Γ : Type*} [Group Γ] [OverGp Γ p] (f : ℕ+)
    (hfix : ∀ (g : Γ) (r : WittFq f), toGp g • wittFqEmb f r = wittFqEmb f r)
    {t : LTTateModule p f.val} (ht1 : t.seq 1 ≠ 0) (r : Fin f.val) :
    HasHTWeightAt ((ltCharWitt f hfix t ht1)⁻¹) (wittFqEmbAt f r) (if r.val = 0 then 1 else 0) := by
  obtain ⟨_, ⟨v₀, hv₀, hv₀_ne⟩, hr_ne⟩ := colemanPeriod_unit_and_theta_ne_zero f ht1
  refine ⟨fun w => Eventually.of_forall fun g => gal_fixes_wittFqEmbAt f (toGp g) (hfix g) r w, ?_⟩
  by_cases hr0 : r.val = 0
  · -- Weight `1` at `r = 0`: witness `c = (thetaBdR v₀)⁻¹`
    rw [ite_eq_left hr0]
    refine ⟨(thetaBdR v₀)⁻¹, inv_ne_zero hv₀_ne, Eventually.of_forall fun g => ?_⟩
    -- Compute `toGp g • v₀` from `colemanPeriod f t = tPeriod * v₀`
    have hgv₀ : toGp g • thetaBdR v₀ =
        ((χ g)⁻¹ : ℤ_[p]ˣ).val • (wittFqEmbAt f r (ltCharWitt f hfix t ht1 g : WittFq f) * thetaBdR v₀) := by
      have hgal_BdR : toGp g • algebraMap Amax BdRPlus (colemanPeriod f t) =
          algebraMap Ainf BdRPlus (algebraMap (WittFq f) Ainf (ltCharWitt f hfix t ht1 g : WittFq f)) *
            algebraMap Amax BdRPlus (colemanPeriod f t) := by
        have h := congrArg (algebraMap Amax BdRPlus) (gal_colemanPeriod f hfix ht1 g)
        rw [map_mul, ← IsScalarTower.algebraMap_apply Ainf Amax BdRPlus] at h
        have hsm : toGp g • algebraMap Amax BdRPlus (colemanPeriod f t) =
            algebraMap Amax BdRPlus (toGp g • colemanPeriod f t) := by
          rw [IsScalarTower.algebraMap_apply Amax BPlus BdRPlus,
            IsScalarTower.algebraMap_apply Amax BPlus BdRPlus,
            Algebra.algebraMap_eq_smul_one, smul_distrib_smul, smul_one,
            ← Algebra.algebraMap_eq_smul_one]
          congr 1
          rw [Algebra.algebraMap_eq_smul_one, smul_distrib_smul, smul_one,
            ← Algebra.algebraMap_eq_smul_one]
        rw [hsm, h]
      rw [hv₀, smul_mul', smul_tPeriod] at hgal_BdR
      -- Cancel `tPeriod` in `BdRPlus`
      have hgtP : (χ g : ℤ_[p]) • (toGp g • v₀) =
          algebraMap Ainf BdRPlus (algebraMap (WittFq f) Ainf (ltCharWitt f hfix t ht1 g : WittFq f)) * v₀ := by
        apply mul_left_cancel₀ prime_tPeriod.ne_zero
        calc tPeriod * ((χ g : ℤ_[p]) • (toGp g • v₀))
            = (χ g : ℤ_[p]) • tPeriod * (toGp g • v₀) := by rw [smul_mul_assoc, mul_smul_comm]
          _ = algebraMap Ainf BdRPlus (algebraMap (WittFq f) Ainf (ltCharWitt f hfix t ht1 g : WittFq f)) *
                (tPeriod * v₀) := hgal_BdR
          _ = tPeriod * (algebraMap Ainf BdRPlus
                (algebraMap (WittFq f) Ainf (ltCharWitt f hfix t ht1 g : WittFq f)) * v₀) := by ring
      have hth := congrArg thetaBdR hgtP
      rw [Algebra.smul_def, map_mul, map_mul, thetaBdR_smul,
        IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] BdRPlus, AlgHom.commutes thetaBdR,
        ← IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] ℂ_[p], ← Algebra.smul_def] at hth
      have hemb_eq : thetaBdR (algebraMap Ainf BdRPlus
          (algebraMap (WittFq f) Ainf (ltCharWitt f hfix t ht1 g : WittFq f))) =
          wittFqEmbAt f r (ltCharWitt f hfix t ht1 g : WittFq f) := by
        rw [wittFqEmbAt_eq_thetaBdR, hr0, Function.iterate_zero_apply]
      rw [hemb_eq] at hth
      -- Multiply by `(χ g)⁻¹`
      have hinv := congrArg (fun z : ℂ_[p] => ((χ g)⁻¹ : ℤ_[p]ˣ).val • z) hth
      simpa [smul_smul, ← Units.val_mul, inv_mul_cancel] using hinv
    -- Rearrange `hgv₀` into `wittFqEmbAt f r (χ_LT(g)⁻¹) * c⁻¹ = (χ g)^(-1) • (toGp g • c⁻¹)`
    have hgc_ne : toGp g • thetaBdR v₀ ≠ 0 := by
      intro h0
      have := congrArg (fun z : ℂ_[p] => (toGp g)⁻¹ • z) h0
      simp [hv₀_ne] at this
    have hinv_smul : toGp g • (thetaBdR v₀)⁻¹ = (toGp g • thetaBdR v₀)⁻¹ := by
      apply eq_inv_of_mul_eq_one_right
      rw [← smul_mul', mul_inv_cancel₀ hv₀_ne, smul_one]
    rw [MonoidHom.inv_apply, zpow_neg_one, hinv_smul, hgv₀]
    have hχ_ne : (algebraMap ℤ_[p] ℂ_[p] ((χ g)⁻¹ : ℤ_[p]ˣ).val) ≠ 0 :=
      (map_ne_zero_iff (algebraMap ℤ_[p] ℂ_[p]) (FaithfulSMul.algebraMap_injective ℤ_[p] ℂ_[p])).mpr
        (Units.ne_zero _)
    have hemb_mul : wittFqEmbAt f r (ltCharWitt f hfix t ht1 g : WittFq f) *
        wittFqEmbAt f r (((ltCharWitt f hfix t ht1 g)⁻¹ : (WittFq f)ˣ) : WittFq f) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    have hemb_ne : wittFqEmbAt f r (ltCharWitt f hfix t ht1 g : WittFq f) ≠ 0 :=
      left_ne_zero_of_mul_eq_one hemb_mul
    rw [Algebra.smul_def, Algebra.smul_def, mul_inv, mul_inv, ← mul_assoc, mul_inv_cancel₀ hχ_ne,
      one_mul]
    apply mul_left_cancel₀ hemb_ne
    rw [← mul_assoc, ← mul_assoc, hemb_mul, mul_inv_cancel₀ hemb_ne]
  · -- Weight `0` at `r ≠ 0`: witness `c = (thetaBdR (φ^r(colemanPeriod f t)))⁻¹`
    rw [ite_eq_right hr0]
    set c : ℂ_[p] := thetaBdR (algebraMap Amax BdRPlus (frobEnd^[r.val] (colemanPeriod f t)))
    have hc_ne : c ≠ 0 := hr_ne r hr0
    refine ⟨c⁻¹, inv_ne_zero hc_ne, Eventually.of_forall fun g => ?_⟩
    have hgc : toGp g • c = wittFqEmbAt f r (ltCharWitt f hfix t ht1 g : WittFq f) * c := by
      -- Apply `φ^r` to `gal_colemanPeriod`, then `algebraMap Amax BdRPlus` and `thetaBdR`
      have hcomm : ∀ (k : ℕ) (x : Amax), toGp g • frobEnd^[k] x = frobEnd^[k] (toGp g • x) := by
        intro k
        induction k with
        | zero => intro x; rfl
        | succ k ih => intro x; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', smul_frobEnd, ih]
      have hgal_r : toGp g • frobEnd^[r.val] (colemanPeriod f t) =
          frobEnd^[r.val] (algebraMap Ainf Amax (algebraMap (WittFq f) Ainf (ltCharWitt f hfix t ht1 g : WittFq f))) *
            frobEnd^[r.val] (colemanPeriod f t) := by
        rw [hcomm, gal_colemanPeriod f hfix ht1 g, ← frobEnd_pow_apply_Amax, map_mul,
          frobEnd_pow_apply_Amax, frobEnd_pow_apply_Amax]
      have hth := congrArg (fun x : Amax => thetaBdR (algebraMap Amax BdRPlus x)) hgal_r
      have hsm : thetaBdR (algebraMap Amax BdRPlus (toGp g • frobEnd^[r.val] (colemanPeriod f t))) =
          toGp g • c := by
        rw [← thetaBdR_smul]
        congr 1
        symm
        rw [IsScalarTower.algebraMap_apply Amax BPlus BdRPlus,
          IsScalarTower.algebraMap_apply Amax BPlus BdRPlus,
          Algebra.algebraMap_eq_smul_one, smul_distrib_smul, smul_one,
          ← Algebra.algebraMap_eq_smul_one]
        congr 1
        rw [Algebra.algebraMap_eq_smul_one, smul_distrib_smul, smul_one,
          ← Algebra.algebraMap_eq_smul_one]
      rw [hsm, map_mul, map_mul] at hth
      rw [hth]
      congr 1
      have halg : ∀ (k : ℕ) (z : Ainf), frobEnd^[k] (algebraMap Ainf Amax z) =
          algebraMap Ainf Amax (frobEnd^[k] z) := by
        intro k
        induction k with
        | zero => intro z; rfl
        | succ k ih => intro z; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, frobEnd_algebraMap]
      rw [halg, ← IsScalarTower.algebraMap_apply Ainf Amax BdRPlus, wittFqEmbAt_eq_thetaBdR]
    have hinv_smul : toGp g • c⁻¹ = (toGp g • c)⁻¹ := by
      apply eq_inv_of_mul_eq_one_right
      rw [← smul_mul', mul_inv_cancel₀ hc_ne, smul_one]
    rw [MonoidHom.inv_apply, neg_zero, zpow_zero, Units.val_one, one_smul, hinv_smul, hgc, mul_inv]
    have hemb_mul : wittFqEmbAt f r (ltCharWitt f hfix t ht1 g : WittFq f) *
        wittFqEmbAt f r (((ltCharWitt f hfix t ht1 g)⁻¹ : (WittFq f)ˣ) : WittFq f) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    have hemb_ne : wittFqEmbAt f r (ltCharWitt f hfix t ht1 g : WittFq f) ≠ 0 :=
      left_ne_zero_of_mul_eq_one hemb_mul
    apply mul_left_cancel₀ hemb_ne
    rw [← mul_assoc, ← mul_assoc, hemb_mul, mul_inv_cancel₀ hemb_ne]

/-! ### General `f ≥ 1` instantiation of `[ghsweights, Lemma 5.1.6(i)]` over `WittFq f = W(𝔽_{p^f})` -/

/-- **General unramified `[ghsweights, Lemma 5.1.6(i)]` (`f ≥ 1`)**:
For any prime `p`, any `f : ℕ+`, any group `Γ` with `[OverGp Γ p]` fixing `W(𝔽_{p^f}) = WittFq f`
inside `ℂ_[p]` (along `wittFqEmb f`), and any prescribed integer weights `a : Fin f.val → ℤ`,
there exists a crystalline character `ψ : Γ →* (WittFq f)ˣ` (`IsCrystalline (charRep ψ)`)
whose labelled Hodge–Tate jump at each embedding `wittFqEmbAt f j` (`j : Fin f.val`) is `{a j}`. -/
theorem exists_prescribed_weight_crystalline_char_wittFq
    {Γ : Type*} [Group Γ] [OverGp Γ p] (f : ℕ+)
    (hfix : ∀ (g : Γ) (r : WittFq f), toGp g • wittFqEmb f r = wittFqEmb f r)
    (a : Fin f.val → ℤ) :
    ∃ ψ : Γ →* (WittFq f)ˣ,
      IsCrystalline (charRep ψ) ∧
      ∀ j : Fin f.val, HasJumps (charRep ψ) (wittFqEmbAt f j) {a j} := by
  obtain ⟨t, ht1⟩ := exists_ltTateModule_nonzero (p := p) f.val f.pos
  let ψ₀ : Γ →* (WittFq f)ˣ := (ltCharWitt f hfix t ht1)⁻¹
  -- Define the `f` basis characters `ψ_basis i = (σ_W⁻¹)^i ∘ ψ₀`
  let σInv (i : Fin f.val) : WittFq f ≃ₐ[ℤ_[p]] WittFq f := (wittFqFrob f).symm ^ i.val
  let ψ_basis : Fin f.val → Γ →* (WittFq f)ˣ :=
    fun i => (Units.map (σInv i).toRingHom.toMonoidHom).comp ψ₀
  -- 1. Every `ψ_basis i` has a unit crystalline period (transported along `id ⊗ σ_W^{-i}`)
  have hperiod : ∀ i : Fin f.val, HasCrystallineUnitPeriod (ψ_basis i) := by
    intro i
    obtain ⟨u₀, hu₀⟩ := coleman_hasCrystallineUnitPeriod f hfix ht1
    let e : Bmax ⊗[ℤ_[p]] WittFq f ≃ₐ[Bmax] Bmax ⊗[ℤ_[p]] WittFq f :=
      Algebra.TensorProduct.congr AlgEquiv.refl (σInv i)
    refine ⟨Units.map e.toRingHom.toMonoidHom u₀, fun g => ?_⟩
    -- `tensorAction (ψ_basis i g) (e x) = e (tensorAction (ψ₀ g) x)`
    have hcomm : ∀ x : Bmax ⊗[ℤ_[p]] WittFq f,
        tensorAction Bmax (toGp g) (charRep (ψ_basis i) g) (e x) =
          e (tensorAction Bmax (toGp g) (charRep ψ₀ g) x) := by
      intro x
      induction x with
      | add x₁ x₂ hx₁ hx₂ => simp only [map_add, hx₁, hx₂]
      | tmul b w =>
        have he_tmul : ∀ (b' : Bmax) (w' : WittFq f), e (b' ⊗ₜ[ℤ_[p]] w') = b' ⊗ₜ[ℤ_[p]] (σInv i w') :=
          fun _ _ => rfl
        rw [he_tmul, tensorAction, TensorProduct.map_tmul, DistribSMul.toLinearMap_apply,
          LinearMap.restrictScalars_apply, charRep_apply, tensorAction, TensorProduct.map_tmul,
          DistribSMul.toLinearMap_apply, LinearMap.restrictScalars_apply, charRep_apply, he_tmul,
          map_mul]
        rfl
    change tensorAction Bmax (toGp g) (charRep (ψ_basis i) g) (e (u₀ : Bmax ⊗[ℤ_[p]] WittFq f)) =
      e (u₀ : Bmax ⊗[ℤ_[p]] WittFq f)
    rw [hcomm, hu₀ g]
  -- 2. Labelled Hodge–Tate weights: `ψ_basis i` has weight `1` at `wittFqEmbAt f i` and `0` at `j ≠ i`
  have hweights : ∀ i j : Fin f.val,
      HasHTWeightAt (ψ_basis i) (wittFqEmbAt f j) (if i = j then 1 else 0) := by
    intro i j
    -- Compute `wittFqEmbAt f j (σInv i w) = wittFqEmbAt f ⟨(j + f - i) % f, _⟩ w`
    let r : Fin f.val := ⟨(j.val + (f.val - i.val)) % f.val, Nat.mod_lt _ f.pos⟩
    have hemb_comp : ∀ w : WittFq f, wittFqEmbAt f j (σInv i w) = wittFqEmbAt f r w := by
      intro w
      rw [wittFqEmbAt_apply, wittFqEmbAt_apply]
      congr 1
      -- Show `(wittFqFrob f)^[j] (σInv i w) = (wittFqFrob f)^[r] w`
      have hpow_symm : ∀ (k : ℕ) (z : WittFq f), ((wittFqFrob f).symm ^ k) z = (wittFqFrob f).symm^[k] z := by
        intro k
        induction k with
        | zero => intro z; rfl
        | succ k ih => intro z; rw [pow_succ', AlgEquiv.mul_apply, ih, Function.iterate_succ_apply']
      have hsymm_eq : ∀ (k : ℕ), k ≤ f.val → ∀ z : WittFq f,
          (wittFqFrob f).symm^[k] z = (wittFqFrob f)^[f.val - k] z := by
        intro k hk z
        apply (wittFqFrob f).injective.iterate k
        have hcancel : ∀ (m : ℕ) (x : WittFq f),
            (wittFqFrob f)^[m] ((wittFqFrob f).symm^[m] x) = x := by
          intro m
          induction m with
          | zero => intro x; simp
          | succ m ihm =>
            intro x
            rw [Function.iterate_succ_apply, Function.iterate_succ_apply',
              (wittFqFrob f).apply_symm_apply, ihm]
        rw [hcancel, ← Function.iterate_add_apply, Nat.add_sub_of_le hk, wittFqFrob_iterate_f]
      have hmod_iter : ∀ (m : ℕ) (z : WittFq f),
          (wittFqFrob f)^[m] z = (wittFqFrob f)^[m % f.val] z := by
        intro m z
        have hdm : f.val * (m / f.val) + m % f.val = m := Nat.div_add_mod m f.val
        conv_lhs => rw [← hdm, Function.iterate_add_apply]
        have hmul_iter : ∀ (q : ℕ) (x : WittFq f), (wittFqFrob f)^[f.val * q] x = x := by
          intro q
          induction q with
          | zero => intro x; simp
          | succ q ihq =>
            intro x
            rw [Nat.mul_succ, Function.iterate_add_apply, wittFqFrob_iterate_f, ihq]
        rw [hmul_iter]
      change (wittFqFrob f)^[j.val] (((wittFqFrob f).symm ^ i.val) w) = (wittFqFrob f)^[r.val] w
      rw [hpow_symm, hsymm_eq i.val i.isLt.le, ← Function.iterate_add_apply, hmod_iter]
    have hr_iff : r.val = 0 ↔ i = j := by
      simp only [r, Fin.ext_iff]
      constructor
      · intro hmod
        have hdvd : f.val ∣ j.val + (f.val - i.val) := Nat.dvd_of_mod_eq_zero hmod
        rcases hdvd with ⟨k, hk⟩
        have hlt1 : j.val + (f.val - i.val) < 2 * f.val := by omega
        have hpos : 0 < j.val + (f.val - i.val) := by omega
        have hk1 : k = 1 := by nlinarith
        subst hk1
        rw [mul_one] at hk
        omega
      · intro hij
        rw [hij, Nat.add_sub_of_le j.isLt.le, Nat.mod_self]
    have hwt0 := coleman_hasHTWeightAt f hfix ht1 r
    have hite : (if i = j then (1 : ℤ) else 0) = (if r.val = 0 then 1 else 0) := by
      by_cases h : i = j
      · rw [ite_eq_left h, ite_eq_left (hr_iff.mpr h)]
      · rw [ite_eq_right h, ite_eq_right (mt hr_iff.mp h)]
    rw [hite]
    rcases hwt0 with ⟨_, c, hc0, hc⟩
    refine ⟨fun w => Eventually.of_forall fun g => gal_fixes_wittFqEmbAt f (toGp g) (hfix g) j w,
      c, hc0, ?_⟩
    filter_upwards [hc] with g hg
    have hval : (ψ_basis i g : WittFq f) = σInv i (ψ₀ g : WittFq f) := rfl
    rw [hval, hemb_comp]
    exact hg
  exact exists_prescribed_weight_crystalline_char
    (wittFqEmbAt f)
    (fun j w => Eventually.of_forall fun g => gal_fixes_wittFqEmbAt f (toGp g) (hfix g) j w)
    ψ_basis hperiod hweights a

end PrescribedWeightGeneral

end New.Congruences.FontaineLaffaille
