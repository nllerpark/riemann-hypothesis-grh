/-
Copyright (c) 2026 Park Junhu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Park Junhu
-/
import Lib.PadicHodge.PeriodRings.Ainf
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Derivative

/-!
# Lubin–Tate Polynomials, Torsion Towers, and Tate Modules

Constructs the Lubin–Tate polynomial `f(X) = p X + X^q` (`q = p^f`), its iterates
`ltIter p q n`, and their torsion tower in `ℂ_[p]`:

1. `ltPoly R π q`: the canonical Lubin–Tate polynomial `π X + X^q ∈ R[X]`.
2. `ltIter R π q n`: the `n`-fold iterate `f^[n] ∈ R[X]` with `ltIter_monic`,
   `ltIter_natDegree`, and `ltIter_eval_zero`.
3. `norm_lt_one_of_ltIter_eval_eq_zero`: every root of `f^[n]` in `ℂ_[p]` lies in the
   open unit ball `‖x‖ < 1` (`𝔪_{ℂ_p}`).
4. `ltIter_derivative_ne_zero_of_root`: every root of `f^[n]` in `ℂ_[p]` is simple
   (`(f^[n])'(x) ≠ 0`), establishing separability of the torsion tower.
5. `LTTorsion p f n`: the `n`-th torsion level `{x : ℂ_[p] // (ltIter ℂ_[p] p (p^f) n).eval x = 0}`
   with transition maps `x ↦ f(x)` and the `Gp p`-action.
6. `LTTateModule p f`: the inverse limit `{(x_n)_{n : ℕ} | x_0 = 0 ∧ ∀ n, f(x_{n+1}) = x_n}`
   equipped with its canonical `Gp p`-action.
-/

noncomputable section

namespace New.Congruences.FontaineLaffaille

open New New.Period Polynomial

/-! ### Lubin–Tate polynomials and their iterates -/

section Polynomials

variable (R : Type*) [CommRing R]

/-- The canonical Lubin–Tate polynomial `f(X) = π X + X^q ∈ R[X]`. -/
def ltPoly (π : R) (q : ℕ) : Polynomial R :=
  C π * X + X ^ q

/-- The `n`-fold composition iterate `f^[n]` of the Lubin–Tate polynomial. -/
def ltIter (π : R) (q : ℕ) : ℕ → Polynomial R
  | 0 => X
  | n + 1 => (ltIter π q n).comp (ltPoly R π q)

variable {R}

lemma ltPoly_eval (π : R) (q : ℕ) (x : R) :
    (ltPoly R π q).eval x = π * x + x ^ q := by
  simp [ltPoly]

lemma ltIter_zero (π : R) (q : ℕ) : ltIter R π q 0 = X := rfl

lemma ltIter_succ (π : R) (q : ℕ) (n : ℕ) :
    ltIter R π q (n + 1) = (ltIter R π q n).comp (ltPoly R π q) := rfl

lemma ltIter_eval_succ (π : R) (q : ℕ) (n : ℕ) (x : R) :
    (ltIter R π q (n + 1)).eval x = (ltIter R π q n).eval (π * x + x ^ q) := by
  rw [ltIter_succ, Polynomial.eval_comp, ltPoly_eval]

lemma ltIter_eval_zero (π : R) {q : ℕ} (hq : 1 ≤ q) (n : ℕ) :
    (ltIter R π q n).eval 0 = 0 := by
  induction n with
  | zero => simp [ltIter_zero]
  | succ n ih =>
    rw [ltIter_eval_succ, mul_zero, zero_pow (by omega), add_zero]
    exact ih

lemma ltPoly_natDegree [Nontrivial R] (π : R) {q : ℕ} (hq : 2 ≤ q) :
    (ltPoly R π q).natDegree = q := by
  rw [ltPoly, add_comm]
  have hlt : (C π * X).natDegree < (X ^ q : Polynomial R).natDegree := by
    rw [Polynomial.natDegree_X_pow]
    calc (C π * X).natDegree ≤ (C π).natDegree + X.natDegree := Polynomial.natDegree_mul_le
      _ ≤ 0 + 1 := by simp [Polynomial.natDegree_C]
      _ < q := by omega
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]

lemma ltPoly_monic [Nontrivial R] (π : R) {q : ℕ} (hq : 2 ≤ q) :
    (ltPoly R π q).Monic := by
  rw [ltPoly, add_comm]
  have hlt : (C π * X).degree < (X ^ q : Polynomial R).degree := by
    rw [Polynomial.degree_X_pow]
    calc (C π * X).degree ≤ (C π).degree + X.degree := Polynomial.degree_mul_le _ _
      _ ≤ 0 + 1 := by
          gcongr
          · exact Polynomial.degree_C_le
          · exact Polynomial.degree_X_le
      _ < (q : WithBot ℕ) := by exact_mod_cast (by omega : 1 < q)
  exact (Polynomial.monic_X_pow q).add_of_left hlt

lemma ltIter_monic [Nontrivial R] (π : R) {q : ℕ} (hq : 2 ≤ q) (n : ℕ) :
    (ltIter R π q n).Monic := by
  induction n with
  | zero => exact Polynomial.monic_X
  | succ n ih =>
    rw [ltIter_succ]
    exact ih.comp (ltPoly_monic π hq) (by rw [ltPoly_natDegree π hq]; omega)

lemma ltIter_natDegree [Nontrivial R] [NoZeroDivisors R] (π : R) {q : ℕ} (hq : 2 ≤ q) (n : ℕ) :
    (ltIter R π q n).natDegree = q ^ n := by
  induction n with
  | zero => simp [ltIter_zero]
  | succ n ih =>
    rw [ltIter_succ, Polynomial.natDegree_comp, ih, ltPoly_natDegree π hq, pow_succ]

lemma ltPoly_derivative (π : R) (q : ℕ) :
    Polynomial.derivative (ltPoly R π q) = C π + C (q : R) * X ^ (q - 1) := by
  cases q with
  | zero => simp [ltPoly]
  | succ q' =>
    simp [ltPoly, Polynomial.derivative_add]

lemma ltIter_derivative_succ (π : R) (q : ℕ) (n : ℕ) :
    Polynomial.derivative (ltIter R π q (n + 1)) =
      (Polynomial.derivative (ltIter R π q n)).comp (ltPoly R π q) *
        Polynomial.derivative (ltPoly R π q) := by
  rw [ltIter_succ, Polynomial.derivative_comp, mul_comm]

end Polynomials

/-! ### Roots in `ℂ_[p]`, open unit ball, and separability -/

section PadicRoots

variable {p : ℕ} [hp : ThePrime p]

lemma norm_p_lt_one : ‖(p : ℂ_[p])‖ < 1 := by
  have : Fact p.Prime := ⟨hp.out⟩
  have h : ‖(p : ℂ_[p])‖ = ‖(p : ℚ_[p])‖ := by
    have h1 := norm_algebraMap' ℂ_[p] (p : ℚ_[p])
    simpa [map_natCast] using h1
  rw [h]
  exact Padic.norm_p_lt_one

lemma norm_p_pos : 0 < ‖(p : ℂ_[p])‖ := by
  rw [norm_pos_iff]
  exact Nat.cast_ne_zero.mpr hp.out.ne_zero

/-- If `‖x‖ ≥ 1` in `ℂ_[p]` and `q ≥ 2`, then `‖p * x + x^q‖ = ‖x‖^q ≥ 1`. -/
lemma norm_ltPoly_ge_one_of_norm_ge_one {q : ℕ} (hq : 2 ≤ q) {x : ℂ_[p]} (hx : 1 ≤ ‖x‖) :
    1 ≤ ‖(p : ℂ_[p]) * x + x ^ q‖ := by
  have hx_pos : 0 < ‖x‖ := lt_of_lt_of_le zero_lt_one hx
  have h1 : ‖(p : ℂ_[p]) * x‖ < ‖x ^ q‖ := by
    rw [norm_mul, norm_pow]
    have hpow : ‖x‖ ≤ ‖x‖ ^ q := by
      calc ‖x‖ = ‖x‖ ^ 1 := (pow_one _).symm
        _ ≤ ‖x‖ ^ q := pow_le_pow_right₀ hx (by omega)
    calc ‖(p : ℂ_[p])‖ * ‖x‖ < 1 * ‖x‖ := by nlinarith [norm_p_lt_one (p := p)]
      _ = ‖x‖ := one_mul _
      _ ≤ ‖x‖ ^ q := hpow
  have hultra : ‖(p : ℂ_[p]) * x + x ^ q‖ = ‖x ^ q‖ := by
    rw [add_comm]
    exact IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h1.ne' |>.trans (max_eq_left h1.le)
  rw [hultra, norm_pow]
  exact one_le_pow₀ hx

/-- Every root of `f^[n]` in `ℂ_[p]` lies in the open unit ball `‖x‖ < 1`. -/
theorem norm_lt_one_of_ltIter_eval_eq_zero {q : ℕ} (hq : 2 ≤ q) (n : ℕ) {x : ℂ_[p]}
    (hx : (ltIter (ℂ_[p]) (p : ℂ_[p]) q n).eval x = 0) : ‖x‖ < 1 := by
  induction n generalizing x with
  | zero =>
    simp only [ltIter_zero, Polynomial.eval_X] at hx
    rw [hx, norm_zero]
    exact zero_lt_one
  | succ n ih =>
    rw [ltIter_eval_succ] at hx
    have hfx : ‖(p : ℂ_[p]) * x + x ^ q‖ < 1 := ih hx
    by_contra hge
    have h1 := norm_ltPoly_ge_one_of_norm_ge_one hq (not_lt.mp hge)
    linarith

/-- At any `x ∈ ℂ_[p]` with `‖x‖ < 1` and `q = p^f` (`f ≥ 1`), the derivative `f'(x)` is nonzero. -/
lemma ltPoly_derivative_eval_ne_zero {f : ℕ} (hf : 1 ≤ f) {x : ℂ_[p]} (hx : ‖x‖ < 1) :
    (Polynomial.derivative (ltPoly (ℂ_[p]) (p : ℂ_[p]) (p ^ f))).eval x ≠ 0 := by
  rw [ltPoly_derivative]
  simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X]
  have hq : 2 ≤ p ^ f := by
    calc 2 ≤ p := hp.out.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ f := Nat.pow_le_pow_right hp.out.pos hf
  have hnorm_q : ‖((p ^ f : ℕ) : ℂ_[p])‖ ≤ ‖(p : ℂ_[p])‖ := by
    rw [Nat.cast_pow, norm_pow]
    calc ‖(p : ℂ_[p])‖ ^ f ≤ ‖(p : ℂ_[p])‖ ^ 1 :=
          pow_le_pow_of_le_one (norm_nonneg _) (norm_p_lt_one (p := p)).le hf
      _ = ‖(p : ℂ_[p])‖ := pow_one _
  have hnorm_xpow : ‖x ^ (p ^ f - 1)‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg x) hx (by omega)
  have hlt : ‖((p ^ f : ℕ) : ℂ_[p]) * x ^ (p ^ f - 1)‖ < ‖(p : ℂ_[p])‖ := by
    rw [norm_mul]
    calc ‖((p ^ f : ℕ) : ℂ_[p])‖ * ‖x ^ (p ^ f - 1)‖
        ≤ ‖(p : ℂ_[p])‖ * ‖x ^ (p ^ f - 1)‖ := by gcongr
      _ < ‖(p : ℂ_[p])‖ * 1 := by
          exact mul_lt_mul_of_pos_left hnorm_xpow (norm_p_pos (p := p))
      _ = ‖(p : ℂ_[p])‖ := mul_one _
  intro hzero
  have hultra : ‖(p : ℂ_[p]) + ((p ^ f : ℕ) : ℂ_[p]) * x ^ (p ^ f - 1)‖ = ‖(p : ℂ_[p])‖ :=
    (IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne').trans (max_eq_left hlt.le)
  rw [hzero, norm_zero] at hultra
  linarith [norm_p_pos (p := p)]

/-- Every root of `f^[n]` in `ℂ_[p]` is simple: `(f^[n])'(x) ≠ 0`. -/
theorem ltIter_derivative_ne_zero_of_root {f : ℕ} (hf : 1 ≤ f) (n : ℕ) {x : ℂ_[p]}
    (hx : (ltIter (ℂ_[p]) (p : ℂ_[p]) (p ^ f) n).eval x = 0) :
    (Polynomial.derivative (ltIter (ℂ_[p]) (p : ℂ_[p]) (p ^ f) n)).eval x ≠ 0 := by
  have hq : 2 ≤ p ^ f := by
    calc 2 ≤ p := hp.out.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ f := Nat.pow_le_pow_right hp.out.pos hf
  induction n generalizing x with
  | zero =>
    simp [ltIter_zero]
  | succ n ih =>
    rw [ltIter_derivative_succ, Polynomial.eval_mul, Polynomial.eval_comp]
    have hx_lt : ‖x‖ < 1 := norm_lt_one_of_ltIter_eval_eq_zero hq (n + 1) hx
    have hfx : (ltIter (ℂ_[p]) (p : ℂ_[p]) (p ^ f) n).eval ((ltPoly (ℂ_[p]) (p : ℂ_[p]) (p ^ f)).eval x) = 0 := by
      simpa [ltIter_succ, Polynomial.eval_comp] using hx
    exact mul_ne_zero (ih hfx) (ltPoly_derivative_eval_ne_zero hf hx_lt)

/-! ### Torsion tower and Lubin–Tate Tate module with `Gp p`-action -/

/-- `Gp p` preserves evaluation of `ltIter (p) (p^f) n` on `ℂ_[p]`. -/
lemma gal_eval_ltIter (g : Gp p) (q n : ℕ) (x : ℂ_[p]) :
    (ltIter (ℂ_[p]) (p : ℂ_[p]) q n).eval (g • x) =
      g • (ltIter (ℂ_[p]) (p : ℂ_[p]) q n).eval x := by
  induction n generalizing x with
  | zero => simp [ltIter_zero]
  | succ n ih =>
    rw [ltIter_eval_succ, ltIter_eval_succ, ← ih]
    congr 1
    let φ := MulSemiringAction.toRingHom (Gp p) ℂ_[p] g
    change (p : ℂ_[p]) * φ x + (φ x) ^ q = φ ((p : ℂ_[p]) * x + x ^ q)
    simp [map_add, map_mul, map_pow, map_natCast]

/-- The `n`-th Lubin–Tate torsion level `Λ_n = {x ∈ ℂ_[p] | f^[n](x) = 0}`. -/
def LTTorsion (p f n : ℕ) [ThePrime p] : Type :=
  {x : ℂ_[p] // (ltIter (ℂ_[p]) (p : ℂ_[p]) (p ^ f) n).eval x = 0}

/-- `Gp p`-action on `LTTorsion p f n`. -/
def LTTorsion.galAct {f n : ℕ} (g : Gp p) (x : LTTorsion p f n) : LTTorsion p f n :=
  ⟨g • x.1, by rw [gal_eval_ltIter, x.2, smul_zero]⟩

/-- The Lubin–Tate Tate module `T_p(ℱ_f) = varprojlim_n Λ_n` as compatible sequences
`(x_n)_{n : ℕ}` in `ℂ_[p]` with `x_0 = 0` and `f(x_{n+1}) = x_n`. -/
structure LTTateModule (p f : ℕ) [ThePrime p] where
  seq : ℕ → ℂ_[p]
  seq_zero : seq 0 = 0
  seq_compat : ∀ n : ℕ, (p : ℂ_[p]) * seq (n + 1) + seq (n + 1) ^ (p ^ f) = seq n

lemma LTTateModule.eval_ltIter_eq_zero {f : ℕ} (t : LTTateModule p f) (n : ℕ) :
    (ltIter (ℂ_[p]) (p : ℂ_[p]) (p ^ f) n).eval (t.seq n) = 0 := by
  induction n with
  | zero => simpa [ltIter_zero] using t.seq_zero
  | succ n ih =>
    rw [ltIter_eval_succ, t.seq_compat n]
    exact ih

/-- `Gp p`-action on the Lubin–Tate Tate module `LTTateModule p f`. -/
def LTTateModule.galAct {f : ℕ} (g : Gp p) (t : LTTateModule p f) : LTTateModule p f where
  seq n := g • t.seq n
  seq_zero := by rw [t.seq_zero, smul_zero]
  seq_compat n := by
    let φ := MulSemiringAction.toRingHom (Gp p) ℂ_[p] g
    have h := congrArg φ (t.seq_compat n)
    simpa [φ, map_add, map_mul, map_pow, map_natCast] using h

end PadicRoots

end New.Congruences.FontaineLaffaille
