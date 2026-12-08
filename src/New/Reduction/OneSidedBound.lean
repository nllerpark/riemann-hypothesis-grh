-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
/-
Modified from the readable-edition source.
Upstream proof: Levent Alpöge. Readable edition: Copyright 2026 Anthropic, PBC.
Modifications and original contributions: Copyright (c) 2026 Park Junhu.
SPDX-License-Identifier: Apache-2.0
Source details and retained third-party credits: FILE_PROVENANCE_MANIFEST.tsv and ATTRIBUTION.md.
-/
import New.Reduction.SparseBudget
import Lib.Analytic.Landau
import Lib.Analytic.QuadraticTwist
import Statements

/-!
# The one-sided prime bound from the A21 retained covolume and A22 separate support scales

The high-cutoff PNT estimate, congruence conversion and final character argument are
retained from the upstream proof by Alpöge and collaborators.
-/

open DirichletCharacter Filter Finset Real ZMod
namespace New

/-- Let `q₀ = P.q₀` and `d = P.d` be the modulus and the prime of the parameters `P`, and let
`ε > 0`. Let `R_q(y) = primeRemainder d q y = ∑_{n ≤ y} λ(n) (1/n - 1/y) - log y / φ(q) - c_q`. For
all large integers `x` and all `l ≥ x ^ (ε / 12)`, the values `|R_{q₀}(exp l)|` and `|R₁(exp l)|`
are at most `x ^ (-2)`, by the prime number theorem. -/
lemma eventually_abs_primeRemainder_exp_le (P : Parameters) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℕ in atTop, ∀ l : ℝ, (x : ℝ) ^ (ε / 12) ≤ l →
      |primeRemainder P.d P.q₀ (exp l)| ≤ (x : ℝ) ^ (-2 : ℝ) ∧
      |primeRemainder P.d 1 (exp l)| ≤ (x : ℝ) ^ (-2 : ℝ) := by
  obtain ⟨B, hB⟩ : ∃ B : ℕ, 24 / ε ≤ B := exists_nat_ge (24 / ε)
  have hd : P.d ≠ 2 := by linarith [P.sixty_four_lt_d]
  have h_cop : P.q₀.Coprime P.d := (P.coprime_q₁_d 0).coprime_mul_right
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, ∀ y ≥ Y,
      |primeRemainder P.d P.q₀ y| ≤ 1 / log y ^ B ∧ |primeRemainder P.d 1 y| ≤ 1 / log y ^ B :=
    eventually_atTop.1 ((eventually_abs_primeRemainder_le hd h_cop B).and
      (eventually_abs_primeRemainder_le hd P.d.coprime_one_left B))
  have h_large : ∀ᶠ x : ℕ in atTop, Y ≤ (x : ℝ) ^ (ε / 12) :=
    ((tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop Y
  filter_upwards [h_large, eventually_ge_atTop 1] with x hY_le hx_one l hl
  have hx_ge : (1 : ℝ) ≤ x := mod_cast hx_one
  have hx_pos : (0 : ℝ) < x := one_pos.trans_le hx_ge
  have h_exp : -(ε / 12 * B) ≤ -2 := by linarith [(div_le_iff₀ hε).1 hB]
  have h_small : 1 / log (exp l) ^ B ≤ (x : ℝ) ^ (-2 : ℝ) :=
    calc 1 / log (exp l) ^ B ≤ 1 / ((x : ℝ) ^ (ε / 12)) ^ B := by grw [log_exp, ← hl]
      _ = (x : ℝ) ^ (-(ε / 12 * B)) := by
        rw [← rpow_mul_natCast hx_pos.le, rpow_neg hx_pos.le, one_div]
      _ ≤ (x : ℝ) ^ (-2 : ℝ) := rpow_le_rpow_of_exponent_le hx_ge h_exp
  exact (hY (exp l) (by linarith [add_one_le_exp l])).imp h_small.trans' h_small.trans'

/-- Integer error at the original weight exponent ε and independently chosen support exponent δ. -/
private theorem integer_bound_of_cost (P : Parameters) {ε δ C Q : ℝ} (hC : 0 ≤ C)
    (h_coeff : C*(100001/100000)^4 ≤ Q)
    (traj : ∀ᶠ x : ℕ in atTop, ∃ D : Data P, D.x = x ∧
      D.logB ∈ Set.Icc ((x : ℝ)^ε) ((x : ℝ)^ε+1) ∧ (x : ℝ)^(1/2:ℝ) ≤ D.m ∧
      (x : ℝ)^(ε/12) ≤ D.logX₁ ∧ (#D.aPlaces : ℝ) ≤ #D.bPlaces*(x:ℝ)^δ ∧
      D.m*D.totalRemainder ≤ C*(D.f*D.a*D.logB^4))
    (hδ : 0 < δ) (hδε : δ ≤ ε) (_hε_lt : ε < 1 / 100) :
    ∀ᶠ x : ℕ in atTop, primeRemainder P.d P.q₀ x ≤
      (Q * P.q₀.totient + 2) * (x : ℝ) ^ (-1 / 2 + 4 * ε + δ) := by
  have hε := hδ.trans_le hδε
  have h_hundred : ∀ᶠ x : ℕ in atTop, (100000 : ℝ) ≤ (x : ℝ) ^ ε :=
    ((tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 100000
  filter_upwards [traj,
    eventually_abs_primeRemainder_exp_le P hε, eventually_ge_atTop 1, h_hundred]
    with x ⟨D, hxeq, hL, hm, hx₁, hu, family⟩ h_at_x₁ hx_one h_hundred
  have hx_ge : (1 : ℝ) ≤ x := mod_cast hx_one
  have hx_pos : (0 : ℝ) < x := one_pos.trans_le hx_ge
  obtain ⟨hq, h1⟩ := h_at_x₁ D.logX₁ hx₁
  have h_log_nonneg : 0 ≤ D.logB := (Data.HasLogBound.pos D).le
  have h_log : D.logB ≤ (100001/100000 : ℝ) * (x : ℝ) ^ ε := by linarith [hL.2]
  have h_inv : (x : ℝ) ^ (-2 : ℝ) ≤ (x : ℝ) ^ (-1/2 + 4*ε + δ) :=
    rpow_le_rpow_of_exponent_le hx_ge (by linarith)
  have h_mul : (x : ℝ) ^ δ * (x : ℝ) ^ (-2 : ℝ) ≤ (x : ℝ) ^ (-1/2 + 4*ε + δ) := by
    rw [← rpow_add hx_pos]
    exact rpow_le_rpow_of_exponent_le hx_ge (by linarith)
  have h_main : (x : ℝ) ^ δ * ((x : ℝ) ^ ε) ^ 4 / (x : ℝ) ^ (1/2 : ℝ) =
      (x : ℝ) ^ (-1/2 + 4*ε + δ) := by
    rw [← rpow_mul_natCast hx_pos.le, ← rpow_add hx_pos, ← rpow_sub hx_pos]
    ring_nf
  calc primeRemainder P.d P.q₀ x = primeRemainder P.d P.q₀ D.x := by rw [hxeq]
    _ ≤ C * P.q₀.totient * ((x : ℝ)^δ * D.logB ^ 4) / D.m +
          |primeRemainder P.d P.q₀ D.x₁| + (x : ℝ)^δ * |primeRemainder P.d 1 D.x₁| :=
            D.primeRemainder_le_sparse_ratio_of_cost hC family hu
    _ ≤ C * P.q₀.totient * ((x : ℝ)^δ * ((100001/100000 : ℝ) * (x : ℝ)^ε) ^ 4) /
           (x : ℝ) ^ (1/2 : ℝ) + (x : ℝ) ^ (-2 : ℝ) + (x : ℝ)^δ * (x : ℝ) ^ (-2 : ℝ) := by
      grw [← hm, h_log, hq, h1]
    _ = (C * (100001/100000 : ℝ)^4 * P.q₀.totient) * (x : ℝ)^(-1/2 + 4*ε + δ) +
          (x : ℝ) ^ (-2 : ℝ) + (x : ℝ)^δ * (x : ℝ) ^ (-2 : ℝ) := by rw [← h_main]; ring
    _ ≤ _ := by
      calc
        _ ≤ (Q * P.q₀.totient) * (x : ℝ)^(-1/2 + 4*ε + δ) +
            (x : ℝ)^(-1/2 + 4*ε + δ) + (x : ℝ)^(-1/2 + 4*ε + δ) := by
          exact add_le_add (add_le_add (by gcongr) h_inv) h_mul
        _ = _ := by ring


/-- The integer prime remainder at the logarithmic selection's determinant price. -/
theorem eventually_primeRemainder_natCast_logarithmic (P : Parameters) {ε δ : ℝ}
    (hδ : 0 < δ) (hδε : δ ≤ ε) (hε_lt : ε < 1 / 100) :
    ∀ᶠ x : ℕ in atTop, primeRemainder P.d P.q₀ x ≤
      ((20001/10000:ℝ)*P.q₀.totient+2)*(x:ℝ)^(-1/2+4*ε+δ) := by
  apply integer_bound_of_cost P (C:=2000001/1000000) (by norm_num) (by norm_num) _ hδ hδε hε_lt
  filter_upwards [eventually_exists_separate_sparse_data P hδ hδε hε_lt] with x ⟨D,hx,hL,hm,hX,hu⟩
  exact ⟨D,hx,hL,hm,hX,hu,star_inequality_logarithmic D⟩

/-- Transfer the A22 integer estimate through the portfolio FINER real-scale rounding theorem.
The eventual threshold is allowed to depend on all fixed parameters. -/
private theorem real_bound_of_integer (P : Parameters) {ε δ Q S : ℝ}
    (hQ : 0 ≤ Q) (hQS : Q*(100000/99999) ≤ S)
    (hgrid : ∀ᶠ x : ℕ in atTop, primeRemainder P.d P.q₀ x ≤
      (Q*P.q₀.totient+2)*(x:ℝ)^(-1/2+4*ε+δ))
    (hδ : 0 < δ) (hδε : δ ≤ ε) (hε_lt : ε < 1 / 100) :
    ∀ᶠ y : ℝ in atTop, primeRemainder P.d P.q₀ y ≤
      (S * P.q₀.totient + 16) * y ^ (-1 / 2 + 4 * ε + δ) := by
  let C : ℝ := Q * P.q₀.totient + 2
  let t : ℝ := -1 / 2 + 4 * ε + δ
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have ht_ge : -1 ≤ t := by dsimp [t]; linarith
  have ht_le : t ≤ 0 := by dsimp [t]; linarith
  obtain ⟨N, hN⟩ := eventually_atTop.1
    hgrid
  let y₀ : ℝ := ((max N 100000 : ℕ) : ℝ)
  have h100 : (100000 : ℝ) ≤ y₀ := by dsimp only [y₀]; exact_mod_cast le_max_right N 100000
  have hi : y₀⁻¹ ≤ (1/100000 : ℝ) := by
    simpa only [one_div] using (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<100000) h100)
  have hw : (99999/100000:ℝ) ≤ 1 - y₀⁻¹ := by linarith
  have hw0 : 0 < 1 - y₀⁻¹ := by linarith
  have hwi : (1-y₀⁻¹)⁻¹ ≤ 100000/99999 := by
    rw [inv_eq_one_div, div_le_div_iff₀ hw0 (by norm_num)]
    linarith
  have hwp : (1-y₀⁻¹)^t ≤ 100000/99999 := by
    have h1 : 1-y₀⁻¹ ≤ 1 := by linarith [inv_nonneg.mpr (show 0 ≤ y₀ by linarith)]
    exact (rpow_le_rpow_of_exponent_ge hw0 h1 ht_ge).trans (by rwa [rpow_neg_one])
  filter_upwards [eventually_ge_atTop y₀] with y hy
  have hround (z : ℝ) (hz : y₀ ≤ z) :
      primeRemainder P.d P.q₀ z - primeRemainder P.d P.q₀ ⌊z⌋₊ ≤
        13 * (z - (⌊z⌋₊ : ℝ)) / (⌊z⌋₊ : ℝ) := by
    have hf : 1 ≤ (⌊z⌋₊ : ℝ) := by linarith [Nat.sub_one_lt_floor z]
    simpa only [mul_div_assoc] using (le_abs_self _).trans
      (abs_primeRemainder_sub_le (d := P.d) (q := P.q₀) hf (Nat.floor_le (by linarith)))
  have hf0 : ⌊y₀⌋₊ = max N 100000 := Nat.floor_natCast _
  have h := Portfolio.FINERQuantitative.discrete_to_continuum_rounding
    (f := primeRemainder P.d P.q₀) (y₀ := y₀) (by linarith) hC (by norm_num : (0:ℝ) ≤ 13)
    ht_ge ht_le (fun n hn => hN n (le_trans (le_max_left N 100000) (by rwa [hf0] at hn))) hround hy
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (rpow_nonneg (by linarith) t))
  have h1 := mul_le_mul_of_nonneg_right hwp hC
  have h2 := mul_le_mul_of_nonneg_left hwi (by norm_num : (0:ℝ) ≤ 13)
  rw [div_eq_mul_inv]
  dsimp [C] at h1 ⊢
  nlinarith only [h1,h2, mul_le_mul_of_nonneg_right hQS (Nat.cast_nonneg (α := ℝ) P.q₀.totient)]


/-- Eventual real-scale bound on the live logarithmic-selection path. -/
theorem eventually_primeRemainder_real_logarithmic (P : Parameters) {ε δ : ℝ}
    (hδ : 0 < δ) (hδε : δ ≤ ε) (hε_lt : ε < 1 / 100) :
    ∀ᶠ y : ℝ in atTop, primeRemainder P.d P.q₀ y ≤
      ((10001/5000:ℝ)*P.q₀.totient+16)*y^(-1/2+4*ε+δ) :=
  real_bound_of_integer P (Q:=20001/10000) (by norm_num) (by norm_num)
    (eventually_primeRemainder_natCast_logarithmic P hδ hδε hε_lt) hδ hδε hε_lt


/-- If `q₀ > 0` is even and `d ≡ q₀ / 2 - 1` modulo `q₀`, then `q₀` divides `2 (d + 1)` but not
`d + 1`. This is the form of the congruence in `Parameters`. -/
lemma dvd_two_mul_succ_and_not_dvd_succ {q₀ d : ℕ} (hq₀_pos : 0 < q₀) (hq₀_even : 2 ∣ q₀)
    (hd : d ≡ q₀ / 2 - 1 [MOD q₀]) : q₀ ∣ 2 * (d + 1) ∧ ¬q₀ ∣ d + 1 := by
  obtain ⟨q, rfl⟩ := hq₀_even
  have h_half : 2 * q / 2 - 1 + 1 = q := by omega
  have hd_succ : ((d + 1 : ℕ) : ZMod (2 * q)) = q := by
    rw [natCast_eq_natCast_iff]
    simpa only [h_half] using hd.add_right 1
  constructor
  · rw [← natCast_eq_zero_iff, Nat.cast_mul, hd_succ, ← Nat.cast_mul, natCast_self]
  · rw [← natCast_eq_zero_iff, hd_succ, natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)

end New
