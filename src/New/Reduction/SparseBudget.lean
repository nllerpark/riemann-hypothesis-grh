-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
/-
Adapted material and project-specific additions.
Upstream proof: Levent Alpöge. Readable edition: Copyright 2026 Anthropic, PBC.
Modifications and original contributions: Copyright (c) 2026 Park Junhu.
SPDX-License-Identifier: Apache-2.0
Source details and retained third-party credits: FILE_PROVENANCE_MANIFEST.tsv and ATTRIBUTION.md.
-/
import New.Reduction.LogarithmicBudget
import New.Reduction.Data.Existence
import New.Reduction.Zeros.PrimeNumberTheorem

/- The level and norm-witness construction below adapts New.Reduction.Data.Existence
by Levent Alpöge and collaborators. The sparse support has its own scale. -/

namespace New
open Finset Behrend Real Filter NumberField ClassGroup NeZero QuadField

/-- Build the complete admissible datum with support chosen at a second scale. -/
lemma Parameters.IsLargeScale.exists_separate_sparse_data {P : Parameters} {x n k : ℕ} {W V : ℝ}
    (h_scale : P.IsLargeScale n (log x) W)
    (h_sparseScale : P.IsLargeScale k (log x) V) (hVW : V ≤ W)
    (h_window : ∀ k : ℕ, 1 < k → ((P.q₀ * P.d : ℕ) : ℝ) ^ k ≤ W ^ (n + 7) →
      ∀ U ∈ Set.Icc W (W ^ (n + 7)), ∃ p : ℕ,
        p.Prime ∧ p ≡ 1 [MOD (P.q₀ * P.d) ^ k] ∧ log p ∈ Set.Icc U (U + W)) :
    ∃ (m r s b : ℕ) (T : Finset (P.Φ s)) (g : Fin 2 → ℕ) (α : 𝓞 P.K) (N : ℕ) (β : 𝓞 (P.E s)),
      P.IsAdmissibleData x W m r s b T g α N β ∧ (towerDeg s : ℝ) ≤ #T * V ^ 6 := by
  have hV_nonneg : 0 ≤ V := zero_le_one.trans h_sparseScale.one_le
  have hW_one : 1 ≤ W := h_scale.one_le
  have hW_pos : 0 < W := by linarith
  have hy : 100 ≤ log x := h_scale.hundred_le
  have h_large : 2e6 * log x ≤ W := h_scale.mul_y_le_W
  have hx_pos : (0 : ℝ) < x := by linarith [log_le_self x.cast_nonneg]
  have hW_le : W ≤ exp (log x / 2) :=
    (log_le_iff_le_exp hW_pos).1 (by linarith [log_nonneg hW_one, h_scale.log_W_le])
  -- ranks and field; `W ≤ m ≤ 2 ^ s ≤ W ^ n` and `q₂ s ^ 2 ≤ W ^ n`
  obtain ⟨m, r, s, hm, hr, -, hr_upper, ⟨e, hm_pow, hs_eq⟩, -, hs⟩ :=
    exists_isLeast_two_pow_three_pow (y := log x) (by linarith)
  have h_pow : 2 ^ s = m ^ 22 := by rw [hm_pow, hs_eq, pow_mul]
  have h_two_pow : 2 ^ s ≤ W ^ n := h_scale.two_pow_le hs
  have hm_le : m ≤ W ^ n :=
    h_two_pow.trans' (mod_cast (Nat.le_self_pow (by norm_num) m).trans h_pow.ge)
  have hm_lower : exp (log x / 2) ≤ m := hm.1.2
  -- places
  obtain ⟨T, h_class_T, h_card, h_sparse⟩ := P.exists_isSparse_of_ranks (by linarith) h_sparseScale.n_pos
    hm_lower hr_upper h_pow hs (hVW.trans hW_le) (h_sparseScale.two_pow_le hs)
    (by linarith [h_sparseScale.mul_y_le_W]) h_sparseScale.pow_le h_sparseScale.mul_two_pow_le
  -- scales and weights
  obtain ⟨b, hb, hb_eq, hL, -⟩ := h_scale.exists_isLeast_dvd_log_log_mem_Icc hs
  set L : ℝ := log b
  have hL_sq : W ^ 2 ≤ L := (pow_le_pow_right₀ hW_one (by norm_num)).trans hL.1
  have hL_large : 2e8 * W ≤ L := by nlinarith only [hL_sq, h_large, hy]
  have hm_mul : L ≤ m * L := le_mul_of_one_le_left (by linarith) (by linarith)
  have hx_le : x ≤ ⌊exp W⌋₊ := Nat.le_floor ((log_le_iff_le_exp hx_pos).1 (by linarith))
  have hb_ge : ⌊exp W⌋₊ ≤ b :=
    Nat.le_of_dvd (mod_cast (exp_pos L).trans_eq hb_eq) (dvd_of_mul_left_dvd hb.1.1)
  let κ (τ : P.Φ s) : ℕ := if τ ∈ T then b else x * b / ⌊exp W⌋₊
  have hκ (τ : P.Φ s) : (κ τ : ℝ) ∈ Set.Icc 1 (exp L) := by
    simpa [hb_eq] using ite_mul_div_mem_Icc (mod_cast hx_pos) hx_le hb_ge (τ ∈ T)
  -- primes and level, from windows that start in `[L, 24 m L] ⊆ [W, W ^ (n + 7)]`
  replace h_window (U : ℝ) (h_lower : L ≤ U) (h_upper : U ≤ 24 * m * L) :
      ∃ p : ℕ, p.Prime ∧ p ≡ 1 [MOD P.q₂ s ^ 2] ∧ log p ∈ Set.Icc U (U + W) := by
    have h_top : 24 * L ≤ W ^ 7 := by
      nlinarith only [hL.2, one_le_pow₀ (n := 6) hW_one, h_large, hy]
    have h_modulus : (P.q₂ s ^ 2 : ℕ) ≤ W ^ (n + 7) :=
      (h_scale.q₂_sq_le hs).trans (pow_le_pow_right₀ hW_one (n.le_add_right 7))
    rw [Parameters.q₂, ← pow_mul] at h_modulus ⊢
    refine h_window _ (by omega) (mod_cast h_modulus) U ⟨by linarith, ?_⟩
    calc U ≤ m * (24 * L) := by linarith
      _ ≤ W ^ (n + 7) := by grw [hm_le, h_top, pow_add]
  have h_classNumber_le : (2 * classNumber P.K + 2) * W ≤ L := by
    grw [h_scale.classNumber_le, ← sq, hL_sq]
  obtain ⟨p₀, p₁, α, h_ne, hp₀, hp₁, h_norm⟩ := P.exists_prime_pair_norm s hW_pos h_classNumber_le
    fun U hU ↦ h_window U (by linarith [hU.1]) (by linarith [hU.2])
  have hg : ∀ i : Fin 2, P.IsPrincipalLevelPrime s L (![p₀, p₁] i) :=
    Fin.forall_fin_two.2 ⟨hp₀, hp₁⟩
  have hm_two : 2 ≤ m := mod_cast (by linarith : (2 : ℝ) ≤ m)
  obtain ⟨N, β, hN, hN_mod, hN_log, hβ⟩ := P.exists_prime_log_mem_Icc_mul_star_eq hm_two
    (by linarith) hL_sq hκ (hp₀.mul_mem_Icc hp₁) (h_scale.q₁_mul_d_le_exp hs hL.1)
    fun U hU ↦ h_window U (hm_mul.trans hU.1) hU.2
  exact ⟨m, r, s, b, T, ![p₀, p₁], α, N, β,
    { isLeast_m := by simpa [exp_half, exp_log hx_pos] using hm
      isLeast_r := by simpa [exp_five_mul_log hx_pos] using hr
      two_pow_eq := h_pow, isLeast_b := hb
      placeClass_eq_neg_one := h_class_T, towerDeg_le := by grw [h_card, hVW, hL.1]
      sparse := h_sparse
      levelPrime_prime i := (hg i).prime, levelPrime_modEq_one i := (hg i).modEq_one
      levelPrime_injective := Matrix.injective_pair_iff_ne.2 h_ne
      levelPrime_mem i := by simpa only [hb_eq] using (hg i).mem_Icc
      α_mul_star := h_norm
      N_prime := hN, N_modEq_one := hN_mod, log_N_mem := hN_log, β_mul_star := hβ }, h_card⟩

theorem eventually_exists_separate_sparse_data (P : Parameters) {ε δ : ℝ}
    (hδ : 0 < δ) (hδε : δ ≤ ε) (hε_lt : ε < 1 / 100) :
    ∀ᶠ x : ℕ in atTop, ∃ D : Data P, D.x = x ∧
      D.logB ∈ Set.Icc ((x : ℝ) ^ ε) ((x : ℝ) ^ ε + 1) ∧
      (x : ℝ) ^ (1/2 : ℝ) ≤ D.m ∧ (x : ℝ) ^ (ε / 12) ≤ D.logX₁ ∧
      (#D.aPlaces : ℝ) ≤ #D.bPlaces * (x : ℝ) ^ δ := by
  have hε := hδ.trans_le hδε
  obtain ⟨n, h_scale⟩ := P.exists_eventually_isLargeScale hε hε_lt
  obtain ⟨k, h_support⟩ := P.exists_eventually_isLargeScale hδ (hδε.trans_lt hε_lt)
  have h_four : 4 ∣ P.q₀ * P.d := Dvd.dvd.mul_right (.trans (by norm_num) P.dvd_q₀) P.d
  have hW : Tendsto (fun x : ℕ ↦ (x : ℝ) ^ (ε / 6)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
  have h_two : ∀ᶠ x : ℕ in atTop, (2 : ℝ) ≤ (x : ℝ) ^ (ε / 12) :=
    ((tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 2
  filter_upwards [h_scale, h_support, hW.eventually (exists_prime_modEq_one_log_mem _ (n + 7) h_four),
    eventually_ge_atTop 1, h_two] with x hx hv h_window hx_one hx_two
  have hx_ge : (1 : ℝ) ≤ x := mod_cast hx_one
  have hVW : (x : ℝ) ^ (δ / 6) ≤ (x : ℝ) ^ (ε / 6) :=
    rpow_le_rpow_of_exponent_le hx_ge (by linarith)
  obtain ⟨m, r, s, b, T, g, α, N, β, h_adm, hc⟩ :=
    hx.exists_separate_sparse_data hv hVW h_window
  obtain ⟨D, hf, hx₁, hL⟩ := h_adm.exists_hasFields hx
  have hxeq : D.x = x := by rw [← hf.natX_eq, ← D.exp_logX]
  have hcount : (#D.bPlaces : ℕ) = #T := by
    obtain rfl := hf.towerExp_eq
    rw [eq_of_heq hf.bPlaces_heq]
  refine ⟨D, hxeq, by simpa only [rpow_div_six_pow_six] using hL, ?_, ?_, ?_⟩
  · rw [← hxeq, Data.x, ← exp_mul, mul_one_div]
    exact (Set.mem_Icc.1 D.m_mem).1
  · have h_sq : (x : ℝ) ^ (ε / 6) = (x : ℝ) ^ (ε / 12) * (x : ℝ) ^ (ε / 12) := by
      rw [← rpow_add (by positivity)]
      ring_nf
    nlinarith
  · rw [hcount, D.card_aPlaces, hf.towerExp_eq]
    simpa only [rpow_div_six_pow_six] using hc

open DirichletCharacter ZMod

lemma Data.primeRemainder_le_sparse_ratio_of_cost {P : Parameters} (D : Data P) {C : ℝ} (hC : 0 ≤ C)
    (cost : D.m*D.totalRemainder ≤ C*(D.f*D.a*D.logB^4)) {u : ℝ}
    (hu : (#D.aPlaces : ℝ) ≤ #D.bPlaces * u) :
    primeRemainder P.d P.q₀ D.x ≤ C * P.q₀.totient * (u * D.logB ^ 4) / D.m +
      |primeRemainder P.d P.q₀ D.x₁| + u * |primeRemainder P.d 1 D.x₁| := by
  -- Write `R_{q₀}(x)` through the total remainder, divide the main inequality by `m a #Φ_b`, and
  -- use `f = φ(q₀) #Φ_a` and `#Φ_a ≤ #Φ_b log b`, where `Φ_a = D.aPlaces` and `Φ_b = D.bPlaces`.
  have hm : (0 : ℝ) < D.m := Data.HasLogBound.pos D
  have ha : (0 : ℝ) < D.a := Data.HasLogBound.pos D
  have h_logB_pos : 0 < D.logB := Data.HasLogBound.pos D
  have h_aPlaces_pos : (0 : ℝ) < #D.aPlaces := by
    rw [D.card_aPlaces]
    exact Data.HasLogBound.pos D
  have h_card : (#D.aPlaces : ℝ) ≤ #D.bPlaces * D.logB := by
    rw [D.card_aPlaces]
    exact D.towerDeg_le_card_bPlaces_mul
  have h_bPlaces_pos : (0 : ℝ) < #D.bPlaces :=
    (mul_pos_iff_of_pos_right h_logB_pos).1 (h_aPlaces_pos.trans_le h_card)
  have h_ratio : (#D.aPlaces : ℝ) / #D.bPlaces ≤ u := (div_le_iff₀' h_bPlaces_pos).2 hu
  have h_main : D.totalRemainder ≤ C * (D.f * D.a * D.logB ^ 4) / D.m :=
    (le_div_iff₀' hm).2 cost
  calc primeRemainder P.d P.q₀ D.x
      = D.totalRemainder / (D.a * #D.bPlaces) + primeRemainder P.d P.q₀ D.x₁ -
          #D.aPlaces / #D.bPlaces * primeRemainder P.d 1 D.x₁ := by
        rw [D.totalRemainder_eq]
        field
    _ ≤ C * (D.f * D.a * D.logB ^ 4) / D.m / (D.a * #D.bPlaces) + |primeRemainder P.d P.q₀ D.x₁| +
          #D.aPlaces / #D.bPlaces * |primeRemainder P.d 1 D.x₁| := by
        grw [h_main, le_abs_self (primeRemainder P.d P.q₀ D.x₁), sub_eq_add_neg, ← mul_neg,
          neg_le_abs]
    _ = C * P.q₀.totient * (#D.aPlaces / #D.bPlaces * D.logB ^ 4) / D.m +
          |primeRemainder P.d P.q₀ D.x₁| +
          #D.aPlaces / #D.bPlaces * |primeRemainder P.d 1 D.x₁| := by
        rw [D.f_eq_card_aPlaces_mul, Nat.cast_mul]
        field
    _ ≤ C * P.q₀.totient * (u * D.logB ^ 4) / D.m + |primeRemainder P.d P.q₀ D.x₁| +
          u * |primeRemainder P.d 1 D.x₁| := by grw [h_ratio]

end New
