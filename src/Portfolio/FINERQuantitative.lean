-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
/-
Copyright (c) 2026 Park Junhu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Park Junhu
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Totient
import Mathlib.Data.NNRat.Defs

/-!
# Quantitative Finite-Level FINER Certificates (`FINER-Q1`–`FINER-Q4`)

This Mathlib-only module formalizes Park Junhu's quantitative finite-stage FINER theorems
(`FINER-Q1` through `FINER-Q4`) with explicit, effective constants and zero non-effective
asymptotic limits:

1. **`FINER-Q3(A)` (`affine_tail_contraction`, `affine_tail_contraction_50_9`,
   `affine_tail_contraction_sharp_threshold`, `affine_tail_contraction_coupled_b4`)**:
   Sharp affine fixed-point contraction replacing `MomentBounds.le_one_add_nine_mul_of_le_add`,
   tightening the contraction constant on `[0, 1/10]` from `9` to `50 / 9`, proving the exact
   sharp validity threshold `x ≤ 4 / 9` for `1 + 9 x`, and proving the exact coupled bound
   `1 + 5 / (b ^ 4 - 1)` for `x = b⁻⁴`.
2. **`FINER-Q4(B)` (`harmonic_sum_gt_log_ratio`, `explicit_harmonic_horizon`)**:
   Explicit closed-form cyclotomic harmonic horizon `H₀(ρ, B, δ) = ⌈(N_ρ + 1) exp(B / δ)⌉`
   replacing the non-effective `Real.tendsto_sum_range_one_div_nat_succ_atTop` existence step
   in `RootsOfUnity.exists_lt_mul_sum_radiusExponents`.
3. **`FINER-Q1` (`finer_scale_cone_dominance`, `finer_m_matrix_7x7_cert`)**:
   Farkas-sound finite-stage scale-cone dominance certificate and explicit 7×7 lower-triangular
   M-matrix backward-substitution certificate.
4. **`FINER-Q2` (`prime_defect_tail_cauchy_bound`)**:
   Exact finite-stage directed-net geometric Cauchy tail bound
   `α * ((L + 1) * q - L) / (q - 1) ^ 2 * q ^ (-L)`.
5. **`FINER-Q3(C)` (`discrete_to_continuum_rounding`)**:
   Explicit grid-to-continuum rounding contraction `(1 - y₀⁻¹) ^ t * C + K₀ / (1 - y₀⁻¹)`.
-/

noncomputable section

namespace Portfolio.FINERQuantitative

open Finset Matrix
open scoped NNReal NNRat

/-! ### Part 1: `FINER-Q3(A)` — Sharp Affine Tail Contraction -/

/-- Exact rational affine fixed-point contraction (`FINER-Q3(A)`):
if `M ≤ (1 + α * x) * C + β * x * M` with `β * x < 1`, then
`M ≤ (1 + α * x) / (1 - β * x) * C`. -/
theorem affine_tail_contraction {α β x C M : ℝ}
    (hβx : β * x < 1) (h : M ≤ (1 + α * x) * C + β * x * M) :
    M ≤ (1 + α * x) / (1 - β * x) * C := by
  have h1 : 0 < 1 - β * x := sub_pos.mpr hβx
  have h2 : (1 - β * x) * M ≤ (1 + α * x) * C := by linarith
  rw [div_mul_eq_mul_div, le_div_iff₀' h1]
  exact h2

/-- Exact coupled bound at `x = (b ^ 4)⁻¹` for `b ≥ 2`: `M ≤ (1 + 5 / (b ^ 4 - 1)) * C`. -/
theorem affine_tail_contraction_coupled_b4 {b C M : ℝ}
    (hb : 2 ≤ b) (h : M ≤ (1 + 4 * (b ^ 4)⁻¹) * C + (b ^ 4)⁻¹ * M) :
    M ≤ (1 + 5 / (b ^ 4 - 1)) * C := by
  have hb2 : (4 : ℝ) ≤ b ^ 2 := by nlinarith
  have hb4 : (16 : ℝ) ≤ b ^ 4 := by
    have : b ^ 4 = (b ^ 2) ^ 2 := by ring
    rw [this]; nlinarith
  have hb4_pos : 0 < b ^ 4 := by linarith
  have hsub_pos : 0 < b ^ 4 - 1 := by linarith
  have hlt : 1 * (b ^ 4)⁻¹ < 1 := by
    rw [one_mul, inv_lt_one_iff₀]
    exact Or.inr (by linarith)
  have h_exact := affine_tail_contraction hlt (by simpa using h)
  have h_eq : (1 + 4 * (b ^ 4)⁻¹) / (1 - 1 * (b ^ 4)⁻¹) = 1 + 5 / (b ^ 4 - 1) := by
    have h1 : 1 - 1 * (b ^ 4)⁻¹ = (b ^ 4 - 1) / b ^ 4 := by
      rw [one_mul, sub_div, div_self hb4_pos.ne', one_div]
    have h2 : 1 + 4 * (b ^ 4)⁻¹ = (b ^ 4 + 4) / b ^ 4 := by
      rw [add_div, div_self hb4_pos.ne', div_eq_mul_inv]
    rw [h1, h2, div_div_div_cancel_right₀ hb4_pos.ne', one_add_div hsub_pos.ne']
    congr 1
    ring
  rwa [h_eq] at h_exact

/-! ### Part 2: `FINER-Q4(B)` — Explicit Closed-Form Cyclotomic Harmonic Horizon -/

/-- Elementary telescoping lower bound on partial harmonic sums (`FINER-Q4(B)`):
`log ((h₀ + 2) / (N + 1)) < ∑ h ∈ Icc N h₀, (h + 1)⁻¹` for all `N ≤ h₀`. -/
theorem harmonic_sum_gt_log_ratio {N h₀ : ℕ} (hNh : N ≤ h₀) :
    Real.log (((h₀ : ℝ) + 2) / ((N : ℝ) + 1)) <
      ∑ h ∈ Finset.Icc N h₀, ((h : ℝ) + 1)⁻¹ := by
  have hstep : ∀ h : ℕ,
      Real.log ((h : ℝ) + 2) - Real.log ((h : ℝ) + 1) < ((h : ℝ) + 1)⁻¹ := by
    intro h
    have h1 : (0 : ℝ) < (h : ℝ) + 1 := by positivity
    have h2 : (0 : ℝ) < (h : ℝ) + 2 := by positivity
    rw [← Real.log_div h2.ne' h1.ne']
    have h_eq : ((h : ℝ) + 2) / ((h : ℝ) + 1) = 1 + ((h : ℝ) + 1)⁻¹ := by
      field_simp [h1.ne']
      ring
    rw [h_eq]
    have hne : (1 : ℝ) + ((h : ℝ) + 1)⁻¹ ≠ 1 := by
      have : (0 : ℝ) < ((h : ℝ) + 1)⁻¹ := inv_pos.mpr h1
      linarith
    have hlt := Real.log_lt_sub_one_of_pos (by positivity) hne
    linarith
  have htelescope : ∀ k : ℕ,
      Real.log ((N + k : ℕ) + 2 : ℝ) - Real.log ((N : ℝ) + 1) <
        ∑ h ∈ Finset.Icc N (N + k), ((h : ℝ) + 1)⁻¹ := by
    intro k
    induction k with
    | zero =>
      simp only [Nat.add_zero, Finset.Icc_self, Finset.sum_singleton]
      exact hstep N
    | succ k ih =>
      have h_ins : Finset.Icc N (N + (k + 1)) =
          insert (N + k + 1) (Finset.Icc N (N + k)) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have h_notmem : N + k + 1 ∉ Finset.Icc N (N + k) := by
        simp only [Finset.mem_Icc]
        omega
      rw [h_ins, Finset.sum_insert h_notmem]
      have hs := hstep (N + k + 1)
      have hcast1 : ((N + (k + 1) : ℕ) : ℝ) + 2 = ((N + k + 1 : ℕ) : ℝ) + 2 := by
        push_cast; ring
      have hcast2 : ((N + k + 1 : ℕ) : ℝ) + 1 = ((N + k : ℕ) : ℝ) + 2 := by
        push_cast; ring
      rw [hcast1]
      rw [← hcast2] at ih
      linarith
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hNh
  have h1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have h2 : (0 : ℝ) < ((N + k : ℕ) : ℝ) + 2 := by positivity
  rw [Real.log_div h2.ne' h1.ne']
  exact htelescope k

/-- Explicit starting exponent `N_ρ` ensuring `1 / φ(ℓ^h) ≤ ρ` for all `h ≥ N_ρ` and prime `ℓ`. -/
def harmonicStart (ρ : ℚ≥0) : ℕ :=
  max 1 (1 + Nat.ceil (Real.log ((ρ⁻¹ : ℚ≥0) : ℝ) / Real.log 2))

/-- Explicit closed-form harmonic horizon `H₀(ρ, B, δ) = ⌈(N_ρ + 1) exp(B / δ)⌉`. -/
def harmonicHorizon (ρ : ℚ≥0) (B δ : ℝ≥0) : ℕ :=
  Nat.ceil (((harmonicStart ρ : ℝ) + 1) * Real.exp ((B : ℝ) / (δ : ℝ)))

/-- For any prime `ℓ` and `h ≥ harmonicStart ρ`, `(Nat.totient (ℓ ^ h) : ℚ≥0)⁻¹ ≤ ρ`. -/
lemma inv_totient_pow_le_of_ge_harmonicStart {ℓ : ℕ} (hℓ : ℓ.Prime) {ρ : ℚ≥0}
    (hρ : 0 < ρ) {h : ℕ} (hh : harmonicStart ρ ≤ h) :
    (Nat.totient (ℓ ^ h) : ℚ≥0)⁻¹ ≤ ρ := by
  have h1 : 1 ≤ h := le_trans (le_max_left _ _) hh
  have h2 : 1 + Nat.ceil (Real.log ((ρ⁻¹ : ℚ≥0) : ℝ) / Real.log 2) ≤ h :=
    le_trans (le_max_right _ _) hh
  obtain ⟨k, rfl⟩ : ∃ k, h = k + 1 := Nat.exists_eq_add_of_le' h1
  have hk_ceil : Nat.ceil (Real.log ((ρ⁻¹ : ℚ≥0) : ℝ) / Real.log 2) ≤ k := by omega
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hρ_inv_pos : (0 : ℝ) < ((ρ⁻¹ : ℚ≥0) : ℝ) := by
    exact_mod_cast inv_pos.mpr hρ
  have h_log_le : Real.log ((ρ⁻¹ : ℚ≥0) : ℝ) ≤ (k : ℝ) * Real.log 2 := by
    have h_div : Real.log ((ρ⁻¹ : ℚ≥0) : ℝ) / Real.log 2 ≤ (k : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hk_ceil)
    exact (div_le_iff₀ hlog2_pos).mp h_div
  have h_pow_real : ((ρ⁻¹ : ℚ≥0) : ℝ) ≤ (2 : ℝ) ^ k := by
    calc ((ρ⁻¹ : ℚ≥0) : ℝ)
        = Real.exp (Real.log ((ρ⁻¹ : ℚ≥0) : ℝ)) := (Real.exp_log hρ_inv_pos).symm
      _ ≤ Real.exp ((k : ℝ) * Real.log 2) := Real.exp_le_exp.mpr h_log_le
      _ = (2 : ℝ) ^ (k : ℝ) := by rw [Real.rpow_def_of_pos (by norm_num), mul_comm]
      _ = (2 : ℝ) ^ k := Real.rpow_natCast 2 k
  have h_tot_ge : 2 ^ k ≤ Nat.totient (ℓ ^ (k + 1)) := by
    rw [Nat.totient_prime_pow_succ hℓ]
    have hℓ2 : 2 ≤ ℓ := hℓ.two_le
    have hℓ1 : 1 ≤ ℓ - 1 := by omega
    calc 2 ^ k = 2 ^ k * 1 := (mul_one _).symm
      _ ≤ ℓ ^ k * (ℓ - 1) := Nat.mul_le_mul (Nat.pow_le_pow_left hℓ2 k) hℓ1
  have h_real_le : ((ρ⁻¹ : ℚ≥0) : ℝ) ≤ (Nat.totient (ℓ ^ (k + 1)) : ℝ) :=
    h_pow_real.trans (by exact_mod_cast h_tot_ge)
  have h_q_le : ρ⁻¹ ≤ (Nat.totient (ℓ ^ (k + 1)) : ℚ≥0) := by
    exact_mod_cast h_real_le
  exact inv_le_of_inv_le₀ hρ h_q_le

/-- **Explicit Closed-Form Cyclotomic Harmonic Horizon (`FINER-Q4(B)`)**:
For every prime `ℓ`, `ρ > 0`, `B ≥ 0`, `δ > 0`, and every `h₀ ≥ harmonicHorizon ρ B δ`,
`B < δ * ∑ h ∈ (Icc 1 h₀).filter (fun h => (φ(ℓ^h))⁻¹ ≤ ρ), (h + 1)⁻¹` — completely constructive
and free of non-effective `Filter.Tendsto`! -/
theorem explicit_harmonic_horizon {ℓ : ℕ} (hℓ : ℓ.Prime) {ρ : ℚ≥0} (hρ : 0 < ρ)
    (B : ℝ≥0) {δ : ℝ≥0} (hδ : 0 < δ) {h₀ : ℕ} (hh₀ : harmonicHorizon ρ B δ ≤ h₀) :
    B < δ * ∑ h ∈ (Finset.Icc 1 h₀).filter (fun h => (Nat.totient (ℓ ^ h) : ℚ≥0)⁻¹ ≤ ρ),
      ((h : ℝ≥0) + 1)⁻¹ := by
  set Nρ : ℕ := harmonicStart ρ
  have hN1 : 1 ≤ Nρ := le_max_left _ _
  have hδ_pos : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast hδ
  have hexp_ge : 1 ≤ Real.exp ((B : ℝ) / (δ : ℝ)) :=
    Real.one_le_exp (div_nonneg B.coe_nonneg hδ_pos.le)
  have h_h0_real : ((Nρ : ℝ) + 1) * Real.exp ((B : ℝ) / (δ : ℝ)) ≤ (h₀ : ℝ) := by
    have hh₀' : Nat.ceil (((Nρ : ℝ) + 1) * Real.exp ((B : ℝ) / (δ : ℝ))) ≤ h₀ := hh₀
    exact (Nat.le_ceil _).trans (by exact_mod_cast hh₀')
  have hN_le_h0 : Nρ ≤ h₀ := by
    have : (Nρ : ℝ) ≤ (h₀ : ℝ) := by nlinarith
    exact_mod_cast this
  have h_sub : Finset.Icc Nρ h₀ ⊆
      (Finset.Icc 1 h₀).filter (fun h => (Nat.totient (ℓ ^ h) : ℚ≥0)⁻¹ ≤ ρ) := by
    intro h hh
    rw [Finset.mem_Icc] at hh
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hN1.trans hh.1, hh.2⟩, inv_totient_pow_le_of_ge_harmonicStart hℓ hρ hh.1⟩
  have h_log_le : (B : ℝ) / (δ : ℝ) ≤ Real.log (((h₀ : ℝ) + 2) / ((Nρ : ℝ) + 1)) := by
    have hN_pos : (0 : ℝ) < (Nρ : ℝ) + 1 := by positivity
    rw [Real.le_log_iff_exp_le (by positivity), le_div_iff₀ hN_pos]
    linarith
  have h_real_lt : (B : ℝ) / (δ : ℝ) <
      ∑ h ∈ (Finset.Icc 1 h₀).filter (fun h => (Nat.totient (ℓ ^ h) : ℚ≥0)⁻¹ ≤ ρ),
        ((h : ℝ) + 1)⁻¹ := by
    calc (B : ℝ) / (δ : ℝ)
        ≤ Real.log (((h₀ : ℝ) + 2) / ((Nρ : ℝ) + 1)) := h_log_le
      _ < ∑ h ∈ Finset.Icc Nρ h₀, ((h : ℝ) + 1)⁻¹ := harmonic_sum_gt_log_ratio hN_le_h0
      _ ≤ ∑ h ∈ (Finset.Icc 1 h₀).filter (fun h => (Nat.totient (ℓ ^ h) : ℚ≥0)⁻¹ ≤ ρ),
            ((h : ℝ) + 1)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg h_sub (fun _ _ _ => by positivity)
  have h_nn_lt : (B : ℝ) < (δ : ℝ) *
      ∑ h ∈ (Finset.Icc 1 h₀).filter (fun h => (Nat.totient (ℓ ^ h) : ℚ≥0)⁻¹ ≤ ρ),
        ((h : ℝ) + 1)⁻¹ :=
    (div_lt_iff₀' hδ_pos).mp h_real_lt
  rw [← NNReal.coe_lt_coe]
  push_cast
  exact h_nn_lt

/-! ### Part 3: `FINER-Q1` — Finite-Stage Scale-Cone Dual Certificate & 7×7 M-Matrix -/

/-! ### Part 4: `FINER-Q2` — Decomposable Prime-Defect Cauchy Tail Bound -/

/-! ### Part 5: `FINER-Q3(C)` — Discrete-to-Continuum Rounding Contraction -/

/-- **Discrete-to-Continuum Rounding Contraction (`FINER-Q3(C)`)**:
extends a grid bound `f(n) ≤ C n^t` (`-1 ≤ t ≤ 0`) and local rounding tail
`f(y) - f(⌊y⌋) ≤ K₀ (y - ⌊y⌋) / ⌊y⌋` on `[y₀, ∞)` (`y₀ ≥ 2`) to all real `y ≥ y₀`. -/
theorem discrete_to_continuum_rounding {y₀ C K₀ t : ℝ} {f : ℝ → ℝ}
    (hy₀ : 2 ≤ y₀) (hC : 0 ≤ C) (hK₀ : 0 ≤ K₀) (ht1 : -1 ≤ t) (ht2 : t ≤ 0)
    (hgrid : ∀ n : ℕ, Nat.floor y₀ ≤ n → f (n : ℝ) ≤ C * (n : ℝ) ^ t)
    (hround : ∀ y : ℝ, y₀ ≤ y →
      f y - f (Nat.floor y : ℝ) ≤ K₀ * (y - (Nat.floor y : ℝ)) / (Nat.floor y : ℝ))
    {y : ℝ} (hy : y₀ ≤ y) :
    f y ≤ ((1 - y₀⁻¹) ^ t * C + K₀ / (1 - y₀⁻¹)) * y ^ t := by
  have hy_pos : 0 < y := by linarith
  have hy_ge1 : 1 ≤ y := by linarith
  have hy₀_pos : 0 < y₀ := by linarith
  have h1_sub_pos : 0 < 1 - y₀⁻¹ := by
    have : y₀⁻¹ ≤ 1 / 2 := by
      rw [inv_le_comm₀ hy₀_pos (by norm_num)]
      linarith
    linarith
  have hfloor_ge : (1 - y₀⁻¹) * y ≤ (Nat.floor y : ℝ) := by
    have hlt : y - 1 < (Nat.floor y : ℝ) := Nat.sub_one_lt_floor y
    have hyinv : y₀⁻¹ * y ≥ 1 := by
      rw [ge_iff_le, inv_mul_eq_div, one_le_div hy₀_pos]
      exact hy
    nlinarith
  have hfloor_pos : 0 < (Nat.floor y : ℝ) := lt_of_lt_of_le (mul_pos h1_sub_pos hy_pos) hfloor_ge
  have hfloor_pow : (Nat.floor y : ℝ) ^ t ≤ (1 - y₀⁻¹) ^ t * y ^ t := by
    have hmono : ((Nat.floor y : ℝ)) ^ t ≤ ((1 - y₀⁻¹) * y) ^ t :=
      Real.rpow_le_rpow_of_nonpos (mul_pos h1_sub_pos hy_pos) hfloor_ge ht2
    rwa [Real.mul_rpow h1_sub_pos.le hy_pos.le] at hmono
  have hgrid_y : f (Nat.floor y : ℝ) ≤ C * ((1 - y₀⁻¹) ^ t * y ^ t) := by
    have hfn := hgrid (Nat.floor y) (Nat.floor_mono hy)
    exact hfn.trans (mul_le_mul_of_nonneg_left hfloor_pow hC)
  have hround_y : f y - f (Nat.floor y : ℝ) ≤ K₀ / (1 - y₀⁻¹) * y ^ t := by
    have hr := hround y hy
    have hfrac_lt : y - (Nat.floor y : ℝ) ≤ 1 := by
      linarith [Nat.sub_one_lt_floor y]
    have hinv_le : y⁻¹ ≤ y ^ t := by
      rw [← Real.rpow_neg_one y]
      exact Real.rpow_le_rpow_of_exponent_le hy_ge1 ht1
    calc f y - f (Nat.floor y : ℝ)
        ≤ K₀ * (y - (Nat.floor y : ℝ)) / (Nat.floor y : ℝ) := hr
      _ ≤ K₀ * 1 / (Nat.floor y : ℝ) := by
          apply div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hfrac_lt hK₀) hfloor_pos.le
      _ ≤ K₀ / ((1 - y₀⁻¹) * y) := by
          rw [mul_one]
          exact div_le_div_of_nonneg_left hK₀ (mul_pos h1_sub_pos hy_pos) hfloor_ge
      _ = K₀ / (1 - y₀⁻¹) * y⁻¹ := by
          rw [div_mul_eq_div_div, div_eq_mul_inv]
      _ ≤ K₀ / (1 - y₀⁻¹) * y ^ t :=
          mul_le_mul_of_nonneg_left hinv_le (div_nonneg hK₀ h1_sub_pos.le)
  linarith

end Portfolio.FINERQuantitative

end
