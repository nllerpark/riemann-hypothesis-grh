/-
Modified from the readable-edition source.
Upstream proof: Levent Alpöge. Readable edition: Copyright 2026 Anthropic, PBC.
Modifications and original contributions: Copyright (c) 2026 Park Junhu.
SPDX-License-Identifier: Apache-2.0
Source details and retained third-party credits: FILE_PROVENANCE_MANIFEST.tsv and ATTRIBUTION.md.
-/
import Lib.Adelic.Unitary.Defs
import Lib.General.Analysis.FiniteFourier
import Lib.General.LinearAlgebra.IntegralLattices
import Portfolio.GroupSparsityAndPositivity

/-!
# Functions of positive type and singular minors

A function `Θ` on a finite group `G` is of positive type if `Θ (a⁻¹ * b) = ⟪u a, u b⟫` for some
vectors `u a` of a complex inner product space.

Notions from other files:

* `New.invTransposeGL` is the automorphism `g ↦ (gᵀ)⁻¹` of `GL n R`.

## Main definitions and results

* `New.card_mul_sum_det_eq_zero_le`: let `k` be a field with `q` elements, `π` a representation by
  `n × n` matrices over `k`, `A₀` and `A₁` two `n × m` matrices and `Θ ≥ 0` of positive type.
  Suppose that, for `v ≠ 0`, the stabilisers of `A₀ v` under `π` and of `A₁ v` under the
  contragredient of `π` have `Θ`-mass at most `Y ≥ 0`. Then the set where `det (A₁ᵀ π(s) A₀)`
  vanishes has mass at most `(2 Θ(G) + q ^ (|m| + |n| / 2) Y) / q`. The proof counts the kernel with
  an additive character and uses Cauchy–Schwarz.

## Relation to the literature

See `New.Spanning.Unfolding.Moments` for related work.
-/

open scoped BigOperators
open InnerProductSpace Finset EuclideanSpace Complex Matrix WithLp Fintype AddChar

namespace New

variable {G H k n m : Type*} [Group G] [Fintype G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [Field k] [Fintype n] [DecidableEq n] [Fintype m] {u : G → H}

/-- Orthogonality of characters as a mean: for a primitive additive character `ψ` of a finite field,
the mean of `ψ (z ⬝ᵥ x)` over `x` is `1` if `z = 0` and `0` otherwise. -/
lemma expect_addChar_dotProduct [DecidableEq m] [Fintype k] [DecidableEq k] {ψ : AddChar k ℂ}
    (hψ : ψ.IsPrimitive) (z : m → k) :
    𝔼 x : m → k, ψ (z ⬝ᵥ x) = if z = 0 then 1 else 0 := by
  simp [Fintype.expect_eq_sum_div_card, sum_addChar_dotProduct hψ, ite_div]

/-! `inner_sum_sum_eq_card_mul`, `norm_sq_sum_tmul_eq_card_mul_sum`,
`orthonormal_addChar_div_sqrt`, `inner_addChar_invTranspose_smul_single`, and the upstream
tensor-product proof of `re_sum_addChar_dotProduct_mul_le` physically deleted and superseded by
`Portfolio.GroupSparsityAndPositivity.norm_sum_addChar_orbit_le` (`SPADES-Fourier`). -/

/-- Replaced (`SPADES-Fourier`): delegates directly to the orbit-sharpened complex norm bound
`Portfolio.GroupSparsityAndPositivity.norm_sum_addChar_orbit_le`. -/
lemma re_sum_addChar_dotProduct_mul_le [Fintype k] [DecidableEq k] {ψ : AddChar k ℂ}
    (hψ : ψ.IsPrimitive) (π : G →* GL n k) {Θ : G → ℝ}
    (hu : ∀ a b : G, ⟪u a, u b⟫_ℂ = Θ (a⁻¹ * b)) {x z : n → k} {Y : ℝ}
    (hx : ∑ s : G with x = invTransposeGL (π s) • x, Θ s ≤ Y)
    (hz : ∑ s : G with z = π s • z, Θ s ≤ Y) :
    (∑ s : G, ψ (x ⬝ᵥ (π s • z)) * Θ s).re ≤
      √((Fintype.card k : ℝ) ^ Fintype.card n) * Y := by
  have h_orb := Portfolio.GroupSparsityAndPositivity.norm_sum_addChar_orbit_le hψ π hu x z
  have h_re_le : (∑ s : G, ψ (x ⬝ᵥ (π s • z)) * (Θ s : ℂ)).re ≤
      ‖∑ s : G, ψ (x ⬝ᵥ ((π s).val *ᵥ z)) * (Θ s : ℂ)‖ := by
    simpa [Units.smul_def] using Complex.re_le_norm (∑ s : G, ψ (x ⬝ᵥ (π s • z)) * (Θ s : ℂ))
  set π' : G →* GL n k := Portfolio.GroupSparsityAndPositivity.invTransposeAut.comp π
  have hY'_eq : ∑ s : G with (π' s).val *ᵥ x = x, Θ s =
      ∑ s : G with x = invTransposeGL (π s) • x, Θ s := by
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext s
    simp [Finset.mem_filter, π', Portfolio.GroupSparsityAndPositivity.invTransposeAut,
      invTransposeGL, transposeGL, Units.smul_def, eq_comm]
  have hY_eq : ∑ s : G with (π s).val *ᵥ z = z, Θ s =
      ∑ s : G with z = π s • z, Θ s := by
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext s
    simp [Finset.mem_filter, Units.smul_def, eq_comm]
  -- Nonnegativity of stabilizer Θ-masses (since `Θ` is positive-type)
  have h_stab_nonneg (ρ : G →* GL n k) (w : n → k) :
      0 ≤ ∑ s : G with (ρ s).val *ᵥ w = w, Θ s := by
    let S : Finset G := Finset.univ.filter fun s ↦ (ρ s).val *ᵥ w = w
    have h1S : (1 : G) ∈ S := by simp [S]
    have hS_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨1, h1S⟩)
    have h_norm : (0 : ℝ) ≤ ‖∑ a ∈ S, u a‖ ^ 2 := sq_nonneg _
    have h_eq : ‖∑ a ∈ S, u a‖ ^ 2 = (S.card : ℝ) * ∑ s ∈ S, Θ s := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ), sum_inner]
      simp only [RCLike.re_to_complex, inner_sum, hu, re_sum, ofReal_re]
      have h_row : ∀ a ∈ S, ∑ b ∈ S, Θ (a⁻¹ * b) = ∑ s ∈ S, Θ s := by
        intro a ha
        have ha' : (ρ a).val *ᵥ w = w := (Finset.mem_filter.mp ha).2
        refine Finset.sum_bij (fun b _ ↦ a⁻¹ * b) ?_ ?_ ?_ (fun _ _ ↦ rfl)
        · intro b hb
          have hb' : (ρ b).val *ᵥ w = w := (Finset.mem_filter.mp hb).2
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          rw [map_mul, map_inv, Units.val_mul, ← mulVec_mulVec, hb']
          have := congrArg ((ρ a)⁻¹.val *ᵥ ·) ha'
          simpa [mulVec_mulVec] using this.symm
        · intro b₁ _ b₂ _ h; exact mul_left_cancel h
        · intro s hs
          have hs' : (ρ s).val *ᵥ w = w := (Finset.mem_filter.mp hs).2
          refine ⟨a * s, ?_, inv_mul_cancel_left a s⟩
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ _, by rw [map_mul, Units.val_mul, ← mulVec_mulVec, hs', ha']⟩
      calc ∑ a ∈ S, ∑ b ∈ S, Θ (a⁻¹ * b)
          = ∑ _a ∈ S, ∑ s ∈ S, Θ s := Finset.sum_congr rfl h_row
        _ = (S.card : ℝ) * ∑ s ∈ S, Θ s := by simp [Finset.sum_const, nsmul_eq_mul]
    rw [h_eq] at h_norm
    exact nonneg_of_mul_nonneg_right h_norm hS_pos
  have hY'0 : 0 ≤ ∑ s : G with (π' s).val *ᵥ x = x, Θ s := h_stab_nonneg π' x
  have hY0 : 0 ≤ ∑ s : G with (π s).val *ᵥ z = z, Θ s := h_stab_nonneg π z
  have hY'_le : ∑ s : G with (π' s).val *ᵥ x = x, Θ s ≤ Y := hY'_eq.trans_le hx
  have hY_le : ∑ s : G with (π s).val *ᵥ z = z, Θ s ≤ Y := hY_eq.trans_le hz
  have hY_nonneg : 0 ≤ Y := hY0.trans hY_le
  have h_sqrt_le : √((∑ s : G with (π' s).val *ᵥ x = x, Θ s) *
      (∑ s : G with (π s).val *ᵥ z = z, Θ s)) ≤ Y := by
    calc √((∑ s : G with (π' s).val *ᵥ x = x, Θ s) *
            (∑ s : G with (π s).val *ᵥ z = z, Θ s))
        ≤ √(Y * Y) := Real.sqrt_le_sqrt (mul_le_mul hY'_le hY_le hY0 hY_nonneg)
      _ = Y := Real.sqrt_mul_self hY_nonneg
  exact h_re_le.trans
    ((h_orb.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.sqrt_nonneg _))).trans
      (mul_le_mul_of_nonneg_left h_sqrt_le (Real.sqrt_nonneg _)))

/-- The left kernel of a singular matrix over a field with `q` elements has at least `q`
elements. -/
lemma card_le_card_filter_vecMul_eq_zero [DecidableEq m] [Fintype k] [DecidableEq k]
    {Z : Matrix m m k} (hZ : Z.det = 0) : Fintype.card k ≤ #{y : m → k | y ᵥ* Z = 0} := by
  -- The kernel holds the `q` multiples of some `y ≠ 0`.
  obtain ⟨y, hy, hyZ⟩ : ∃ y : m → k, y ≠ 0 ∧ y ᵥ* Z = 0 := exists_vecMul_eq_zero_iff.2 hZ
  exact card_le_card_of_injOn (fun t : k ↦ t • y) (by simp [smul_vecMul, hyZ])
    (smul_left_injective k hy).injOn

/-- Let `π` be a representation of a finite group `G` by `n × n` matrices over a field with `q`
elements, and let `π' s` be the inverse transpose of `π s`. Let `A₀` and `A₁` be two `n × m`
matrices, and let `Θ ≥ 0` be of positive type: `Θ (a⁻¹ * b) = ⟪u a, u b⟫`. Suppose that, for every
`v ≠ 0`, each of two sums of `Θ` is at most `Y ≥ 0`: the sum over the `s` with `π s` fixing `A₀ v`,
and the sum over the `s` with `π' s` fixing `A₁ v`. Then `q · Θ {s | det (A₁ᵀ π(s) A₀) = 0} ≤ 2
Θ(G) + q ^ (|m| + |n| / 2) Y`. -/
lemma card_mul_sum_det_eq_zero_le [DecidableEq m] [Fintype k] [DecidableEq k] (π : G →* GL n k)
    (A₀ A₁ : Matrix n m k) {Θ : G → ℝ} (hΘ : ∀ s : G, 0 ≤ Θ s)
    (hu : ∀ a b : G, ⟪u a, u b⟫_ℂ = Θ (a⁻¹ * b)) (Y : ℝ) (hY : 0 ≤ Y)
    (h_fix₀ : ∀ v : m → k, v ≠ 0 → ∑ s : G with A₀ *ᵥ v = π s • A₀ *ᵥ v, Θ s ≤ Y)
    (h_fix₁ : ∀ v : m → k, v ≠ 0 →
      ∑ s : G with A₁ *ᵥ v = invTransposeGL (π s) • A₁ *ᵥ v, Θ s ≤ Y) :
    Fintype.card k * ∑ s : G with (A₁ᵀ * (π s).val * A₀).det = 0, Θ s ≤
      2 * ∑ s : G, Θ s +
        Fintype.card k ^ Fintype.card m * √(Fintype.card k ^ Fintype.card n) * Y := by
  -- With `ψ` a primitive additive character, `∑ y, 𝔼 v, ψ (yᵀ Z v)` counts the left kernel of
  -- `Z = A₁ᵀ π(s) A₀`, which has at least `q` elements if `det Z = 0`. Sum against `Θ` over `s`
  -- first: the terms with `y = 0` or `v = 0` give `Θ(G)`, the others are at most `q^(|n|/2) Y`.
  obtain ⟨ψ, hψ⟩ : ∃ ψ : AddChar k ℂ, ψ.IsPrimitive :=
    ⟨_, FiniteField.primitiveChar_to_Complex_isPrimitive k⟩
  set r : ℝ := √((card k : ℝ) ^ card n)
  let Z (s : G) : Matrix m m k := A₁ᵀ * (π s).val * A₀
  let W (y v : m → k) (s : G) : ℂ := ψ (y ᵥ* Z s ⬝ᵥ v) * Θ s
  -- For `y, v ≠ 0` the sum of `W y v` is bounded by means of the two stabilisers.
  have off_axes (y v : m → k) (hy : y ≠ 0) (hv : v ≠ 0) : (∑ s, W y v s).re ≤ r * Y := by
    have h_dot (s : G) : y ᵥ* Z s ⬝ᵥ v = (A₁ *ᵥ y) ⬝ᵥ (π s • A₀ *ᵥ v) := by
      simp [Z, Units.smul_def, dotProduct_mulVec, ← vecMul_vecMul, vecMul_transpose]
    simp only [W, h_dot]
    exact re_sum_addChar_dotProduct_mul_le hψ π hu (h_fix₁ y hy) (h_fix₀ v hv)
  -- On the axes `y = 0` and `v = 0` the character is `1`, so the sum is `Θ(G)`.
  have on_axes (y v : m → k) (h : y = 0 ∨ v = 0) : (∑ s, W y v s).re = ∑ s, Θ s := by
    rcases h with rfl | rfl <;> simp [W]
  have h_rY : 0 ≤ r * Y := by positivity
  have h_total : 0 ≤ ∑ s, Θ s := sum_nonneg fun s _ ↦ hΘ s
  have term_le (y v : m → k) : (∑ s, W y v s).re ≤
      (if y = 0 then ∑ s, Θ s else 0) + (if v = 0 then ∑ s, Θ s else 0) + r * Y := by
    split_ifs with hy hv hv
    · linarith [on_axes y v (.inl hy)]
    · linarith [on_axes y v (.inl hy)]
    · linarith [on_axes y v (.inr hv)]
    · linarith [off_axes y v hy hv]
  -- By orthogonality of characters, the mean over `v` is the mass of the `s` with `y` in the left
  -- kernel of `Z s`.
  have mean_eq (y : m → k) : 𝔼 v : m → k, (∑ s, W y v s).re = ∑ s with y ᵥ* Z s = 0, Θ s := by
    rw [← re_expect, expect_sum_comm]
    simp [W, ← expect_mul, expect_addChar_dotProduct hψ, sum_filter, apply_ite Complex.re]
  calc card k * ∑ s with (Z s).det = 0, Θ s
      ≤ ∑ s, #{y | y ᵥ* Z s = 0} * Θ s := by
        rw [mul_sum, sum_filter]
        gcongr with s
        split_ifs with hs
        · exact mul_le_mul_of_nonneg_right (mod_cast card_le_card_filter_vecMul_eq_zero hs) (hΘ s)
        · exact mul_nonneg (Nat.cast_nonneg _) (hΘ s)
    _ = ∑ y : m → k, ∑ s with y ᵥ* Z s = 0, Θ s := by
      simp only [sum_filter, natCast_card_filter, sum_mul, boole_mul]
      exact sum_comm
    _ = ∑ y : m → k, 𝔼 v : m → k, (∑ s, W y v s).re := by simp only [mean_eq]
    _ ≤ ∑ y : m → k, 𝔼 v : m → k,
        ((if y = 0 then ∑ s, Θ s else 0) + (if v = 0 then ∑ s, Θ s else 0) + r * Y) :=
      sum_le_sum fun y _ ↦ expect_le_expect fun v _ ↦ term_le y v
    _ = 2 * ∑ s, Θ s + card k ^ card m * r * Y := by
      -- Each axis gives `Θ(G)`: one `y` in the sum, and `q ^ |m|` times a mean `Θ(G) / q ^ |m|`.
      simp [expect_add_distrib, NNRat.smul_def, field, two_mul, sum_add_distrib]

end New
