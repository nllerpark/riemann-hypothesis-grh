/-
Adapted material and project-specific additions.
Upstream proof: Levent Alpöge. Readable edition: Copyright 2026 Anthropic, PBC.
Modifications and original contributions: Copyright (c) 2026 Park Junhu.
SPDX-License-Identifier: Apache-2.0
Source details and retained third-party credits: FILE_PROVENANCE_MANIFEST.tsv and ATTRIBUTION.md.
-/
import New.Spanning.SecondMoment.PositiveType

/-! Averaged determinant incidence from SPADES's orbit-sensitive positive-type bound.
The kernel-counting reduction follows PositiveType; the two stabilizer costs
are kept separate before integrating over the two normal vectors. -/
noncomputable section
namespace New
open InnerProductSpace Finset EuclideanSpace Complex Matrix WithLp Fintype AddChar
open scoped BigOperators
variable {G H k n m : Type*} [Group G] [Fintype G] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [Field k] [Fintype n] [DecidableEq n] [Fintype m] {u : G → H}

/-- An individual Fourier coefficient is controlled by the arithmetic mean of
the two actual stabilizer masses. -/
private lemma re_sum_addChar_mean_fix_le [Fintype k] [DecidableEq k] {ψ : AddChar k ℂ}
    (hψ : ψ.IsPrimitive) (π : G →* GL n k) {Θ : G → ℝ} (hΘ : ∀ s, 0 ≤ Θ s)
    (hu : ∀ a b : G, ⟪u a, u b⟫_ℂ = Θ (a⁻¹ * b)) {x z : n → k} {X Z : ℝ}
    (hx : ∑ s : G with x = invTransposeGL (π s) • x, Θ s ≤ X)
    (hz : ∑ s : G with z = π s • z, Θ s ≤ Z) :
    (∑ s : G, ψ (x ⬝ᵥ (π s • z)) * Θ s).re ≤
      √((Fintype.card k : ℝ) ^ Fintype.card n) * ((X+Z)/2) := by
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

  let a := ∑ s : G with (π' s).val *ᵥ x = x, Θ s
  let b := ∑ s : G with (π s).val *ᵥ z = z, Θ s
  have ha : 0 ≤ a := sum_nonneg fun s _ ↦ hΘ s
  have hb : 0 ≤ b := sum_nonneg fun s _ ↦ hΘ s
  have hX : a ≤ X := hY'_eq.trans_le hx
  have hZ : b ≤ Z := hY_eq.trans_le hz
  have hmean : Real.sqrt (a*b) ≤ (X+Z)/2 := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · linarith
    · have hmul := mul_le_mul hX hZ hb (ha.trans hX)
      nlinarith [sq_nonneg (X-Z)]
  exact h_re_le.trans
    ((h_orb.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.sqrt_nonneg _))).trans
      (mul_le_mul_of_nonneg_left hmean (Real.sqrt_nonneg _)))

/-- Only the two mean masses have to be paid. The value at the zero vector can
be assigned zero; no stabilizer condition is imposed there. -/
theorem card_mul_sum_det_eq_zero_le_averaged [DecidableEq m] [Fintype k] [DecidableEq k]
    (π : G →* GL n k) (A₀ A₁ : Matrix n m k) {Θ : G → ℝ} (hΘ : ∀ s, 0 ≤ Θ s)
    (hu : ∀ a b : G, ⟪u a, u b⟫_ℂ = Θ (a⁻¹ * b))
    (D₀ D₁ : (m → k) → ℝ) (h₀ : ∀ v, 0 ≤ D₀ v) (h₁ : ∀ y, 0 ≤ D₁ y)
    (h_fix₀ : ∀ v : m → k, v ≠ 0 → ∑ s : G with A₀ *ᵥ v = π s • A₀ *ᵥ v, Θ s ≤ D₀ v)
    (h_fix₁ : ∀ y : m → k, y ≠ 0 →
      ∑ s : G with A₁ *ᵥ y = invTransposeGL (π s) • A₁ *ᵥ y, Θ s ≤ D₁ y)
    {Y : ℝ} (havg : (𝔼 v, D₀ v) + (𝔼 y, D₁ y) ≤ 2*Y) :
    Fintype.card k * ∑ s : G with (A₁ᵀ * (π s).val * A₀).det = 0, Θ s ≤
      2 * ∑ s : G, Θ s + Fintype.card k ^ Fintype.card m * √(Fintype.card k ^ Fintype.card n) * Y := by
  obtain ⟨ψ, hψ⟩ : ∃ ψ : AddChar k ℂ, ψ.IsPrimitive :=
    ⟨_, FiniteField.primitiveChar_to_Complex_isPrimitive k⟩
  set r : ℝ := √((card k : ℝ) ^ card n)
  let Z (s : G) : Matrix m m k := A₁ᵀ * (π s).val * A₀
  let W (y v : m → k) (s : G) : ℂ := ψ (y ᵥ* Z s ⬝ᵥ v) * Θ s
  -- For `y, v ≠ 0` the sum of `W y v` is bounded by means of the two stabilisers.
  have off_axes (y v : m → k) (hy : y ≠ 0) (hv : v ≠ 0) : (∑ s, W y v s).re ≤ r * ((D₁ y+D₀ v)/2) := by
    have h_dot (s : G) : y ᵥ* Z s ⬝ᵥ v = (A₁ *ᵥ y) ⬝ᵥ (π s • A₀ *ᵥ v) := by
      simp [Z, Units.smul_def, dotProduct_mulVec, ← vecMul_vecMul, vecMul_transpose]
    simp only [W, h_dot]
    exact re_sum_addChar_mean_fix_le hψ π hΘ hu (h_fix₁ y hy) (h_fix₀ v hv)
  -- On the axes `y = 0` and `v = 0` the character is `1`, so the sum is `Θ(G)`.
  have on_axes (y v : m → k) (h : y = 0 ∨ v = 0) : (∑ s, W y v s).re = ∑ s, Θ s := by
    rcases h with rfl | rfl <;> simp [W]
  have h_rY (y v) : 0 ≤ r * ((D₁ y+D₀ v)/2) := by positivity [h₀ v, h₁ y]
  have h_total : 0 ≤ ∑ s, Θ s := sum_nonneg fun s _ ↦ hΘ s
  have term_le (y v : m → k) : (∑ s, W y v s).re ≤
      (if y = 0 then ∑ s, Θ s else 0) + (if v = 0 then ∑ s, Θ s else 0) + r * ((D₁ y+D₀ v)/2) := by
    split_ifs with hy hv hv
    · linarith [h_rY y v, on_axes y v (.inl hy)]
    · linarith [h_rY y v, on_axes y v (.inl hy)]
    · linarith [h_rY y v, on_axes y v (.inr hv)]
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
        ((if y = 0 then ∑ s, Θ s else 0) + (if v = 0 then ∑ s, Θ s else 0) + r * ((D₁ y+D₀ v)/2)) :=
      sum_le_sum fun y _ ↦ expect_le_expect fun v _ ↦ term_le y v

    _ = 2 * ∑ s : G, Θ s + (card k ^ card m : ℝ)* r * (((𝔼 v,D₀ v)+(𝔼 y,D₁ y))/2) := by
      simp [expect_add_distrib, NNRat.smul_def, Fintype.expect_eq_sum_div_card,
        sum_add_distrib, mul_add, add_div, mul_div_assoc,
        ← sum_div, ← mul_sum]
      field_simp
      ring
    _ ≤ _ := by gcongr; linarith only [havg]

end New
