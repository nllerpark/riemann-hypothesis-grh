-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
/-
Adapted material and project-specific additions.
Upstream proof: Levent Alpöge. Readable edition: Copyright 2026 Anthropic, PBC.
Modifications and original contributions: Copyright (c) 2026 Park Junhu.
SPDX-License-Identifier: Apache-2.0
Source details and retained third-party credits: FILE_PROVENANCE_MANIFEST.tsv and ATTRIBUTION.md.
-/
import OrbitalMasses.IntegralGeometry.ProductFieldCoordinates
noncomputable section
namespace A32.ProductFieldFourier
open New InnerProductSpace Finset EuclideanSpace Complex Matrix WithLp Fintype AddChar
open scoped BigOperators
variable {G H k n m : Type*} [Group G] [Fintype G] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [Field k] [Fintype n] [DecidableEq n] [Fintype m] {u : G → H}
lemma re_sum_addChar_mean_fix_le [Fintype k] [DecidableEq k] {ψ : AddChar k ℂ}
    (hψ : ψ.IsPrimitive) (π : G →* GL n k) {Θ : G → ℝ} (hΘ : ∀ s, 0 ≤ Θ s)
    (hu : ∀ a b : G, ⟪u a, u b⟫_ℂ = Θ (a⁻¹ * b)) {x z : n → k} {X Z : ℝ}
    (hx : ∑ s : G with x = invTransposeGL (π s) • x, Θ s ≤ X)
    (hz : ∑ s : G with z = π s • z, Θ s ≤ Z) :
    (∑ s : G, ψ (x ⬝ᵥ (π s • z)) * Θ s).re ≤
      √((Fintype.card k : ℝ) ^ Fintype.card n) * ((X+Z)/2) := by
  have h_orb := A32.ProductFieldFourier.norm_sum_addChar_orbit_le hψ π hu x z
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


/-- Removing the zero kernel vector preserves the exact finite-dimensional factor.
No assumptions are imposed on the values of the two costs at zero. -/
theorem sub_one_card_mul_sum_det_eq_zero_le [DecidableEq m] [Fintype k] [DecidableEq k]
    (π : G →* GL n k) (A₀ A₁ : Matrix n m k) {Θ : G → ℝ} (hΘ : ∀ s, 0 ≤ Θ s)
    (hu : ∀ a b : G, ⟪u a,u b⟫_ℂ = Θ (a⁻¹*b))
    (D₀ D₁ : (m → k) → ℝ)
    (h_fix₀ : ∀ v : m → k, v ≠ 0 → ∑ s : G with A₀ *ᵥ v = π s • A₀ *ᵥ v, Θ s ≤ D₀ v)
    (h_fix₁ : ∀ y : m → k, y ≠ 0 →
      ∑ s : G with A₁ *ᵥ y = invTransposeGL (π s) • A₁ *ᵥ y, Θ s ≤ D₁ y) :
    ((card k : ℝ)-1) * ∑ s : G with (A₁ᵀ*(π s).val*A₀).det=0, Θ s ≤
      ((card k : ℝ)^card m-1)/(card k : ℝ)^card m *
        (∑ s : G, Θ s + Real.sqrt ((card k : ℝ)^card n)/2 *
          ((∑ v : m → k with v ≠ 0, D₀ v)+(∑ y : m → k with y ≠ 0,D₁ y))) := by
  obtain ⟨ψ,hψ⟩ : ∃ ψ : AddChar k ℂ, ψ.IsPrimitive :=
    ⟨_,FiniteField.primitiveChar_to_Complex_isPrimitive k⟩
  set r : ℝ := Real.sqrt ((card k : ℝ)^card n)
  let Z (s : G) : Matrix m m k := A₁ᵀ*(π s).val*A₀
  let W (y v : m → k) (s : G) : ℂ := ψ (y ᵥ* Z s ⬝ᵥ v)*Θ s
  have off_axes (y v : m → k) (hy : y ≠ 0) (hv : v ≠ 0) :
      (∑ s,W y v s).re ≤ r*((D₁ y+D₀ v)/2) := by
    have h_dot (s : G) : y ᵥ* Z s ⬝ᵥ v = (A₁ *ᵥ y) ⬝ᵥ (π s • A₀ *ᵥ v) := by
      simp [Z,Units.smul_def,dotProduct_mulVec,← vecMul_vecMul,vecMul_transpose]
    simp only [W,h_dot]
    exact re_sum_addChar_mean_fix_le hψ π hΘ hu (h_fix₁ y hy) (h_fix₀ v hv)
  have term_le (y v : m → k) (hy : y ≠ 0) : (∑ s,W y v s).re ≤
      if v=0 then ∑ s,Θ s else r*((D₁ y+D₀ v)/2) := by
    split_ifs with hv
    · subst v; simp [W]
    · exact off_axes y v hy hv
  have mean_eq (y : m → k) : 𝔼 v : m → k,(∑ s,W y v s).re =
      ∑ s with y ᵥ* Z s=0,Θ s := by
    rw [← re_expect,expect_sum_comm]
    simp [W,← expect_mul,expect_addChar_dotProduct hψ,sum_filter,apply_ite Complex.re]
  have kernel_bound (s : G) (hs : (Z s).det=0) :
      (card k : ℝ)-1 ≤ #{y : m → k | y ≠ 0 ∧ y ᵥ* Z s=0} := by
    have hz : (0 : m → k) ∈ (univ.filter fun y => y ᵥ* Z s=0) := by simp
    have he : (univ.filter fun y : m → k => y ᵥ* Z s=0).erase 0 =
        (univ.filter fun y : m → k => y ≠ 0 ∧ y ᵥ* Z s=0) := by
      ext y; simp [and_comm]
    have hc := Finset.card_erase_add_one hz
    rw [he] at hc
    have hf : (card k : ℝ) ≤ #{y : m → k | y ᵥ* Z s=0} :=
      mod_cast card_le_card_filter_vecMul_eq_zero hs
    have hc' : (#{y : m → k | y ≠ 0 ∧ y ᵥ* Z s=0} : ℝ)+1 =
        #{y : m → k | y ᵥ* Z s=0} := by exact_mod_cast hc
    linarith
  have hcard : ((#{y : m → k | y ≠ 0} : ℕ) : ℝ) = (card k : ℝ)^card m-1 := by
    have he : (univ.filter fun y : m → k => y ≠ 0) = univ.erase 0 := by ext; simp
    rw [he,card_erase_of_mem (mem_univ _)]
    rw [card_univ,Nat.cast_sub (Fintype.card_pos_iff.mpr (⟨0⟩ : Nonempty (m → k))),Nat.cast_one,Fintype.card_fun,Nat.cast_pow]
  have hq : ((card k : ℝ)^card m) ≠ 0 := by positivity
  calc
    ((card k : ℝ)-1) * ∑ s with (Z s).det=0,Θ s
      ≤ ∑ s, #{y : m → k | y ≠ 0 ∧ y ᵥ* Z s=0} * Θ s := by
        rw [mul_sum,sum_filter]
        apply sum_le_sum
        intro s _
        split_ifs with hs
        · exact mul_le_mul_of_nonneg_right (kernel_bound s hs) (hΘ s)
        · exact mul_nonneg (Nat.cast_nonneg _) (hΘ s)
    _ = ∑ y : m → k with y ≠ 0,∑ s with y ᵥ* Z s=0,Θ s := by
      simp only [sum_filter,natCast_card_filter,sum_mul,boole_mul]
      rw [sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      split_ifs with hy <;> simp [hy]
    _ = ∑ y : m → k with y ≠ 0,𝔼 v : m → k,(∑ s,W y v s).re := by simp only [mean_eq]
    _ ≤ ∑ y : m → k with y ≠ 0,𝔼 v : m → k,
        if v=0 then ∑ s,Θ s else r*((D₁ y+D₀ v)/2) := by
      apply sum_le_sum
      intro y hy
      exact expect_le_expect fun v _ => term_le y v (mem_filter.mp hy).2
    _ = _ := by
      simp only [Fintype.expect_eq_sum_div_card,Fintype.card_fun,Nat.cast_pow]
      rw [← Finset.sum_div]
      simp only [sum_ite,sum_const,filter_eq',mem_univ,ite_true,card_singleton,
        Nat.cast_one,nsmul_eq_mul,one_mul]
      simp only [mul_add,sum_add_distrib,← mul_sum,← sum_div,
        sum_const,nsmul_eq_mul]
      simp only [hcard]
      dsimp [r]
      ring


end A32.ProductFieldFourier
