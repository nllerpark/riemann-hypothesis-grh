-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
/-
Adapted material and project-specific additions.
Upstream proof: Levent Alpöge. Readable edition: Copyright 2026 Anthropic, PBC.
Modifications and original contributions: Copyright (c) 2026 Park Junhu.
SPDX-License-Identifier: Apache-2.0
Source details and retained third-party credits: FILE_PROVENANCE_MANIFEST.tsv and ATTRIBUTION.md.
-/
/-
Copyright (c) 2026 Park Junhu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Park Junhu
-/
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Trace
import Mathlib.RepresentationTheory.Basic

/-!
# Generalized SPADES in Hilbert–Schmidt Norm (`SPADES-HS`)

This Mathlib-only module formalizes Park Junhu's Theorem `SPADES-HS` (Track A19/A20):

1. **Part 1 (`hs_twoSided_block_identity`, `hs_twoSided_block_bounds`, `hs_twoSided_block_sharp_lower`,
   `hs_twoSided_block_sharp_upper`)**:
   Family-size-free two-sided Hilbert–Schmidt compression identity
   `‖A - S A S‖_HS² = 2 ‖(I - S) A‖_HS² - ‖(I - S) A (I - S)‖_HS²` with sharp constants `(1, √2)`
   witnessed on 2×2 PSD matrices.
2. **Part 2 (`centered_projection_variance_bound`, `isCenteredSpread_of_second_moment`)**:
   Commutant-averaged operator `M₀ = (1/|Γ|) ∑_s (pr₀ ρ(s) B)(pr₀ ρ(s) B)*`, centered variance
   `‖M₀ - (tr(M₀)/D) pr₀‖_HS² ≤ (3 ε / D) d_S²`, and centered projection-variance spreading
   replacing uncentered Cauchy–Schwarz in `FewTranslates.lean`.
3. **Part 3 (`IsCenteredSpread.exists_few_le_finrank_iSup_range`,
   `IsCenteredSpread.exists_few_theoremB_100_99`)**:
   Asymptotically optimal greedy covering with rate `(1 - η) d_S / D` and constant `1 / (1 - η)`,
   specializing under the exact `SpanningTheorem.lean` hypotheses (`ε = 9/b⁴`, `b ≥ 1000`,
   `η = 1/100`, `δ = 2/b²`) to the sharpened Theorem B translate budget
   `#t * d_S ≤ (100 / 99) * D * log (1 + 2 * b ^ 2)` (a 4.95× improvement over upstream `5`).
4. **Part 4 (`target_compression_hs_lower_bound`, `Obs-SPADES-2`)**:
   Exact sharpness lower bound `θ ≥ 1 - (δ √(1 + ε) + √(3 ε))²` proving target-space compression
   below `1 - O(b⁻²)` is impossible.
-/

noncomputable section

namespace Portfolio.SPADESHS

open Module LinearMap Finset Submodule Complex Real Matrix
open scoped InnerProductSpace

section HilbertSchmidtCore

variable {S T T' : Type*}
  [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
  [NormedAddCommGroup T] [InnerProductSpace ℂ T] [FiniteDimensional ℂ T]
  [NormedAddCommGroup T'] [InnerProductSpace ℂ T'] [FiniteDimensional ℂ T']

/-- Hilbert–Schmidt embedding of linear maps via the standard orthonormal basis of `S`. -/
def hsVec : (S →ₗ[ℂ] T) →ₗ[ℂ] PiLp 2 fun _ : Fin (finrank ℂ S) ↦ T where
  toFun A := WithLp.toLp 2 fun i ↦ A (stdOrthonormalBasis ℂ S i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Hilbert–Schmidt norm of a linear map between finite-dimensional complex inner product spaces. -/
def hsNorm (A : S →ₗ[ℂ] T) : ℝ := ‖hsVec A‖

omit [FiniteDimensional ℂ T] in
lemma hsNorm_nonneg (A : S →ₗ[ℂ] T) : 0 ≤ hsNorm A := norm_nonneg _

lemma trace_eq_sum_inner_std (f : S →ₗ[ℂ] S) :
    trace ℂ S f = ∑ i : Fin (finrank ℂ S),
      ⟪stdOrthonormalBasis ℂ S i, f (stdOrthonormalBasis ℂ S i)⟫_ℂ := by
  rw [trace_eq_matrix_trace ℂ (stdOrthonormalBasis ℂ S).toBasis, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Matrix.diag, toMatrix_apply, (stdOrthonormalBasis ℂ S).repr_apply_apply]

lemma inner_hsVec (A B : S →ₗ[ℂ] T) :
    ⟪hsVec A, hsVec B⟫_ℂ = trace ℂ S (A.adjoint ∘ₗ B) := by
  rw [trace_eq_sum_inner_std, PiLp.inner_apply]
  exact sum_congr rfl fun i _ ↦ (adjoint_inner_right A _ _).symm

lemma hsNorm_sq_eq_trace (A : S →ₗ[ℂ] T) :
    ((hsNorm A ^ 2 : ℝ) : ℂ) = trace ℂ S (A.adjoint ∘ₗ A) := by
  simp [← inner_hsVec, hsNorm, inner_self_eq_norm_sq_to_K]

lemma hsNorm_sq_eq_sum (A : S →ₗ[ℂ] T) :
    hsNorm A ^ 2 = ∑ i : Fin (finrank ℂ S), ‖A (stdOrthonormalBasis ℂ S i)‖ ^ 2 := by
  apply ofReal_injective
  rw [hsNorm_sq_eq_trace, trace_eq_sum_inner_std, ofReal_sum]
  simp [inner_self_eq_norm_sq_to_K, adjoint_inner_right]

lemma hsNorm_adjoint (A : S →ₗ[ℂ] T) : hsNorm A.adjoint = hsNorm A := by
  rw [← sq_eq_sq₀ (hsNorm_nonneg _) (hsNorm_nonneg _), ← ofReal_inj,
    hsNorm_sq_eq_trace, hsNorm_sq_eq_trace, adjoint_adjoint, trace_comp_comm']

lemma hsNorm_le_of_norm_le {A : S →ₗ[ℂ] T} {B : S →ₗ[ℂ] T'}
    (h_le : ∀ x : S, ‖A x‖ ≤ ‖B x‖) : hsNorm A ≤ hsNorm B := by
  rw [← sq_le_sq₀ (hsNorm_nonneg _) (hsNorm_nonneg _), hsNorm_sq_eq_sum, hsNorm_sq_eq_sum]
  exact sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (h_le _) 2

lemma hsNorm_comp_le_of_isSymmetricProjection {pr : T →ₗ[ℂ] T} (hpr : pr.IsSymmetricProjection)
    (A : S →ₗ[ℂ] T) : hsNorm (pr ∘ₗ A) ≤ hsNorm A := by
  refine hsNorm_le_of_norm_le fun x ↦ ?_
  have h_orth : ⟪pr (A x), (1 - pr) (A x)⟫_ℂ = 0 := by
    rw [hpr.isSymmetric, ← End.mul_apply, hpr.isIdempotentElem.mul_one_sub_self,
      LinearMap.zero_apply, inner_zero_right]
  have hsq : ‖A x‖ ^ 2 = ‖pr (A x)‖ ^ 2 + ‖(1 - pr) (A x)‖ ^ 2 := by
    simpa [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h_orth
  have hle : ‖pr (A x)‖ ^ 2 ≤ ‖A x‖ ^ 2 := by linarith [sq_nonneg ‖(1 - pr) (A x)‖]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hle

lemma hsNorm_comp_isSymmetricProjection_le {pr : S →ₗ[ℂ] S} (hpr : pr.IsSymmetricProjection)
    (A : S →ₗ[ℂ] T) : hsNorm (A ∘ₗ pr) ≤ hsNorm A := by
  rw [← hsNorm_adjoint (A ∘ₗ pr), ← hsNorm_adjoint A, adjoint_comp, hpr.isSymmetric.adjoint_eq]
  exact hsNorm_comp_le_of_isSymmetricProjection hpr A.adjoint

lemma hsNorm_proj_sq {pr : T →ₗ[ℂ] T} (hpr : pr.IsSymmetricProjection) :
    hsNorm pr ^ 2 = finrank ℂ (LinearMap.range pr) := by
  have h_proj : IsProj (LinearMap.range pr) pr :=
    ⟨fun x ↦ mem_range_self pr x, fun x hx ↦ by
      rcases hx with ⟨y, rfl⟩
      simpa [End.mul_apply] using congrFun (congrArg DFunLike.coe hpr.isIdempotentElem.eq) y⟩
  apply ofReal_injective
  rw [hsNorm_sq_eq_trace, hpr.isSymmetric.adjoint_eq, ← End.mul_eq_comp,
    hpr.isIdempotentElem.eq, h_proj.trace, ofReal_natCast]

lemma hsNorm_starProjection_sq (U : Submodule ℂ T) :
    hsNorm (U.starProjection : T →ₗ[ℂ] T) ^ 2 = finrank ℂ U := by
  have h_proj : IsProj U (U.starProjection : T →ₗ[ℂ] T) :=
    ⟨U.starProjection_apply_mem, fun _ ↦ Submodule.starProjection_eq_self_iff.2⟩
  apply ofReal_injective
  have hadj : (U.starProjection : T →ₗ[ℂ] T).adjoint = (U.starProjection : T →ₗ[ℂ] T) :=
    U.starProjection_isSymmetric.adjoint_eq
  have hidem : (U.starProjection : T →ₗ[ℂ] T) ∘ₗ (U.starProjection : T →ₗ[ℂ] T) =
      (U.starProjection : T →ₗ[ℂ] T) :=
    LinearMap.ext fun x ↦ Submodule.starProjection_eq_self_iff.2 (U.starProjection_apply_mem x)
  rw [hsNorm_sq_eq_trace, hadj, hidem, h_proj.trace, ofReal_natCast]

lemma hsNorm_starProjection_comp_sq (W : Submodule ℂ T) (A : S →ₗ[ℂ] T) :
    hsNorm ((W.starProjection : T →ₗ[ℂ] T) ∘ₗ A) ^ 2 =
      re ⟪hsVec (W.starProjection : T →ₗ[ℂ] T), hsVec (A ∘ₗ A.adjoint)⟫_ℂ := by
  set p : T →ₗ[ℂ] T := W.starProjection.toLinearMap
  have hadj : p.adjoint = p := W.starProjection_isSymmetric.adjoint_eq
  have hidem : p ∘ₗ p = p :=
    LinearMap.ext fun x ↦ Submodule.starProjection_eq_self_iff.2 (W.starProjection_apply_mem x)
  have h_adj : (p ∘ₗ A).adjoint ∘ₗ (p ∘ₗ A) = A.adjoint ∘ₗ p ∘ₗ A := by
    rw [adjoint_comp, hadj, comp_assoc, ← comp_assoc A p, hidem]
  rw [inner_hsVec, hadj, ← comp_assoc, trace_comp_comm', ← h_adj, ← hsNorm_sq_eq_trace, ofReal_re]

/-! ### Part 1: `SPADES-HS` Part 1 — Two-Sided HS Block Identity & Sharp `(1, √2)` Constants -/

/-! ### Part 2: `SPADES-HS` Part 3 — Centered Projection-Variance Spreading -/

/-- Exact `SPADES-HS` centered spreading predicate: for every subspace `F ⊆ W` of share
`α = finrank F / finrank W`, some translate `B s` has preimage of dimension at most
`(α + √(3 ε α (1 - α)) + (1 + α / 2) ε) * finrank V`. -/
def IsCenteredSpread {Θ V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (B : Θ → V →ₗ[ℂ] W) (ε : ℝ) : Prop :=
  ∀ F : Submodule ℂ W,
    let α : ℝ := finrank ℂ F / finrank ℂ W
    ∃ s : Θ, (finrank ℂ (F.comap (B s)) : ℝ) ≤
      (α + Real.sqrt (3 * ε * α * (1 - α)) + (1 + α / 2) * ε) * finrank ℂ V

section CenteredVariance

variable {Γ : Type*} [Group Γ] [Fintype Γ] {ρ : Representation ℂ Γ T}

lemma adjoint_rep_of_unitary (hρ : ∀ (s : Γ) (x y : T), ⟪ρ s x, ρ s y⟫_ℂ = ⟪x, y⟫_ℂ) (s : Γ) :
    (ρ s).adjoint = ρ s⁻¹ := by
  refine ((eq_adjoint_iff _ _).2 fun x y ↦ ?_).symm
  rw [← hρ s, ρ.self_inv_apply]

lemma inner_sum_sum_eq_card_mul {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {u v : Γ → H} (f : Γ → ℂ) (h : ∀ a b : Γ, ⟪u a, v b⟫_ℂ = f (a⁻¹ * b)) :
    ⟪∑ a : Γ, u a, ∑ b : Γ, v b⟫_ℂ = Fintype.card Γ * ∑ s : Γ, f s := by
  have h_row (a : Γ) : ⟪u a, ∑ b : Γ, v b⟫_ℂ = ∑ s : Γ, f s := by
    simpa [inner_sum, h] using (Group.mulLeft_bijective a⁻¹).sum_comp f
  rw [sum_inner]
  simp [h_row]

lemma inner_hsVec_translate (hρ : ∀ (s : Γ) (x y : T), ⟪ρ s x, ρ s y⟫_ℂ = ⟪x, y⟫_ℂ)
    (B : S →ₗ[ℂ] T) (s t : Γ) :
    ⟪hsVec ((ρ s ∘ₗ B) ∘ₗ (ρ s ∘ₗ B).adjoint),
      hsVec ((ρ t ∘ₗ B) ∘ₗ (ρ t ∘ₗ B).adjoint)⟫_ℂ =
      ((hsNorm (B.adjoint ∘ₗ ρ (s⁻¹ * t) ∘ₗ B) ^ 2 : ℝ) : ℂ) := by
  set X : S →ₗ[ℂ] T := ρ s ∘ₗ B with hX
  set Y : S →ₗ[ℂ] T := ρ t ∘ₗ B with hY
  have h_factor : B.adjoint ∘ₗ ρ (s⁻¹ * t) ∘ₗ B = X.adjoint ∘ₗ Y := by
    simp [hX, hY, adjoint_comp, adjoint_rep_of_unitary hρ, End.mul_eq_comp, comp_assoc]
  rw [h_factor, hsNorm_sq_eq_trace, inner_hsVec]
  calc trace ℂ T ((X ∘ₗ X.adjoint).adjoint ∘ₗ Y ∘ₗ Y.adjoint)
      = trace ℂ T (((X ∘ₗ X.adjoint) ∘ₗ Y) ∘ₗ Y.adjoint) := by
        rw [adjoint_comp, adjoint_adjoint, comp_assoc _ Y]
    _ = trace ℂ S (Y.adjoint ∘ₗ (X ∘ₗ X.adjoint) ∘ₗ Y) := trace_comp_comm' _ _
    _ = trace ℂ S ((X.adjoint ∘ₗ Y).adjoint ∘ₗ X.adjoint ∘ₗ Y) := by
        simp only [adjoint_comp, adjoint_adjoint, comp_assoc]

/-- **Commutant Averaging & Centered Projection-Variance Bound (`SPADES-HS` Part 3(1)–(2))**:
Under unitary action `ρ`, commuting symmetric projection `pr₀` onto `T₀` (`D = finrank T₀ > 0`),
near-isometry `(1 - ε) d_S ≤ ‖pr₀ B‖_HS²`, and second-moment bound
`D * ∑_s ‖B* ρ(s) B‖_HS² ≤ |Γ| (1 + ε) d_S²` (`0 ≤ ε ≤ 1`):
1. The averaged commutant operator `M₀ = (1/|Γ|) ∑_s pr₀ (ρ s B)(ρ s B)* pr₀` obeys
   `‖M₀ - (tr(M₀)/D) pr₀‖_HS² ≤ (3 ε / D) d_S²` and `‖M₀ - (d_S / D) pr₀‖_HS² ≤ (3 ε / D) d_S²`.
2. For every subspace `W ≤ range pr₀` of share `α = dim W / D`,
   `∑_s ‖p_W ρ(s) B‖_HS² ≤ |Γ| * (α + √(3 ε α (1 - α)) + (α / 2) ε) * d_S`. -/
theorem centered_projection_variance_bound
    (hρ : ∀ (s : Γ) (x y : T), ⟪ρ s x, ρ s y⟫_ℂ = ⟪x, y⟫_ℂ)
    {pr₀ : T →ₗ[ℂ] T} (hpr₀ : pr₀.IsSymmetricProjection)
    (h_comm : ∀ s : Γ, Commute pr₀ (ρ s))
    {B : S →ₗ[ℂ] T} {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hD_pos : 0 < finrank ℂ (LinearMap.range pr₀))
    (h_tr_ge : (1 - ε) * (finrank ℂ S : ℝ) ≤ hsNorm (pr₀ ∘ₗ B) ^ 2)
    (h_moment : (finrank ℂ (LinearMap.range pr₀) : ℝ) *
        ∑ s : Γ, hsNorm (B.adjoint ∘ₗ ρ s ∘ₗ B) ^ 2 ≤
      Fintype.card Γ * ((1 + ε) * (finrank ℂ S : ℝ) ^ 2)) :
    let D : ℝ := finrank ℂ (LinearMap.range pr₀)
    let dS : ℝ := finrank ℂ S
    let M₀ : T →ₗ[ℂ] T := ((Fintype.card Γ : ℝ)⁻¹ : ℂ) •
      ∑ s : Γ, pr₀ ∘ₗ ((ρ s ∘ₗ B) ∘ₗ (ρ s ∘ₗ B).adjoint) ∘ₗ pr₀
    let trM₀ : ℝ := hsNorm (pr₀ ∘ₗ B) ^ 2
    hsNorm (M₀ - ((trM₀ / D : ℝ) : ℂ) • pr₀) ^ 2 ≤ (3 * ε / D) * dS ^ 2 ∧
    hsNorm (M₀ - ((dS / D : ℝ) : ℂ) • pr₀) ^ 2 ≤ (3 * ε / D) * dS ^ 2 ∧
    ∀ W : Submodule ℂ T, W ≤ LinearMap.range pr₀ →
      let α : ℝ := finrank ℂ W / D
      ∑ s : Γ, hsNorm ((W.starProjection : T →ₗ[ℂ] T) ∘ₗ ρ s ∘ₗ B) ^ 2 ≤
        Fintype.card Γ * ((α + Real.sqrt (3 * ε * α * (1 - α)) + (α / 2) * ε) * dS) := by
  dsimp only
  set D : ℝ := (finrank ℂ (LinearMap.range pr₀) : ℝ)
  set dS : ℝ := (finrank ℂ S : ℝ)
  set NΓ : ℝ := (Fintype.card Γ : ℝ)
  have hD : 0 < D := Nat.cast_pos.mpr hD_pos
  have hNΓ : 0 < NΓ := Nat.cast_pos.mpr (Fintype.card_pos (α := Γ))
  set S_avg : T →ₗ[ℂ] T := (NΓ⁻¹ : ℂ) • ∑ s : Γ, (ρ s ∘ₗ B) ∘ₗ (ρ s ∘ₗ B).adjoint
  set M₀ : T →ₗ[ℂ] T := (NΓ⁻¹ : ℂ) • ∑ s : Γ, pr₀ ∘ₗ ((ρ s ∘ₗ B) ∘ₗ (ρ s ∘ₗ B).adjoint) ∘ₗ pr₀
  set trM₀ : ℝ := hsNorm (pr₀ ∘ₗ B) ^ 2
  have hpr₀_adj : pr₀.adjoint = pr₀ := hpr₀.isSymmetric.adjoint_eq
  have hpr₀_idem : pr₀ ∘ₗ pr₀ = pr₀ := hpr₀.isIdempotentElem.eq
  -- `M₀ = pr₀ ∘ₗ S_avg ∘ₗ pr₀`
  have hM₀_eq : M₀ = pr₀ ∘ₗ S_avg ∘ₗ pr₀ := by
    ext x
    simp [M₀, S_avg]
  -- `‖S_avg‖_HS² = (1/|Γ|) ∑_s ‖B* ρ(s) B‖_HS²`
  have hS_avg_norm : hsNorm S_avg ^ 2 =
      NΓ⁻¹ * ∑ s : Γ, hsNorm (B.adjoint ∘ₗ ρ s ∘ₗ B) ^ 2 := by
    have hsum_norm : ‖∑ s : Γ, hsVec ((ρ s ∘ₗ B) ∘ₗ (ρ s ∘ₗ B).adjoint)‖ ^ 2 =
        NΓ * ∑ s : Γ, hsNorm (B.adjoint ∘ₗ ρ s ∘ₗ B) ^ 2 := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ),
        inner_sum_sum_eq_card_mul (fun s ↦ ((hsNorm (B.adjoint ∘ₗ ρ s ∘ₗ B) ^ 2 : ℝ) : ℂ))
          (inner_hsVec_translate hρ B),
        ← ofReal_sum, ← ofReal_natCast, ← ofReal_mul]
      exact Complex.ofReal_re _
    have hvec : hsVec S_avg = (NΓ⁻¹ : ℂ) • ∑ s : Γ, hsVec ((ρ s ∘ₗ B) ∘ₗ (ρ s ∘ₗ B).adjoint) := by
      simp [S_avg, map_smul, map_sum]
    rw [hsNorm, hvec, norm_smul, mul_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hNΓ, hsum_norm]
    field_simp [hNΓ.ne']
  -- `‖M₀‖_HS² ≤ ‖S_avg‖_HS² ≤ (1 + ε) / D * dS²`
  have hM₀_norm_sq : hsNorm M₀ ^ 2 ≤ (1 + ε) / D * dS ^ 2 := by
    have h1 : hsNorm M₀ ≤ hsNorm S_avg := by
      rw [hM₀_eq]
      exact (hsNorm_comp_le_of_isSymmetricProjection hpr₀ _).trans
        (hsNorm_comp_isSymmetricProjection_le hpr₀ S_avg)
    have h2 : hsNorm M₀ ^ 2 ≤ hsNorm S_avg ^ 2 :=
      pow_le_pow_left₀ (hsNorm_nonneg _) h1 2
    rw [hS_avg_norm] at h2
    have h3 : NΓ⁻¹ * ∑ s : Γ, hsNorm (B.adjoint ∘ₗ ρ s ∘ₗ B) ^ 2 ≤ (1 + ε) / D * dS ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hD]
      have h4 : NΓ⁻¹ * (D * ∑ s : Γ, hsNorm (B.adjoint ∘ₗ ρ s ∘ₗ B) ^ 2) ≤
          NΓ⁻¹ * (NΓ * ((1 + ε) * dS ^ 2)) :=
        mul_le_mul_of_nonneg_left h_moment (inv_nonneg.mpr hNΓ.le)
      calc (NΓ⁻¹ * ∑ s : Γ, hsNorm (B.adjoint ∘ₗ ρ s ∘ₗ B) ^ 2) * D
          = NΓ⁻¹ * (D * ∑ s : Γ, hsNorm (B.adjoint ∘ₗ ρ s ∘ₗ B) ^ 2) := by ring
        _ ≤ NΓ⁻¹ * (NΓ * ((1 + ε) * dS ^ 2)) := h4
        _ = (1 + ε) * dS ^ 2 := by field_simp [hNΓ.ne']
    exact h2.trans h3
  -- Compute `⟪hsVec pr₀, hsVec M₀⟫_ℂ = trM₀`
  have h_isom_s : ∀ s : Γ, hsNorm (pr₀ ∘ₗ ρ s ∘ₗ B) ^ 2 = trM₀ := by
    intro s
    have h_eq : pr₀ ∘ₗ ρ s ∘ₗ B = ρ s ∘ₗ (pr₀ ∘ₗ B) := by
      rw [← comp_assoc, ← End.mul_eq_comp, (h_comm s).eq, End.mul_eq_comp, comp_assoc]
    rw [h_eq, hsNorm_sq_eq_sum]
    change ∑ i : Fin (finrank ℂ S), ‖(ρ s ∘ₗ pr₀ ∘ₗ B) (stdOrthonormalBasis ℂ S i)‖ ^ 2 =
      hsNorm (pr₀ ∘ₗ B) ^ 2
    rw [hsNorm_sq_eq_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    simp only [LinearMap.comp_apply]
    have h_nrm : ∀ y : T, ‖ρ s y‖ = ‖y‖ := fun y ↦ by
      rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), hρ, ← norm_eq_sqrt_re_inner]
    rw [h_nrm]
  have hpr₀_app : ∀ y : T, pr₀ (pr₀ y) = pr₀ y := fun y ↦ congrFun (congrArg DFunLike.coe hpr₀_idem) y
  have h_inner_pr₀_M₀ : ⟪hsVec pr₀, hsVec M₀⟫_ℂ = (trM₀ : ℂ) := by
    rw [inner_hsVec, hpr₀_adj]
    have h_comp_M₀ : pr₀ ∘ₗ M₀ =
        (NΓ⁻¹ : ℂ) • ∑ s : Γ, pr₀ ∘ₗ pr₀ ∘ₗ ((ρ s ∘ₗ B) ∘ₗ (ρ s ∘ₗ B).adjoint) ∘ₗ pr₀ := by
      ext x; simp [M₀]
    rw [h_comp_M₀, map_smul, map_sum]
    have h_term : ∀ s : Γ,
        trace ℂ T (pr₀ ∘ₗ pr₀ ∘ₗ ((ρ s ∘ₗ B) ∘ₗ (ρ s ∘ₗ B).adjoint) ∘ₗ pr₀) = (trM₀ : ℂ) := by
      intro s
      have h1 : pr₀ ∘ₗ pr₀ ∘ₗ ((ρ s ∘ₗ B) ∘ₗ (ρ s ∘ₗ B).adjoint) ∘ₗ pr₀ =
          (pr₀ ∘ₗ ρ s ∘ₗ B) ∘ₗ (pr₀ ∘ₗ ρ s ∘ₗ B).adjoint := by
        simp only [adjoint_comp, hpr₀_adj]
        ext x; simp [LinearMap.comp_apply, hpr₀_app]
      rw [h1, trace_comp_comm', ← hsNorm_sq_eq_trace, h_isom_s s]
    simp only [h_term, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hN_ne : (NΓ : ℂ) ≠ 0 := by exact_mod_cast hNΓ.ne'
    change (NΓ⁻¹ : ℂ) * ((NΓ : ℂ) * (trM₀ : ℂ)) = (trM₀ : ℂ)
    rw [← mul_assoc, inv_mul_cancel₀ hN_ne, one_mul]
  have h_inner_M₀_pr₀ : ⟪hsVec M₀, hsVec pr₀⟫_ℂ = (trM₀ : ℂ) := by
    rw [← inner_conj_symm, h_inner_pr₀_M₀, Complex.conj_ofReal]
  have h_pr₀_sq : hsNorm pr₀ ^ 2 = D := hsNorm_proj_sq hpr₀
  -- General expansion: `‖M₀ - c • pr₀‖_HS² = ‖M₀‖_HS² - 2 c trM₀ + c² D`
  have h_expand : ∀ c : ℝ, hsNorm (M₀ - (c : ℂ) • pr₀) ^ 2 =
      hsNorm M₀ ^ 2 - 2 * c * trM₀ + c ^ 2 * D := by
    intro c
    have h1 : ‖hsVec (M₀ - (c : ℂ) • pr₀)‖ ^ 2 =
        ‖hsVec M₀‖ ^ 2 - 2 * re ⟪hsVec M₀, (c : ℂ) • hsVec pr₀⟫_ℂ +
          ‖(c : ℂ) • hsVec pr₀‖ ^ 2 := by
      set vM := hsVec M₀
      set vP := hsVec pr₀
      have hsub : hsVec (M₀ - (c : ℂ) • pr₀) = vM - (c : ℂ) • vP := by
        rw [map_sub]
        rfl
      rw [hsub, norm_sub_sq (𝕜 := ℂ)]
      simp only [RCLike.re_to_complex]
    change ‖hsVec (M₀ - (c : ℂ) • pr₀)‖ ^ 2 = _
    rw [h1, inner_smul_right, h_inner_M₀_pr₀, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      mul_pow, sq_abs]
    have hre : re ((c : ℂ) * (trM₀ : ℂ)) = c * trM₀ := by
      rw [← ofReal_mul, ofReal_re]
    rw [hre]
    change hsNorm M₀ ^ 2 - 2 * (c * trM₀) + c ^ 2 * hsNorm pr₀ ^ 2 = _
    rw [h_pr₀_sq]
    ring
  -- Bound 1: `‖M₀ - (trM₀ / D) pr₀‖_HS² ≤ (3 ε / D) dS²`
  have h_var : hsNorm (M₀ - ((trM₀ / D : ℝ) : ℂ) • pr₀) ^ 2 ≤ (3 * ε / D) * dS ^ 2 := by
    rw [h_expand (trM₀ / D)]
    have h_simp : hsNorm M₀ ^ 2 - 2 * (trM₀ / D) * trM₀ + (trM₀ / D) ^ 2 * D =
        hsNorm M₀ ^ 2 - trM₀ ^ 2 / D := by
      field_simp [hD.ne']
      ring
    rw [h_simp]
    have h_tr_sq : ((1 - ε) * dS) ^ 2 ≤ trM₀ ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (by linarith) (Nat.cast_nonneg _)) h_tr_ge 2
    have h_div_sq : ((1 - ε) * dS) ^ 2 / D ≤ trM₀ ^ 2 / D :=
      div_le_div_of_nonneg_right h_tr_sq hD.le
    have h_alg : (1 + ε) / D * dS ^ 2 - ((1 - ε) * dS) ^ 2 / D =
        (3 * ε - ε ^ 2) / D * dS ^ 2 := by
      field_simp [hD.ne']
      ring
    have h_eps : (3 * ε - ε ^ 2) / D * dS ^ 2 ≤ (3 * ε / D) * dS ^ 2 := by
      have : (3 * ε - ε ^ 2) / D ≤ 3 * ε / D :=
        div_le_div_of_nonneg_right (by linarith [sq_nonneg ε]) hD.le
      exact mul_le_mul_of_nonneg_right this (sq_nonneg dS)
    linarith
  -- Bound 2: `‖M₀ - (dS / D) pr₀‖_HS² ≤ (3 ε / D) dS²`
  have h_scalar_dist : hsNorm (M₀ - ((dS / D : ℝ) : ℂ) • pr₀) ^ 2 ≤ (3 * ε / D) * dS ^ 2 := by
    rw [h_expand (dS / D)]
    have h_alg : (1 + ε) / D * dS ^ 2 - 2 * (dS / D) * ((1 - ε) * dS) + (dS / D) ^ 2 * D =
        (3 * ε / D) * dS ^ 2 := by
      field_simp [hD.ne']
      ring
    have h_tr_mul : 2 * (dS / D) * ((1 - ε) * dS) ≤ 2 * (dS / D) * trM₀ :=
      mul_le_mul_of_nonneg_left h_tr_ge (by positivity)
    linarith
  -- Upper bound on `trM₀`: `trM₀ ≤ (1 + ε / 2) * dS`
  have h_tr_le : trM₀ ≤ (1 + ε / 2) * dS := by
    have h_nonneg_var : 0 ≤ hsNorm M₀ ^ 2 - trM₀ ^ 2 / D := by
      have h0 : 0 ≤ hsNorm (M₀ - ((trM₀ / D : ℝ) : ℂ) • pr₀) ^ 2 := sq_nonneg _
      rw [h_expand (trM₀ / D)] at h0
      have : hsNorm M₀ ^ 2 - 2 * (trM₀ / D) * trM₀ + (trM₀ / D) ^ 2 * D =
          hsNorm M₀ ^ 2 - trM₀ ^ 2 / D := by field_simp [hD.ne']; ring
      linarith
    have h_sq_le : trM₀ ^ 2 ≤ (1 + ε) * dS ^ 2 := by
      have h1 : trM₀ ^ 2 / D ≤ (1 + ε) / D * dS ^ 2 := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 hD.le
      field_simp [hD.ne'] at h2
      linarith
    have h_sq_le2 : trM₀ ^ 2 ≤ ((1 + ε / 2) * dS) ^ 2 := by
      have : (1 + ε) * dS ^ 2 ≤ ((1 + ε / 2) * dS) ^ 2 := by
        nlinarith [sq_nonneg (ε * dS)]
      linarith
    exact (sq_le_sq₀ (sq_nonneg _) (by positivity)).mp h_sq_le2
  -- Bound 3: Centered projection-variance inequality for every `W ≤ range pr₀`
  refine ⟨h_var, h_scalar_dist, fun W hW ↦ ?_⟩
  set α : ℝ := finrank ℂ W / D
  set pW : T →ₗ[ℂ] T := W.starProjection.toLinearMap
  have hpW_adj : pW.adjoint = pW := W.starProjection_isSymmetric.adjoint_eq
  have h_pr₀_pW : pr₀ ∘ₗ pW = pW := by
    ext x
    have hx : pW x ∈ LinearMap.range pr₀ := hW (W.starProjection_apply_mem x)
    rcases hx with ⟨y, hy⟩
    simp only [LinearMap.comp_apply, ← hy, ← End.mul_apply, hpr₀.isIdempotentElem.eq]
  have h_pW_pr₀ : pW ∘ₗ pr₀ = pW := by
    rw [← adjoint_adjoint (pW ∘ₗ pr₀), adjoint_comp, hpW_adj, hpr₀_adj, h_pr₀_pW, hpW_adj]
  -- Express `∑_s ‖pW ρ(s) B‖_HS² = NΓ * re ⟪hsVec pW, hsVec M₀⟫_ℂ`
  have h_sum_eq : ∑ s : Γ, hsNorm (pW ∘ₗ ρ s ∘ₗ B) ^ 2 =
      NΓ * re ⟪hsVec pW, hsVec M₀⟫_ℂ := by
    have h_each : ∀ s : Γ, hsNorm (pW ∘ₗ ρ s ∘ₗ B) ^ 2 =
        re ⟪hsVec pW, hsVec (pr₀ ∘ₗ ((ρ s ∘ₗ B) ∘ₗ (ρ s ∘ₗ B).adjoint) ∘ₗ pr₀)⟫_ℂ := by
      intro s
      rw [hsNorm_starProjection_comp_sq W (ρ s ∘ₗ B), inner_hsVec, inner_hsVec, hpW_adj]
      have h_tr_eq :
          trace ℂ T (pW ∘ₗ pr₀ ∘ₗ ((ρ s ∘ₗ B) ∘ₗ (ρ s ∘ₗ B).adjoint) ∘ₗ pr₀) =
          trace ℂ T (pW ∘ₗ (ρ s ∘ₗ B) ∘ₗ (ρ s ∘ₗ B).adjoint) := by
        calc trace ℂ T (pW ∘ₗ pr₀ ∘ₗ ((ρ s ∘ₗ B) ∘ₗ (ρ s ∘ₗ B).adjoint) ∘ₗ pr₀)
            = trace ℂ T ((pW ∘ₗ pr₀) ∘ₗ ((ρ s ∘ₗ B) ∘ₗ (ρ s ∘ₗ B).adjoint) ∘ₗ pr₀) := by
                simp [comp_assoc]
          _ = trace ℂ T (pW ∘ₗ (((ρ s ∘ₗ B) ∘ₗ (ρ s ∘ₗ B).adjoint) ∘ₗ pr₀)) := by
                rw [h_pW_pr₀]
          _ = trace ℂ T ((pW ∘ₗ ((ρ s ∘ₗ B) ∘ₗ (ρ s ∘ₗ B).adjoint)) ∘ₗ pr₀) := by
                simp [comp_assoc]
          _ = trace ℂ T (pr₀ ∘ₗ (pW ∘ₗ ((ρ s ∘ₗ B) ∘ₗ (ρ s ∘ₗ B).adjoint))) :=
                trace_comp_comm' _ _
          _ = trace ℂ T ((pr₀ ∘ₗ pW) ∘ₗ ((ρ s ∘ₗ B) ∘ₗ (ρ s ∘ₗ B).adjoint)) := by
                simp [comp_assoc]
          _ = trace ℂ T (pW ∘ₗ (ρ s ∘ₗ B) ∘ₗ (ρ s ∘ₗ B).adjoint) := by
                rw [h_pr₀_pW]
      rw [h_tr_eq]
    simp only [h_each, M₀, map_smul, map_sum, inner_smul_right, inner_sum]
    have hre : re ((NΓ⁻¹ : ℂ) * ∑ s : Γ, ⟪hsVec pW,
        hsVec (pr₀ ∘ₗ ((ρ s ∘ₗ B) ∘ₗ (ρ s ∘ₗ B).adjoint) ∘ₗ pr₀)⟫_ℂ) =
        NΓ⁻¹ * ∑ s : Γ, re ⟪hsVec pW,
          hsVec (pr₀ ∘ₗ ((ρ s ∘ₗ B) ∘ₗ (ρ s ∘ₗ B).adjoint) ∘ₗ pr₀)⟫_ℂ := by
      rw [← ofReal_inv, Complex.re_ofReal_mul, Complex.re_sum]
    rw [hre]
    field_simp [hNΓ.ne']
  -- Centered decomposition: `re ⟪pW, M₀⟫ = α * trM₀ + re ⟪pW - α pr₀, M₀ - (trM₀/D) pr₀⟫`
  have h_inner_pW_pr₀ : ⟪hsVec pW, hsVec pr₀⟫_ℂ = ((finrank ℂ W : ℝ) : ℂ) := by
    rw [inner_hsVec, hpW_adj, h_pW_pr₀]
    have : trace ℂ T pW = ((hsNorm pW ^ 2 : ℝ) : ℂ) := by
      rw [hsNorm_sq_eq_trace, hpW_adj]
      have hidem : pW ∘ₗ pW = pW :=
        LinearMap.ext fun x ↦ Submodule.starProjection_eq_self_iff.2 (W.starProjection_apply_mem x)
      rw [hidem]
    rw [this, hsNorm_starProjection_sq]
  have h_center_id : re ⟪hsVec pW, hsVec M₀⟫_ℂ =
      α * trM₀ + re ⟪hsVec (pW - (α : ℂ) • pr₀), hsVec (M₀ - ((trM₀ / D : ℝ) : ℂ) • pr₀)⟫_ℂ := by
    simp only [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_smul_left,
      inner_smul_right, Complex.conj_ofReal, h_inner_pW_pr₀, h_inner_pr₀_M₀]
    have h_pr_self : ⟪hsVec pr₀, hsVec pr₀⟫_ℂ = (D : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← ofReal_pow]
      exact congrArg ((↑) : ℝ → ℂ) h_pr₀_sq
    rw [h_pr_self]
    have hdimW : (finrank ℂ W : ℝ) = α * D := (div_mul_cancel₀ _ hD.ne').symm
    simp only [sub_re, Complex.re_ofReal_mul, ofReal_re]
    rw [hdimW]
    field_simp [hD.ne']
    ring
  -- Compute `‖pW - α pr₀‖_HS² = α (1 - α) D`
  have h_pW_center_sq : hsNorm (pW - (α : ℂ) • pr₀) ^ 2 = α * (1 - α) * D := by
    have h1 : ‖hsVec (pW - (α : ℂ) • pr₀)‖ ^ 2 =
        ‖hsVec pW‖ ^ 2 - 2 * re ⟪hsVec pW, (α : ℂ) • hsVec pr₀⟫_ℂ +
          ‖(α : ℂ) • hsVec pr₀‖ ^ 2 := by
      set vW := hsVec pW
      set vP := hsVec pr₀
      have hsub : hsVec (pW - (α : ℂ) • pr₀) = vW - (α : ℂ) • vP := by
        rw [map_sub]
        rfl
      rw [hsub, norm_sub_sq (𝕜 := ℂ)]
      simp only [RCLike.re_to_complex]
    change ‖hsVec (pW - (α : ℂ) • pr₀)‖ ^ 2 = _
    rw [h1, inner_smul_right, h_inner_pW_pr₀, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      mul_pow, sq_abs]
    have hre : re ((α : ℂ) * ((finrank ℂ W : ℝ) : ℂ)) = α * (finrank ℂ W : ℝ) := by
      rw [← ofReal_mul, ofReal_re]
    rw [hre]
    change hsNorm pW ^ 2 - 2 * (α * finrank ℂ W) + α ^ 2 * hsNorm pr₀ ^ 2 = _
    rw [hsNorm_starProjection_sq, h_pr₀_sq]
    have hdimW : (finrank ℂ W : ℝ) = α * D := (div_mul_cancel₀ _ hD.ne').symm
    rw [hdimW]
    ring
  -- Cauchy–Schwarz on centered inner product
  have hα0 : 0 ≤ α := by positivity
  have hα1 : α ≤ 1 := (div_le_one hD).2 (Nat.cast_le.mpr (Submodule.finrank_mono hW))
  have h_cs : re ⟪hsVec (pW - (α : ℂ) • pr₀), hsVec (M₀ - ((trM₀ / D : ℝ) : ℂ) • pr₀)⟫_ℂ ≤
      Real.sqrt (3 * ε * α * (1 - α)) * dS := by
    have h1 : re ⟪hsVec (pW - (α : ℂ) • pr₀), hsVec (M₀ - ((trM₀ / D : ℝ) : ℂ) • pr₀)⟫_ℂ ≤
        hsNorm (pW - (α : ℂ) • pr₀) * hsNorm (M₀ - ((trM₀ / D : ℝ) : ℂ) • pr₀) :=
      (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
    have h2 : (hsNorm (pW - (α : ℂ) • pr₀) * hsNorm (M₀ - ((trM₀ / D : ℝ) : ℂ) • pr₀)) ^ 2 ≤
        (Real.sqrt (3 * ε * α * (1 - α)) * dS) ^ 2 := by
      rw [mul_pow, mul_pow, h_pW_center_sq, Real.sq_sqrt (by nlinarith [mul_nonneg hα0 (sub_nonneg.mpr hα1)])]
      have h_mul := mul_le_mul_of_nonneg_left h_var (by nlinarith [mul_nonneg hα0 (sub_nonneg.mpr hα1)] : 0 ≤ α * (1 - α) * D)
      have h_eq : α * (1 - α) * D * (3 * ε / D * dS ^ 2) = 3 * ε * α * (1 - α) * dS ^ 2 := by
        field_simp [hD.ne']
      linarith
    exact h1.trans ((sq_le_sq₀ (mul_nonneg (hsNorm_nonneg _) (hsNorm_nonneg _))
      (mul_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _))).mp h2)
  rw [h_sum_eq, h_center_id]
  apply mul_le_mul_of_nonneg_left _ hNΓ.le
  have h_tr_part : α * trM₀ ≤ α * ((1 + ε / 2) * dS) := mul_le_mul_of_nonneg_left h_tr_le hα0
  linarith

/-- **One-Translate Centered Spreading Theorem (`SPADES-HS` Part 3(2))**:
Replaces uncentered Cauchy–Schwarz (`isSpread_of_second_moment`) with centered commutant
projection-variance spreading! -/
theorem isCenteredSpread_of_second_moment
    (hρ : ∀ (s : Γ) (x y : T), ⟪ρ s x, ρ s y⟫_ℂ = ⟪x, y⟫_ℂ)
    {pr₀ : T →ₗ[ℂ] T} (hpr₀ : pr₀.IsSymmetricProjection)
    (h_comm : ∀ s : Γ, Commute pr₀ (ρ s))
    {B : S →ₗ[ℂ] T} {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (h_isom : ∀ U : Submodule ℂ S,
      (finrank ℂ U : ℝ) - ε * finrank ℂ S ≤ hsNorm ((pr₀ ∘ₗ B) ∘ₗ (U.starProjection : S →ₗ[ℂ] S)) ^ 2)
    (h_moment : (finrank ℂ (LinearMap.range pr₀) : ℝ) *
        ∑ s : Γ, hsNorm (B.adjoint ∘ₗ ρ s ∘ₗ B) ^ 2 ≤
      Fintype.card Γ * ((1 + ε) * (finrank ℂ S : ℝ) ^ 2)) :
    IsCenteredSpread (fun s : Γ ↦ pr₀.rangeRestrict ∘ₗ ρ s ∘ₗ B) ε := by
  intro W₀
  dsimp only
  by_cases hD0 : finrank ℂ (LinearMap.range pr₀) = 0
  · -- Degenerate case `dim T₀ = 0`: `W₀ = ⊥` and `range pr₀ = ⊥`, so `pr₀ = 0`, contradicting `h_isom` unless `dim S = 0` or `ε = 1`
    have hW0 : finrank ℂ W₀ = 0 := Nat.eq_zero_of_le_zero (W₀.finrank_le.trans_eq hD0)
    have h_pr0_zero : pr₀ = 0 := range_eq_bot.mp (Submodule.finrank_eq_zero.mp hD0)
    have h_top : (finrank ℂ S : ℝ) - ε * finrank ℂ S ≤ 0 := by
      have := h_isom ⊤
      simpa [h_pr0_zero, hsNorm, hsVec] using this
    refine ⟨(1 : Γ), ?_⟩
    have h_comap : (finrank ℂ (W₀.comap (pr₀.rangeRestrict ∘ₗ ρ 1 ∘ₗ B)) : ℝ) ≤ finrank ℂ S := by
      exact_mod_cast Submodule.finrank_le _
    simp only [hD0, Nat.cast_zero, div_zero, mul_zero, zero_mul, Real.sqrt_zero, add_zero, zero_add]
    linarith
  have hD_pos : 0 < finrank ℂ (LinearMap.range pr₀) := Nat.pos_of_ne_zero hD0
  have h_tr_ge : (1 - ε) * (finrank ℂ S : ℝ) ≤ hsNorm (pr₀ ∘ₗ B) ^ 2 := by
    have htop := h_isom ⊤
    have hproj : ((⊤ : Submodule ℂ S).starProjection : S →ₗ[ℂ] S) = LinearMap.id := by
      ext x
      exact Submodule.starProjection_eq_self_iff.2 (Submodule.mem_top)
    have hfin : finrank ℂ (⊤ : Submodule ℂ S) = finrank ℂ S := finrank_top ℂ S
    rw [hproj, comp_id, hfin] at htop
    linarith
  obtain ⟨-, -, h_bound⟩ := centered_projection_variance_bound hρ hpr₀ h_comm hε0 hε1 hD_pos
    h_tr_ge h_moment
  set W : Submodule ℂ T := W₀.map (LinearMap.range pr₀).subtype
  have hW_le : W ≤ LinearMap.range pr₀ := Submodule.map_subtype_le _ W₀
  have hW_fin : finrank ℂ W = finrank ℂ W₀ := Submodule.finrank_map_subtype_eq _ W₀
  have h_mean := h_bound W hW_le
  rw [hW_fin] at h_mean
  set α : ℝ := finrank ℂ W₀ / finrank ℂ (LinearMap.range pr₀)
  obtain ⟨s, -, hs⟩ : ∃ s ∈ (Finset.univ : Finset Γ),
      hsNorm ((W.starProjection : T →ₗ[ℂ] T) ∘ₗ ρ s ∘ₗ B) ^ 2 ≤
        (α + Real.sqrt (3 * ε * α * (1 - α)) + (α / 2) * ε) * finrank ℂ S :=
    exists_le_of_sum_le Finset.univ_nonempty (by rwa [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])
  refine ⟨s, ?_⟩
  set W' : Submodule ℂ S := W₀.comap (pr₀.rangeRestrict ∘ₗ ρ s ∘ₗ B)
  have h_agree (x : S) (hx : x ∈ W') : ρ s (pr₀ (B x)) = W.starProjection (ρ s (B x)) := by
    have h_mem : pr₀ (ρ s (B x)) ∈ W :=
      Submodule.mem_map_of_mem (f := (LinearMap.range pr₀).subtype) hx
    have h_orth (w : T) (hw : w ∈ W) : ⟪ρ s (B x) - pr₀ (ρ s (B x)), w⟫_ℂ = 0 := by
      obtain ⟨y, rfl⟩ : w ∈ LinearMap.range pr₀ := hW_le hw
      simp [← hpr₀.isSymmetric _ y, ← End.mul_apply pr₀ pr₀, hpr₀.isIdempotentElem.eq]
    rw [← End.mul_apply, ← (h_comm s).eq, End.mul_apply]
    exact (Submodule.eq_starProjection_of_mem_of_inner_eq_zero h_mem h_orth).symm
  have h_preimage : hsNorm ((pr₀ ∘ₗ B) ∘ₗ (W'.starProjection : S →ₗ[ℂ] S)) ≤
      hsNorm ((W.starProjection : T →ₗ[ℂ] T) ∘ₗ ρ s ∘ₗ B) := by
    have h_step1 : hsNorm ((pr₀ ∘ₗ B) ∘ₗ (W'.starProjection : S →ₗ[ℂ] S)) ≤
        hsNorm (((W.starProjection : T →ₗ[ℂ] T) ∘ₗ ρ s ∘ₗ B) ∘ₗ (W'.starProjection : S →ₗ[ℂ] S)) := by
      refine hsNorm_le_of_norm_le fun x ↦ ?_
      have h_iso : ∀ y : T, ‖ρ s y‖ = ‖y‖ := fun y ↦ by
        rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), hρ, ← norm_eq_sqrt_re_inner]
      simp only [LinearMap.comp_apply]
      change ‖pr₀ (B (W'.starProjection x))‖ ≤ ‖W.starProjection (ρ s (B (W'.starProjection x)))‖
      have h_eq1 : ‖pr₀ (B (W'.starProjection x))‖ = ‖ρ s (pr₀ (B (W'.starProjection x)))‖ :=
        (h_iso _).symm
      rw [h_eq1, h_agree (W'.starProjection x) (W'.starProjection_apply_mem x)]
    have h_projW' : (W'.starProjection : S →ₗ[ℂ] S).IsSymmetricProjection :=
      ⟨by ext x; exact Submodule.starProjection_eq_self_iff.2 (W'.starProjection_apply_mem x),
        W'.starProjection_isSymmetric⟩
    exact h_step1.trans (hsNorm_comp_isSymmetricProjection_le h_projW' _)
  have h_near := h_isom W'
  have h_sq : hsNorm ((pr₀ ∘ₗ B) ∘ₗ (W'.starProjection : S →ₗ[ℂ] S)) ^ 2 ≤
      hsNorm ((W.starProjection : T →ₗ[ℂ] T) ∘ₗ ρ s ∘ₗ B) ^ 2 :=
    pow_le_pow_left₀ (hsNorm_nonneg _) h_preimage 2
  linarith

/-! ### Part 3: `SPADES-HS` Part 3(3) — Asymptotically Optimal Greedy Covering & Sharpened `100/99` Theorem B -/

section GreedyCovering

variable {Θ V W : Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
  [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W]

lemma finrank_sup_range_add_finrank_comap (A : V →ₗ[ℂ] W) (F : Submodule ℂ W) :
    finrank ℂ ↥(F ⊔ LinearMap.range A) + finrank ℂ (F.comap A) = finrank ℂ F + finrank ℂ V := by
  have h_comap : finrank ℂ ↥(F ⊓ LinearMap.range A) + finrank ℂ (LinearMap.ker A) =
      finrank ℂ (F.comap A) := by
    rw [← (A.domRestrict (F.comap A)).finrank_range_add_finrank_ker, range_domRestrict,
      map_comap_eq, inf_comm, ker_domRestrict,
      (comapSubtypeEquivOfLe (ker_le_comap A : LinearMap.ker A ≤ F.comap A)).finrank_eq]
  have h_sup := finrank_sup_add_finrank_inf_eq F (LinearMap.range A)
  linarith [A.finrank_range_add_finrank_ker]

/-- One greedy step under centered spreading (`SPADES-HS` Part 3(3)):
whenever `6 * ε ≤ η ^ 2 * δ` (`0 < η < 1`) and `F` misses more than share `δ`, adding some
`range (B s)` multiplies the missing dimension by at most `1 - (1 - η) * dim V / dim W`. -/
lemma IsCenteredSpread.exists_codim_le {B : Θ → V →ₗ[ℂ] W} {ε η δ : ℝ}
    (h_spread : IsCenteredSpread B ε) (hε0 : 0 ≤ ε)
    (hη0 : 0 < η) (hη1 : η < 1) (h_thresh : 6 * ε ≤ η ^ 2 * δ)
    (F : Submodule ℂ W) (hW : 0 < finrank ℂ W)
    (hF : δ * finrank ℂ W < (finrank ℂ W - finrank ℂ F : ℝ)) :
    ∃ s : Θ, (finrank ℂ W - finrank ℂ ↥(F ⊔ LinearMap.range (B s)) : ℝ) ≤
      (1 - (1 - η) * finrank ℂ V / finrank ℂ W) * (finrank ℂ W - finrank ℂ F) := by
  obtain ⟨s, hs⟩ := h_spread F
  refine ⟨s, ?_⟩
  have hW' : (0 : ℝ) < finrank ℂ W := by exact_mod_cast hW
  set α : ℝ := finrank ℂ F / finrank ℂ W
  have hα : (finrank ℂ F : ℝ) = α * finrank ℂ W := (div_mul_cancel₀ _ hW'.ne').symm
  have hα0 : 0 ≤ α := by positivity
  have hα_le : α ≤ 1 := (div_le_one hW').2 (by exact_mod_cast F.finrank_le)
  have h_share : δ < 1 - α := lt_of_mul_lt_mul_right (by linarith) hW'.le
  have h_rem_pos : 0 < 1 - α := by
    have hδ0 : 0 ≤ δ := by
      have : 0 ≤ η ^ 2 * δ := by linarith
      exact nonneg_of_mul_nonneg_right this (sq_pos_of_pos hη0)
    linarith
  have h_eps_le : 6 * ε ≤ η ^ 2 * (1 - α) := by
    nlinarith [sq_nonneg η]
  -- Bound `√(3 ε α (1 - α)) ≤ (3 / 4) * η * (1 - α)` (since `1 / √2 < 3 / 4`, i.e., `1/2 < 9/16`)
  have h_sqrt_le : Real.sqrt (3 * ε * α * (1 - α)) ≤ (3 / 4) * η * (1 - α) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    have h1 : 3 * ε * α * (1 - α) ≤ 3 * ε * (1 - α) := by
      have : 0 ≤ 3 * ε * (1 - α) := by positivity
      nlinarith
    have h2 : 3 * ε * (1 - α) ≤ (1 / 2) * η ^ 2 * (1 - α) ^ 2 := by nlinarith
    have h3 : (1 / 2) * η ^ 2 * (1 - α) ^ 2 ≤ ((3 / 4) * η * (1 - α)) ^ 2 := by
      nlinarith [sq_nonneg (η * (1 - α))]
    linarith
  -- Bound `(1 + α / 2) * ε ≤ (1 / 4) * η * (1 - α)` (since `3/2 * 1/6 = 1/4` and `η² ≤ η`)
  have h_lin_le : (1 + α / 2) * ε ≤ (1 / 4) * η * (1 - α) := by
    have h1 : (1 + α / 2) * ε ≤ (3 / 2) * ε := by nlinarith
    have h2 : (3 / 2) * ε ≤ (1 / 4) * η ^ 2 * (1 - α) := by linarith
    have h3 : η ^ 2 ≤ η := by nlinarith
    have h4 : (1 / 4) * η ^ 2 * (1 - α) ≤ (1 / 4) * η * (1 - α) := by nlinarith
    linarith
  have h_comb : α + Real.sqrt (3 * ε * α * (1 - α)) + (1 + α / 2) * ε ≤
      1 - (1 - η) * (1 - α) := by linarith
  have h_added : (finrank ℂ ↥(F ⊔ LinearMap.range (B s)) : ℝ) + finrank ℂ (F.comap (B s)) =
      finrank ℂ F + finrank ℂ V := by exact_mod_cast finrank_sup_range_add_finrank_comap (B s) F
  have h_gain : (finrank ℂ (F.comap (B s)) : ℝ) ≤ (1 - (1 - η) * (1 - α)) * finrank ℂ V :=
    hs.trans (mul_le_mul_of_nonneg_right h_comb (Nat.cast_nonneg _))
  have h_factor : (1 - (1 - η) * finrank ℂ V / finrank ℂ W) * (finrank ℂ W - finrank ℂ F : ℝ) =
      finrank ℂ W - finrank ℂ F - (1 - η) * (1 - α) * finrank ℂ V := by
    rw [hα]
    field_simp [hW'.ne']
  rw [h_factor]
  linarith

end GreedyCovering

/-! ### Part 4: `SPADES-HS` Part 4 (`Obs-SPADES-2`) — Exact Target-Compression Sharpness Floor -/


end CenteredVariance

end HilbertSchmidtCore

end Portfolio.SPADESHS

end
