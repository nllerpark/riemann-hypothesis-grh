/-
Copyright (c) 2026 Park Junhu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Park Junhu
-/
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Algebra.Polynomial

/-!
# Analytical HODGEHEG Schur-Complement Unified Determinant Engine (`H-A3`)

This module implements the Analytical HODGEHEG Schur-complement Loewner determinant theorem
(`H-A3`) directly from Mathlib, unifying **both**:
1. **Fischer's block determinant inequality** (`schur_fischer_det_le`):
   for any positive semidefinite `M = fromBlocks A B Bᴴ D`, `‖det M‖ ≤ ‖det A‖ * ‖det D‖`, and
2. **Off-diagonal / exterior Cauchy–Schwarz determinant inequality**
   (`schur_conjugate_gram_det_sq_le`):
   for any square-blocked positive semidefinite `M = fromBlocks A B Bᴴ D`,
   `‖det B‖ ^ 2 ≤ ‖det A‖ * ‖det D‖`.

Both follow simultaneously from the single Hermitian Schur-complement identity on the
perturbed positive-definite matrix `M_ε = M + ε • 1 > 0`:
`D_ε = S_ε + Bᴴ * A_ε⁻¹ * B` (`S_ε > 0`, `Bᴴ * A_ε⁻¹ * B ≥ 0`),
giving the dual Loewner inequalities `0 ≤ S_ε ≤ D_ε` and `0 ≤ Bᴴ * A_ε⁻¹ * B ≤ D_ε`,
followed by Loewner monotonicity of `‖det ·‖` and the limit `ε → 0⁺`.
-/

noncomputable section

namespace UnifiedHodgeheg.SchurGramDeterminant

open Matrix ComplexOrder Filter Topology Finset

/-! ### Step 1: Loewner monotonicity of `‖det ·‖` on PSD matrices -/

/-- If `X` is positive semidefinite, `Y` is positive definite, and `Y - X` is positive semidefinite,
then `‖X.det‖ ≤ ‖Y.det‖`. -/
theorem posSemidef_norm_det_le_of_le_posDef {n : Type*} [Fintype n] [DecidableEq n]
    {X Y : Matrix n n ℂ} (hX : X.PosSemidef) (hY : Y.PosDef) (hSub : (Y - X).PosSemidef) :
    ‖X.det‖ ≤ ‖Y.det‖ := by
  -- Construct the Hermitian inverse square root `R = U * diag(λ_i^{-1/2}) * Uᴴ` of `Y`.
  let U : Matrix n n ℂ := (hY.isHermitian.eigenvectorUnitary : Matrix n n ℂ)
  let ev : n → ℝ := hY.isHermitian.eigenvalues
  have hev_pos : ∀ i : n, 0 < ev i := hY.eigenvalues_pos
  let d : n → ℂ := fun i ↦ (((Real.sqrt (ev i))⁻¹ : ℝ) : ℂ)
  let R : Matrix n n ℂ := U * diagonal d * star U
  have hU_mul_star : U * star U = 1 :=
    Unitary.coe_mul_star_self hY.isHermitian.eigenvectorUnitary
  have hstar_mul_U : star U * U = 1 :=
    Unitary.coe_star_mul_self hY.isHermitian.eigenvectorUnitary
  have hR_herm : Rᴴ = R := by
    have hd : star d = d := by
      ext i
      simp [d]
    simp only [R, Matrix.star_eq_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose,
      diagonal_conjTranspose, hd, Matrix.mul_assoc]
  have hY_spec : Y = U * diagonal (fun i ↦ (ev i : ℂ)) * star U := by
    simpa [U, ev, Unitary.conjStarAlgAut_apply, Function.comp_def] using
      hY.isHermitian.spectral_theorem
  have hRYR : R * Y * R = 1 := by
    have hdiag : diagonal d * diagonal (fun i ↦ (ev i : ℂ)) * diagonal d = (1 : Matrix n n ℂ) := by
      rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
      ext i j
      by_cases hij : i = j
      · subst hij
        have hpos : 0 < ev i := hev_pos i
        have hsqrt_ne : Real.sqrt (ev i) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
        have hreal : (Real.sqrt (ev i))⁻¹ * ev i * (Real.sqrt (ev i))⁻¹ = 1 := by
          field_simp [hsqrt_ne]
          exact (Real.sq_sqrt hpos.le).symm
        simp only [diagonal_apply_eq, one_apply_eq, d]
        norm_cast
      · simp [diagonal_apply_ne _ hij, one_apply_ne hij]
    calc
      R * Y * R = U * diagonal d * (star U * U) * diagonal (fun i ↦ (ev i : ℂ)) *
          (star U * U) * diagonal d * star U := by
        rw [hY_spec]
        simp only [R, Matrix.mul_assoc]
      _ = U * (diagonal d * diagonal (fun i ↦ (ev i : ℂ)) * diagonal d) * star U := by
        rw [hstar_mul_U]
        simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = 1 := by rw [hdiag, Matrix.mul_one, hU_mul_star]
  -- Conjugate `X` and `Y - X` by `R`: `W = R X R` satisfies `0 ≤ W` and `0 ≤ 1 - W`.
  let W : Matrix n n ℂ := R * X * R
  have hW : W.PosSemidef := by
    have : W = Rᴴ * X * R := by rw [hR_herm]
    rw [this]
    exact hX.conjTranspose_mul_mul_same R
  have h1W : (1 - W).PosSemidef := by
    have h_eq : (1 : Matrix n n ℂ) - W = Rᴴ * (Y - X) * R := by
      rw [hR_herm, Matrix.mul_sub, Matrix.sub_mul, hRYR]
    rw [h_eq]
    exact hSub.conjTranspose_mul_mul_same R
  -- Every eigenvalue `μ_i` of `W` satisfies `0 ≤ μ_i ≤ 1`, hence `‖det W‖ ≤ 1`.
  let μ : n → ℝ := hW.isHermitian.eigenvalues
  have hμ_nonneg : ∀ i : n, 0 ≤ μ i := hW.eigenvalues_nonneg
  have hμ_le_one : ∀ i : n, μ i ≤ 1 := by
    intro i
    let v : n → ℂ := ⇑(hW.isHermitian.eigenvectorBasis i)
    have hv_norm : star v ⬝ᵥ v = 1 := by
      have h1 := hW.isHermitian.eigenvectorBasis.orthonormal.1 i
      have hinner : inner ℂ (hW.isHermitian.eigenvectorBasis i) (hW.isHermitian.eigenvectorBasis i) =
          (1 : ℂ) := by
        rw [inner_self_eq_norm_sq_to_K, h1]
        simp
      rw [EuclideanSpace.inner_eq_star_dotProduct] at hinner
      have hcomm : star v ⬝ᵥ v = v ⬝ᵥ star v := dotProduct_comm _ _
      rw [hcomm]
      exact hinner
    have hWv : W *ᵥ v = (μ i : ℂ) • v := hW.isHermitian.mulVec_eigenvectorBasis i
    have h_nonneg : 0 ≤ star v ⬝ᵥ (1 - W) *ᵥ v := h1W.dotProduct_mulVec_nonneg v
    have h_eval : star v ⬝ᵥ (1 - W) *ᵥ v = ((1 - μ i : ℝ) : ℂ) := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, hWv, dotProduct_smul, hv_norm,
        smul_eq_mul, mul_one]
      push_cast
      rfl
    rw [h_eval] at h_nonneg
    have hre : 0 ≤ 1 - μ i := by
      have := (Complex.nonneg_iff.mp h_nonneg).1
      simpa using this
    linarith
  have hW_det : ‖W.det‖ ≤ 1 := by
    rw [hW.isHermitian.det_eq_prod_eigenvalues, norm_prod]
    calc
      ∏ i : n, ‖(μ i : ℂ)‖ = ∏ i : n, μ i := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [Complex.norm_real, Real.norm_of_nonneg (hμ_nonneg i)]
      _ ≤ 1 := by
        have h_ind : ∀ s : Finset n, ∏ i ∈ s, μ i ≤ 1 := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            rw [Finset.prod_insert ha]
            have h0 : 0 ≤ ∏ i ∈ s, μ i := Finset.prod_nonneg fun i _ ↦ hμ_nonneg i
            calc
              μ a * ∏ i ∈ s, μ i ≤ 1 * 1 :=
                mul_le_mul (hμ_le_one a) ih h0 zero_le_one
              _ = 1 := one_mul 1
        exact h_ind Finset.univ
  -- Recover `‖X.det‖ = ‖W.det‖ * ‖Y.det‖ ≤ ‖Y.det‖`.
  have hdet_RYR : ‖R.det‖ * ‖Y.det‖ * ‖R.det‖ = 1 := by
    have := congrArg (fun M : Matrix n n ℂ ↦ ‖M.det‖) hRYR
    simpa [det_mul, norm_mul] using this
  have hdet_W : ‖W.det‖ = ‖R.det‖ * ‖X.det‖ * ‖R.det‖ := by
    simp [W, det_mul]
  calc
    ‖X.det‖ = ‖X.det‖ * (‖R.det‖ * ‖Y.det‖ * ‖R.det‖) := by rw [hdet_RYR, mul_one]
    _ = (‖R.det‖ * ‖X.det‖ * ‖R.det‖) * ‖Y.det‖ := by ring
    _ = ‖W.det‖ * ‖Y.det‖ := by rw [hdet_W]
    _ ≤ 1 * ‖Y.det‖ := mul_le_mul_of_nonneg_right hW_det (norm_nonneg _)
    _ = ‖Y.det‖ := one_mul _

/-! ### Step 2: Analytical HODGEHEG Schur-Complement Factorization & Dual Loewner Pair (`H-A3`) -/

/-- For a positive-definite block matrix `M : Matrix (m ⊕ n) (m ⊕ n) ℂ`, its Schur complement
`S = D - Bᴴ * A⁻¹ * B` gives the block diagonalization `L * M * Lᴴ = fromBlocks A 0 0 S`,
with `det M = det A * det S`, `S.PosDef`, `(Bᴴ * A⁻¹ * B).PosSemidef`, and the dual Loewner
bounds `(D - S).PosSemidef` and `(D - Bᴴ * A⁻¹ * B).PosSemidef`. -/
theorem posDef_schur_loewner_pair {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {M : Matrix (m ⊕ n) (m ⊕ n) ℂ} (hM : M.PosDef) :
    let A := M.toBlocks₁₁
    let B := M.toBlocks₁₂
    let D := M.toBlocks₂₂
    let S := D - Bᴴ * A⁻¹ * B
    A.PosDef ∧ D.PosDef ∧ S.PosDef ∧ (Bᴴ * A⁻¹ * B).PosSemidef ∧
    M.det = A.det * S.det ∧ (D - S).PosSemidef ∧ (D - Bᴴ * A⁻¹ * B).PosSemidef := by
  intro A B D S
  have hA : A.PosDef := hM.submatrix Sum.inl_injective
  have hD : D.PosDef := hM.submatrix Sum.inr_injective
  have hBA : M.toBlocks₂₁ = Bᴴ := by
    ext i j
    simpa [B, toBlocks₂₁, toBlocks₁₂, conjTranspose_apply] using
      (congrFun (congrFun hM.isHermitian.eq (Sum.inr i)) (Sum.inl j)).symm
  have hA_det_ne : A.det ≠ 0 := hA.det_pos.ne'
  have hA_unit : IsUnit A.det := isUnit_iff_ne_zero.mpr hA_det_ne
  have hA_mul_inv : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hA_unit
  have hA_inv_mul : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hA_unit
  have hAinv_herm : (A⁻¹)ᴴ = A⁻¹ := by
    rw [conjTranspose_nonsing_inv, hA.isHermitian.eq]
  have hAinv_posDef : A⁻¹.PosDef := by
    have h_eq : A⁻¹ = (A⁻¹)ᴴ * A * A⁻¹ := by
      rw [hAinv_herm, Matrix.mul_assoc, hA_mul_inv, Matrix.mul_one]
    rw [h_eq]
    have h_inj : Function.Injective A⁻¹.mulVec := by
      intro x y hxy
      have := congrArg A.mulVec hxy
      simpa [Matrix.mulVec_mulVec, hA_mul_inv] using this
    exact hA.conjTranspose_mul_mul_same h_inj
  -- Block elimination matrix `L = fromBlocks 1 0 (-Bᴴ * A⁻¹) 1`.
  let L : Matrix (m ⊕ n) (m ⊕ n) ℂ := fromBlocks 1 0 (-(Bᴴ * A⁻¹)) 1
  have hL_conj : Lᴴ = fromBlocks 1 (-(A⁻¹ * B)) 0 1 := by
    simp only [L, fromBlocks_conjTranspose, conjTranspose_one, conjTranspose_zero,
      conjTranspose_neg, conjTranspose_mul, hAinv_herm, conjTranspose_conjTranspose]
  have hM_blocks : M = fromBlocks A B Bᴴ D := by
    conv_lhs => rw [← fromBlocks_toBlocks M]
    rw [hBA]
  have hLM : L * M = fromBlocks A B 0 S := by
    rw [hM_blocks]
    simp only [L, fromBlocks_multiply, Matrix.one_mul, Matrix.zero_mul, add_zero]
    congr 1
    · rw [Matrix.neg_mul, Matrix.mul_assoc, hA_inv_mul, Matrix.mul_one, neg_add_cancel]
    · rw [Matrix.neg_mul]
      simp only [S, sub_eq_add_neg, add_comm]
  have hLML : L * M * Lᴴ = fromBlocks A 0 0 S := by
    rw [hLM, hL_conj]
    simp only [fromBlocks_multiply, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero,
      zero_add]
    congr 1
    rw [Matrix.mul_neg, ← Matrix.mul_assoc, hA_mul_inv, Matrix.one_mul, neg_add_cancel]
  have hL_det : L.det = 1 := by
    simp [L]
  have hL_inj : Function.Injective Lᴴ.mulVec := by
    have hdet : Lᴴ.det ≠ 0 := by simp [det_conjTranspose, hL_det]
    exact fun x y hxy ↦ mulVec_injective_of_det_ne_zero hdet hxy
  have hDiag_posDef : (fromBlocks A 0 0 S).PosDef := by
    rw [← hLML]
    have h_eq : L * M * Lᴴ = (Lᴴ)ᴴ * M * Lᴴ := by rw [conjTranspose_conjTranspose]
    rw [h_eq]
    exact hM.conjTranspose_mul_mul_same hL_inj
  have hS_posDef : S.PosDef := hDiag_posDef.submatrix Sum.inr_injective
  have hB_psd : (Bᴴ * A⁻¹ * B).PosSemidef := hAinv_posDef.posSemidef.conjTranspose_mul_mul_same B
  have hdet_eq : M.det = A.det * S.det := by
    have h1 := congrArg Matrix.det hLML
    simp only [det_mul, hL_det, det_conjTranspose, star_one, one_mul, mul_one,
      det_fromBlocks_zero₁₂] at h1
    exact h1
  have hD_sub_S : (D - S).PosSemidef := by
    have : D - S = Bᴴ * A⁻¹ * B := by simp [S]
    rw [this]
    exact hB_psd
  have hD_sub_B : (D - Bᴴ * A⁻¹ * B).PosSemidef := hS_posDef.posSemidef
  exact ⟨hA, hD, hS_posDef, hB_psd, hdet_eq, hD_sub_S, hD_sub_B⟩

/-! ### Step 3: Unified Positive-Definite Pair Bound -/

/-- From `posDef_schur_loewner_pair`, a positive-definite block matrix satisfies Fischer's bound
`‖M.det‖ ≤ ‖A.det‖ * ‖D.det‖`. -/
theorem posDef_schur_fischer_det_le {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {M : Matrix (m ⊕ n) (m ⊕ n) ℂ} (hM : M.PosDef) :
    ‖M.det‖ ≤ ‖M.toBlocks₁₁.det‖ * ‖M.toBlocks₂₂.det‖ := by
  obtain ⟨_, hD, hS, _, hdet, hD_sub_S, _⟩ := posDef_schur_loewner_pair hM
  have hS_le : ‖(M.toBlocks₂₂ - M.toBlocks₁₂ᴴ * M.toBlocks₁₁⁻¹ * M.toBlocks₁₂).det‖ ≤
      ‖M.toBlocks₂₂.det‖ :=
    posSemidef_norm_det_le_of_le_posDef hS.posSemidef hD hD_sub_S
  rw [hdet, norm_mul]
  exact mul_le_mul_of_nonneg_left hS_le (norm_nonneg _)

/-- From the same `posDef_schur_loewner_pair`, a square-blocked positive-definite matrix satisfies
the off-diagonal determinant bound `‖B.det‖ ^ 2 ≤ ‖A.det‖ * ‖D.det‖`. -/
theorem posDef_schur_offdiag_det_sq_le {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix (n ⊕ n) (n ⊕ n) ℂ} (hM : M.PosDef) :
    ‖M.toBlocks₁₂.det‖ ^ 2 ≤ ‖M.toBlocks₁₁.det‖ * ‖M.toBlocks₂₂.det‖ := by
  obtain ⟨hA, hD, _, hB_psd, _, _, hD_sub_B⟩ := posDef_schur_loewner_pair hM
  set A := M.toBlocks₁₁
  set B := M.toBlocks₁₂
  set D := M.toBlocks₂₂
  have hB_le : ‖(Bᴴ * A⁻¹ * B).det‖ ≤ ‖D.det‖ :=
    posSemidef_norm_det_le_of_le_posDef hB_psd hD hD_sub_B
  have hA_det_ne : A.det ≠ 0 := hA.det_pos.ne'
  have hA_norm_pos : 0 < ‖A.det‖ := norm_pos_iff.mpr hA_det_ne
  have hB_det : ‖(Bᴴ * A⁻¹ * B).det‖ = ‖B.det‖ ^ 2 * ‖A.det‖⁻¹ := by
    rw [det_mul, det_mul, det_conjTranspose, det_nonsing_inv, norm_mul, norm_mul,
      norm_star, Ring.inverse_eq_inv', norm_inv]
    ring
  rw [hB_det] at hB_le
  calc
    ‖B.det‖ ^ 2 = (‖B.det‖ ^ 2 * ‖A.det‖⁻¹) * ‖A.det‖ := by
      rw [mul_assoc, inv_mul_cancel₀ hA_norm_pos.ne', mul_one]
    _ ≤ ‖D.det‖ * ‖A.det‖ := mul_le_mul_of_nonneg_right hB_le hA_norm_pos.le
    _ = ‖A.det‖ * ‖D.det‖ := mul_comm _ _

/-! ### Step 4: Extension to Positive Semidefinite Matrices via `ε → 0⁺` -/

private lemma posDef_add_smul_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M.PosSemidef) {ε : ℝ} (hε : 0 < ε) :
    (M + (ε : ℂ) • (1 : Matrix ι ι ℂ)).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · exact hM.isHermitian.add (by
      rw [Matrix.IsHermitian, conjTranspose_smul, conjTranspose_one]
      simp)
  · rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
      smul_eq_mul]
    have hM_nonneg : 0 ≤ star x ⬝ᵥ M *ᵥ x := hM.dotProduct_mulVec_nonneg x
    have hxx_pos : 0 < (star x ⬝ᵥ x).re := by
      rw [dotProduct, Complex.re_sum]
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
      have hpos : 0 < (star x i₀ * x i₀).re := by
        have : (star x i₀ * x i₀).re = Complex.normSq (x i₀) := by
          simpa [Pi.star_apply, mul_comm] using congrArg Complex.re (Complex.mul_conj (x i₀))
        rw [this]
        exact Complex.normSq_pos.mpr hi₀
      refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, hpos⟩
      have : (star x i * x i).re = Complex.normSq (x i) := by
        simpa [Pi.star_apply, mul_comm] using congrArg Complex.re (Complex.mul_conj (x i))
      rw [this]
      exact Complex.normSq_nonneg _
    have hxx_im : (star x ⬝ᵥ x).im = 0 := by
      rw [dotProduct, Complex.im_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      simp [Pi.star_apply, mul_comm]
    have hεx_pos : 0 < (ε : ℂ) * (star x ⬝ᵥ x) := by
      rw [Complex.pos_iff]
      refine ⟨?_, ?_⟩
      · simp [Complex.mul_re, mul_pos hε hxx_pos]
      · simp [Complex.mul_im, hxx_im]
    exact add_pos_of_nonneg_of_pos hM_nonneg hεx_pos

private lemma continuous_norm_det_add_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) :
    Continuous (fun ε : ℝ ↦ ‖(M + (ε : ℂ) • (1 : Matrix ι ι ℂ)).det‖) := by
  have h1 : Continuous (fun ε : ℝ ↦ M + (ε : ℂ) • (1 : Matrix ι ι ℂ)) :=
    continuous_const.add (Complex.continuous_ofReal.smul continuous_const)
  exact h1.matrix_det.norm

/-- **Analytical HODGEHEG Schur-Complement Fischer Inequality**:
For any positive semidefinite complex block matrix `z`, `‖det z‖ ≤ ‖det z₁₁‖ * ‖det z₂₂‖`. -/
theorem schur_fischer_det_le {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {z : Matrix (m ⊕ n) (m ⊕ n) ℂ} (hz : z.PosSemidef) :
    ‖z.det‖ ≤ ‖z.toBlocks₁₁.det‖ * ‖z.toBlocks₂₂.det‖ := by
  let f : ℝ → ℝ := fun ε ↦ ‖(z + (ε : ℂ) • 1).det‖
  let g : ℝ → ℝ := fun ε ↦ ‖(z.toBlocks₁₁ + (ε : ℂ) • 1).det‖ * ‖(z.toBlocks₂₂ + (ε : ℂ) • 1).det‖
  have hf : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 ‖z.det‖) := by
    have h := ((continuous_norm_det_add_smul z).tendsto (0 : ℝ)).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa [f] using h
  have hg : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 (‖z.toBlocks₁₁.det‖ * ‖z.toBlocks₂₂.det‖)) := by
    have h1 := ((continuous_norm_det_add_smul z.toBlocks₁₁).tendsto (0 : ℝ)).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    have h2 := ((continuous_norm_det_add_smul z.toBlocks₂₂).tendsto (0 : ℝ)).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa [g] using h1.mul h2
  have hfg : ∀ᶠ ε in 𝓝[>] (0 : ℝ), f ε ≤ g ε := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hpos : (z + (ε : ℂ) • 1).PosDef := posDef_add_smul_one hz hε
    have h11 : (z + (ε : ℂ) • 1).toBlocks₁₁ = z.toBlocks₁₁ + (ε : ℂ) • 1 := by
      ext i j; simp [toBlocks₁₁, one_apply]
    have h22 : (z + (ε : ℂ) • 1).toBlocks₂₂ = z.toBlocks₂₂ + (ε : ℂ) • 1 := by
      ext i j; simp [toBlocks₂₂, one_apply]
    have h := posDef_schur_fischer_det_le hpos
    rw [h11, h22] at h
    exact h
  exact le_of_tendsto_of_tendsto hf hg hfg

/-- **Analytical HODGEHEG Schur-Complement Off-Diagonal / Conjugate-Gram Determinant Inequality**:
For any square-blocked positive semidefinite complex matrix `z`,
`‖det z₁₂‖ ^ 2 ≤ ‖det z₁₁‖ * ‖det z₂₂‖`. -/
theorem schur_conjugate_gram_det_sq_le {n : Type*} [Fintype n] [DecidableEq n]
    {z : Matrix (n ⊕ n) (n ⊕ n) ℂ} (hz : z.PosSemidef) :
    ‖z.toBlocks₁₂.det‖ ^ 2 ≤ ‖z.toBlocks₁₁.det‖ * ‖z.toBlocks₂₂.det‖ := by
  let g : ℝ → ℝ := fun ε ↦ ‖(z.toBlocks₁₁ + (ε : ℂ) • 1).det‖ * ‖(z.toBlocks₂₂ + (ε : ℂ) • 1).det‖
  have hg : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 (‖z.toBlocks₁₁.det‖ * ‖z.toBlocks₂₂.det‖)) := by
    have h1 := ((continuous_norm_det_add_smul z.toBlocks₁₁).tendsto (0 : ℝ)).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    have h2 := ((continuous_norm_det_add_smul z.toBlocks₂₂).tendsto (0 : ℝ)).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa [g] using h1.mul h2
  have hle : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ‖z.toBlocks₁₂.det‖ ^ 2 ≤ g ε := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hpos : (z + (ε : ℂ) • 1).PosDef := posDef_add_smul_one hz hε
    have h11 : (z + (ε : ℂ) • 1).toBlocks₁₁ = z.toBlocks₁₁ + (ε : ℂ) • 1 := by
      ext i j; simp [toBlocks₁₁, one_apply]
    have h12 : (z + (ε : ℂ) • 1).toBlocks₁₂ = z.toBlocks₁₂ := by
      ext i j; simp [toBlocks₁₂, one_apply]
    have h22 : (z + (ε : ℂ) • 1).toBlocks₂₂ = z.toBlocks₂₂ + (ε : ℂ) • 1 := by
      ext i j; simp [toBlocks₂₂, one_apply]
    have h := posDef_schur_offdiag_det_sq_le hpos
    rw [h11, h12, h22] at h
    exact h
  exact ge_of_tendsto hg hle

end UnifiedHodgeheg.SchurGramDeterminant
