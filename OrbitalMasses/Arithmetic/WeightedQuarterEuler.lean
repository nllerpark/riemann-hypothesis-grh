-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
/-
Adapted material and project-specific additions.
Upstream proof: Levent Alpöge. Readable edition: Copyright 2026 Anthropic, PBC.
Modifications and original contributions: Copyright (c) 2026 Park Junhu.
SPDX-License-Identifier: Apache-2.0
Source details and retained third-party credits: FILE_PROVENANCE_MANIFEST.tsv and ATTRIBUTION.md.
-/
import OrbitalMasses.Arithmetic.WeightedEulerNearOne

/-! A sharper local logarithm bound at |z|<=1/4 retains the quadratic Taylor
remainder. This lowers the degree-uniform ideal-zeta exponent by another one. -/
noncomputable section
open NumberField IsDedekindDomain.HeightOneSpectrum Filter Topology Complex Finset Ideal Module
  ContinuousAt Set Real
namespace A32.QuarterEuler
lemma norm_log_one_add_le_seven_sixths {z : ℂ} (hz : ‖z‖≤1/4) :
    ‖Complex.log (1+z)‖≤(7/6:ℝ)*‖z‖ := by
  have hnorm := norm_nonneg z
  have hden : 0<1-‖z‖ := by linarith
  have hinv : (1-‖z‖)⁻¹≤(4/3:ℝ) := by
    rw [inv_eq_one_div,div_le_iff₀ hden]
    linarith
  have hsq : ‖z‖^2≤‖z‖/4 := by nlinarith
  calc
    _ ≤ ‖z‖^2*(1-‖z‖)⁻¹/2+‖z‖ := norm_log_one_add_le (by linarith)
    _ ≤ (‖z‖/4)*(4/3)/2+‖z‖ := by gcongr
    _ = _ := by ring
end A32.QuarterEuler
namespace New
variable {K : Type*} [Field K] [NumberField K]
lemma a32_log_euler_factor_le_seven_sixths {a : FinPlace K→ℂ}
    (ha : ∀v,‖a v‖≤1) {σ s : ℝ} (hσ : 2≤σ) (hs : σ ≤ s) (v : FinPlace K) :
    ‖Complex.log (1+ -(a v*v.q^(-s:ℂ)))‖≤(7/6:ℝ)*(v.q:ℝ)^(-σ) := by
  have hq : (2:ℝ)≤v.q := mod_cast v.one_lt_q
  have hw : ‖-(a v*v.q^(-s:ℂ))‖≤(v.q:ℝ)^(-σ) := by
    grw [norm_neg,norm_mul_le,ha,one_mul,norm_cpow_le,hs]
    · simp
    · exact mod_cast v.one_lt_q.le
  have hquarter : (v.q:ℝ)^(-σ)≤1/4 := by
    calc
      _ ≤ (2:ℝ)^(-σ) := rpow_le_rpow_of_nonpos two_pos hq (by linarith)
      _ ≤ (2:ℝ)^(-2:ℝ) := rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = _ := by norm_num
  exact (A32.QuarterEuler.norm_log_one_add_le_seven_sixths (hw.trans hquarter)).trans
    (mul_le_mul_of_nonneg_left hw (by norm_num))

lemma a32_eulerProd_abs_log_norm_le_seven_twelfths
    {a : FinPlace K→ℂ} (ha : ∀v,‖a v‖≤1) {σ s : ℝ} (hσ : 2≤σ) (hs : σ ≤ s) :
    |Real.log ‖eulerProd a s‖|≤(7/12:ℝ)*finrank ℚ K*2^(2-σ) := by
  have hs_one : 1<s := by linarith
  have h_summable := summable_log_one_add_neg_mul_cpow_of_norm_le_one ha hs_one
  have h_term (v : FinPlace K) :
      ‖log (1+ -(a v*v.q^(-s:ℂ)))‖≤(7/6:ℝ)*2^(2-σ)*(v.q.minFac^2:ℝ)⁻¹ := by
    have hq : (2:ℝ)≤v.q := mod_cast v.one_lt_q
    have hp : 0<v.q.minFac := v.q.minFac_pos
    calc
      _ ≤ (7/6:ℝ)*(v.q:ℝ)^(-σ) := a32_log_euler_factor_le_seven_sixths ha hσ hs v
      _ = (7/6:ℝ)*v.q^(2-σ)*(v.q^2:ℝ)⁻¹ := by simp [rpow_sub,v.q_bounds,field,rpow_neg]
      _ ≤ _ := by
        grw [rpow_le_rpow_of_nonpos two_pos hq (sub_nonpos.mpr hσ),Nat.minFac_le v.one_lt_q.le]
  have h_sum : ‖∑'v,log (1+ -(a v*v.q^(-s:ℂ)))‖≤(7/12:ℝ)*finrank ℚ K*2^(2-σ) := by
    refine le_of_tendsto' h_summable.hasSum.norm fun u=>?_
    calc
      _ ≤ ∑v∈u,‖log (1+ -(a v*v.q^(-s:ℂ)))‖ := norm_sum_le _ _
      _ ≤ ∑v∈u,(7/6:ℝ)*2^(2-σ)*(v.q.minFac^2:ℝ)⁻¹ := sum_le_sum fun v _=>h_term v
      _ = (7/6:ℝ)*2^(2-σ)*∑v∈u,(v.q.minFac^2:ℝ)⁻¹ := (Finset.mul_sum ..).symm
      _ ≤ (7/6:ℝ)*2^(2-σ)*((finrank ℚ K:ℝ)/2) :=
        mul_le_mul_of_nonneg_left (a32_sum_inv_minFac_sq_le_half_degree u) (by positivity)
      _ = _ := by ring
  rw [eulerProd_eq_exp_neg_tsum_log_of_norm_le_one ha hs_one]
  set z : ℂ := ∑'v:FinPlace K,Complex.log (1+ -(a v*v.q^(-s:ℂ)))
  calc
    |Real.log ‖exp (-z)‖| = |z.re| := by rw [norm_exp,Real.log_exp,neg_re,abs_neg]
    _ ≤ ‖z‖ := abs_re_le_norm z
    _ ≤ _ := h_sum

end New
