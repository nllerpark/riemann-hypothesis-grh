-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
/-
Adapted material and project-specific additions.
Upstream proof: Levent Alpöge. Readable edition: Copyright 2026 Anthropic, PBC.
Modifications and original contributions: Copyright (c) 2026 Park Junhu.
SPDX-License-Identifier: Apache-2.0
Source details and retained third-party credits: FILE_PROVENANCE_MANIFEST.tsv and ATTRIBUTION.md.
-/
import OrbitalMasses.Arithmetic.WeightedPrimeReciprocal
import Lib.ClassField.HeckeL.EulerProduct

/-! Independent sharpened Euler-product bound. Group primes by the rational
prime below them and use the newly proved reciprocal-square bound 1/2.
No source numerical Euler-product or ideal-zeta bound is invoked. -/
noncomputable section
open NumberField IsDedekindDomain.HeightOneSpectrum Filter Topology Complex Finset Ideal Module
  ContinuousAt Set Real
namespace New
variable {K : Type*} [Field K] [NumberField K]

lemma a32_sum_inv_minFac_sq_le_half_degree (u : Finset (FinPlace K)) :
    ∑v∈u,(v.q.minFac^2:ℝ)⁻¹ ≤ (finrank ℚ K:ℝ)/2 := by
  classical
  have h_minFac (v : FinPlace K) : v.q.minFac=absNorm (v.asIdeal.under ℤ) := by
    simp [←(v.asIdeal.under ℤ).absNorm_pow_inertiaDeg v.asIdeal,
      (Nat.absNorm_under_prime _).pow_minFac (inertiaDeg_pos ..).ne']
  have h_group (v : FinPlace K) : #{w∈u | w.q.minFac=v.q.minFac}≤finrank ℚ K := by
    grw [←ncard_primesOver_le_finrank (v.asIdeal.under ℤ),←Set.ncard_coe_finset]
    refine Set.ncard_le_ncard_of_injOn _ (fun w hw=>⟨w.isPrime,⟨ext ?_⟩⟩)
      asIdeal_injective.injOn (IsDedekindDomain.primesOver_finite ..)
    simp_all [Int.cast_mem_ideal_iff]
  have hprime := A32.PrimeReciprocal.prime_sum_le_half
    (u.image fun v:FinPlace K=>v.q.minFac) (by
      intro p hp
      obtain ⟨v,_,rfl⟩ := mem_image.mp hp
      exact Nat.minFac_prime v.one_lt_q.ne')
  calc
    _ = ∑p∈u.image (fun v:FinPlace K=>v.q.minFac),
      #{w∈u | w.q.minFac=p} • (p^2:ℝ)⁻¹ := sum_comp (fun p:ℕ=>(p^2:ℝ)⁻¹) _
    _ ≤ ∑p∈u.image (fun v:FinPlace K=>v.q.minFac),
      finrank ℚ K • (p^2:ℝ)⁻¹ := sum_le_sum (forall_mem_image.mpr fun v _=>
        nsmul_le_nsmul_left (by positivity) (h_group v))
    _ = (finrank ℚ K:ℝ)*∑p∈u.image (fun v:FinPlace K=>v.q.minFac),(p^2:ℝ)⁻¹ := by
      simp only [nsmul_eq_mul,Finset.mul_sum]
    _ ≤ (finrank ℚ K:ℝ)*(1/2) := mul_le_mul_of_nonneg_left hprime (by positivity)
    _ = _ := by ring

lemma a32_eulerProd_ne_zero_and_abs_log_norm_le
    {a : FinPlace K → ℂ} (ha : ∀ v, ‖a v‖ ≤ 1) {σ s : ℝ} (hσ : 2≤σ) (hs : σ ≤ s) :
    eulerProd a s≠0 ∧ |Real.log ‖eulerProd a s‖|≤finrank ℚ K*2^(2-σ) := by
  have hs_one : 1<s := by linarith
  have h_summable := summable_log_one_add_neg_mul_cpow_of_norm_le_one ha hs_one
  have h_term (v : FinPlace K) :
      ‖log (1+ -(a v*v.q^(-s:ℂ)))‖≤2*2^(2-σ)*(v.q.minFac^2:ℝ)⁻¹ := by
    have hq : (2:ℝ)≤v.q := mod_cast v.one_lt_q
    have hp : 0<v.q.minFac := v.q.minFac_pos
    calc
      _ ≤ 2*(v.q:ℝ)^(-σ) :=
        norm_log_one_add_neg_mul_cpow_le_of_norm_le_one ha (by linarith) hs v
      _ = 2*v.q^(2-σ)*(v.q^2:ℝ)⁻¹ := by simp [rpow_sub,v.q_bounds,field,rpow_neg]
      _ ≤ _ := by
        grw [rpow_le_rpow_of_nonpos two_pos hq (sub_nonpos.mpr hσ),Nat.minFac_le v.one_lt_q.le]
  have h_sum : ‖∑'v,log (1+ -(a v*v.q^(-s:ℂ)))‖≤finrank ℚ K*2^(2-σ) := by
    refine le_of_tendsto' h_summable.hasSum.norm fun u=>?_
    calc
      _ ≤ ∑v∈u,‖log (1+ -(a v*v.q^(-s:ℂ)))‖ := norm_sum_le _ _
      _ ≤ ∑v∈u,2*2^(2-σ)*(v.q.minFac^2:ℝ)⁻¹ := sum_le_sum fun v _=>h_term v
      _ = 2*2^(2-σ)*∑v∈u,(v.q.minFac^2:ℝ)⁻¹ := (Finset.mul_sum ..).symm
      _ ≤ 2*2^(2-σ)*((finrank ℚ K:ℝ)/2) :=
        mul_le_mul_of_nonneg_left (a32_sum_inv_minFac_sq_le_half_degree u) (by positivity)
      _ = _ := by ring
  rw [eulerProd_eq_exp_neg_tsum_log_of_norm_le_one ha hs_one]
  refine ⟨exp_ne_zero _,?_⟩
  set z : ℂ := ∑'v:FinPlace K,Complex.log (1+ -(a v*v.q^(-s:ℂ)))
  calc
    |Real.log ‖exp (-z)‖| = |z.re| := by rw [norm_exp,Real.log_exp,neg_re,abs_neg]
    _ ≤ ‖z‖ := abs_re_le_norm z
    _ ≤ _ := h_sum

end New
