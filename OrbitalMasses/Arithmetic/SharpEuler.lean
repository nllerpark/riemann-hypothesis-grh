-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
/-
Adapted material and project-specific additions.
Upstream proof: Levent Alpöge. Readable edition: Copyright 2026 Anthropic, PBC.
Modifications and original contributions: Copyright (c) 2026 Park Junhu.
SPDX-License-Identifier: Apache-2.0
Source details and retained third-party credits: FILE_PROVENANCE_MANIFEST.tsv and ATTRIBUTION.md.
-/
import Lib.SiegelWeil.Mass
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

noncomputable section
open New NumberField IsDedekindDomain.HeightOneSpectrum Finset Filter Topology Ideal Module
open scoped Classical
namespace TrackA42.SharpEuler
private def fac (p s : ℕ) : ℝ := (1-((p:ℝ)^s)⁻¹)⁻¹
private lemma denom {p s : ℕ} (hp : 1<p) (hs : 0<s) : 0 < 1-((p:ℝ)^s)⁻¹ := by
  have a : (1:ℝ)<(p:ℝ)^s := one_lt_pow₀ (by exact_mod_cast hp) hs.ne'
  exact sub_pos.mpr (inv_lt_one_of_one_lt₀ a)
private lemma one_fac {p s : ℕ} (hp : 1<p) (hs : 0<s) : 1 ≤ fac p s := by
  rw [fac,one_le_inv₀ (denom hp hs)]
  have : 0 ≤ ((p:ℝ)^s)⁻¹ := by positivity
  linarith
private lemma absfac {p s : ℕ} (hp : 1<p) (hs : 0<s) :
    ‖(1-(p:ℂ)^(-(s:ℂ)))⁻¹‖ = fac p s := by
  rw [Complex.cpow_neg, Complex.cpow_natCast]
  have eq : (1 - ((p:ℂ)^s)⁻¹) = (((1-((p:ℝ)^s)⁻¹):ℝ):ℂ) := by push_cast; rfl
  rw [eq,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (denom hp hs)]
  rfl
private lemma rat_partial (U : Finset Nat.Primes) : ∏ p ∈ U, fac p 4 ≤ ‖riemannZeta 4‖ := by
  have H := (riemannZeta_eulerProduct_hasProd (s:=(4:ℂ)) (by norm_num)).norm
  apply ge_of_tendsto H
  filter_upwards [eventually_ge_atTop U] with T hT
  simp_rw [show ∀ p : Nat.Primes, ‖(1-(p:ℂ)^(-(4:ℂ)))⁻¹‖ = fac p 4 from
    fun p => absfac (s:=4) p.prop.one_lt (by decide)]
  exact prod_le_prod_of_subset_of_one_le₀ hT (fun p _ => zero_le_one.trans (one_fac p.prop.one_lt (by decide)))
    (fun p _ _ => one_fac p.prop.one_lt (by decide))

private lemma local_factor {p q : ℕ} (hp : 1<p) (hpq : p≤q) (t : ℕ) :
    (fac q (t+4))^(2^t) ≤ fac p 4 := by
  have hq := lt_of_lt_of_le hp hpq
  have qpos : (0:ℝ)<q := by exact_mod_cast (by omega : 0<q)
  have pp : (0:ℝ)<p := by exact_mod_cast (by omega : 0<p)
  have s : (2:ℝ)^t * ((q:ℝ)^(t+4))⁻¹ ≤ ((p:ℝ)^4)⁻¹ := by
    rw [pow_add]
    field_simp
    exact mul_le_mul (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast (by omega : 2≤q)) _) (by gcongr) (by positivity) (by positivity)
  have bs := one_add_mul_le_pow_of_sq_nonneg (a:=-((q:ℝ)^(t+4))⁻¹) (sq_nonneg _) (sq_nonneg _)
    (show 0 ≤ 2 + -((q:ℝ)^(t+4))⁻¹ by linarith [denom hq (by omega : 0<t+4)]) (2^t)
  rw [fac,fac,inv_pow]
  apply inv_anti₀ (denom hp (by decide))
  push_cast at bs
  simp only [←sub_eq_add_neg] at bs
  linarith
variable {E : Type*} [Field E] [NumberField E]
private def below (v : FinPlace E) : Nat.Primes := ⟨v.q.minFac, Nat.minFac_prime v.one_lt_q.ne'⟩
private lemma count (U : Finset (FinPlace E)) (v : FinPlace E) :
    #{w ∈ U | below w = below v} ≤ finrank ℚ E := by
  have idp (w : FinPlace E) : w.q.minFac=absNorm (w.asIdeal.under ℤ) := by
    simp [←(w.asIdeal.under ℤ).absNorm_pow_inertiaDeg w.asIdeal,
      (Nat.absNorm_under_prime _).pow_minFac (inertiaDeg_pos ..).ne']
  grw [←ncard_primesOver_le_finrank (v.asIdeal.under ℤ),←Set.ncard_coe_finset]
  refine Set.ncard_le_ncard_of_injOn _ (fun w hw=>⟨w.isPrime,⟨ext ?_⟩⟩)
    asIdeal_injective.injOn (IsDedekindDomain.primesOver_finite ..)
  have he : w.q.minFac = v.q.minFac := congrArg (fun t : Nat.Primes => t.val) ((Finset.mem_filter.mp (Finset.mem_coe.mp hw)).2)
  rw [idp w,idp v] at he
  simp [Int.cast_mem_ideal_iff,he]

private lemma rational_bound (U : Finset (FinPlace E)) (t : ℕ) :
    (∏ w ∈ U, fac w.q (t+4))^(2^t) ≤ ‖riemannZeta 4‖^(finrank ℚ E) := by
  calc
    _ = ∏ w ∈ U, (fac w.q (t+4))^(2^t) := by rw [prod_pow]
    _ ≤ ∏ w ∈ U, fac (below w) 4 := Finset.prod_le_prod₀
      (fun w _ => pow_nonneg (zero_le_one.trans (one_fac w.one_lt_q (by omega))) _)
      (fun w _ => local_factor (below w).prop.one_lt (Nat.minFac_le w.one_lt_q.le) t)
    _ = ∏ p ∈ U.image below, (fac p 4)^#{w ∈ U | below w=p} := prod_comp (fun p : Nat.Primes => fac p 4) _
    _ ≤ ∏ p ∈ U.image below, (fac p 4)^finrank ℚ E := Finset.prod_le_prod₀
      (fun p _ => pow_nonneg (zero_le_one.trans (one_fac p.prop.one_lt (by decide))) _)
      (forall_mem_image.mpr fun w _ => pow_le_pow_right₀ (one_fac (below w).prop.one_lt (by decide)) (count U w))
    _ = (∏ p ∈ U.image below, fac p 4)^finrank ℚ E := by rw [prod_pow]
    _ ≤ _ := pow_le_pow_left₀ (prod_nonneg fun p _ => zero_le_one.trans (one_fac p.prop.one_lt (by decide))) (rat_partial _) _

private lemma powered (t : ℕ) : ‖eulerProd (K:=E) (fun _ => 1) (t+4)‖^(2^t) ≤ ‖riemannZeta 4‖^finrank ℚ E := by
  have H := (hasProd_eulerProd (K:=E) (a:=fun _ => 1) (s:=t+4) (by simp) (by linarith [Nat.cast_nonneg (α:=ℝ) t])).norm
  apply le_of_tendsto' (H.pow (2^t))
  intro U
  simpa only [prod_pow,one_mul, ← Nat.cast_ofNat (R:=ℝ) (n:=4), ←Nat.cast_add, Complex.ofReal_natCast,
      absfac (s:=t+4) (hs:=by omega) (hp:=FinPlace.one_lt_q _)] using (rational_bound U t)


open NumberField Complex Finset Ideal Module Set Real ENNReal AddSubgroup Nat Function
theorem uniform (E : Type) [Field E] [NumberField E] (u : ℕ) {v n : ℕ}
    (h_le : n * Module.finrank ℚ E ≤ 2 ^ v) :
    idealZeta (Ô E) (u+v+4) ^ n ≤ ENNReal.ofReal (1 + (Real.pi^4/90-1)*2⁻¹^u) := by
  have index_mem (I : Ideal (Ô E)) : ↑I.cardQuot ∈ I.under (𝓞 E) := by
    simpa [Ideal.mem_comap, Submodule.cardQuot] using nsmul_index_mem I.toAddSubgroup 1
  set σ : ℕ := u + v + 4
  let term (J : Ideal (𝓞 E)) : ℝ := (J.absNorm : ℝ)⁻¹ ^ σ
  let P : ℂ := eulerProd (K := E) (fun _ ↦ 1) σ
  have euler : HasSum term P.re :=
    (hasSum_re (hasSum_eulerProd (s := σ) 1 (by simp) (mod_cast by lia))).congr_fun fun J ↦
      (ofReal_re (term J)).symm.trans (by simp [term, cpow_neg])
  let contract (I : {I : Ideal (Ô E) // I.cardQuot ≠ 0}) : Ideal (𝓞 E) := I.val.under (𝓞 E)
  have inj : contract.Injective :=
    (LeftInvOn.injOn fun I hI ↦ map_under_Ô (by simpa) (index_mem I)).injective
  have same_index (I) : absNorm (contract I) = I.val.cardQuot :=
    card_eq_of_bijective _ (bijective_quot_Ô (by aesop) rfl (index_mem I))
  have zeta_le_euler : idealZeta (Ô E) σ ≤ ENNReal.ofReal P.re := calc
      _ = ∑' I, ENNReal.ofReal (term (contract I)) := tsum_congr fun I ↦ by
        simp [term, same_index, ofReal_inv_of_pos, I.2.pos, ENNReal.inv_pow]
      _ ≤ ∑' J, ENNReal.ofReal (term J) :=
        tsum_comp_le_tsum_of_injective inj fun J ↦ ENNReal.ofReal (term J)
      _ = _ := by rw [← ofReal_tsum_of_nonneg (by simp [term]) euler.summable, euler.tsum_eq]

  have hfour : ‖riemannZeta 4‖ = Real.pi^4/90 := by
    rw [riemannZeta_four, norm_div, norm_pow]
    norm_num [Complex.norm_real, abs_of_pos Real.pi_pos]
  have base : 1 ≤ ‖riemannZeta 4‖ := by simpa using rat_partial ∅
  have h := pow_le_pow_left₀ (pow_nonneg (norm_nonneg _) _) (powered (E:=E) (u+v)) n
  have hp : (‖P‖^n)^(2^u) ≤ ‖riemannZeta 4‖ := by
    apply (pow_le_pow_iff_left₀ (pow_nonneg (pow_nonneg (norm_nonneg _) _) _) (norm_nonneg _) (n:=2^v) (by positivity)).1
    calc
      _ = (‖P‖^(2^(u+v)))^n := by rw [←pow_mul,←pow_mul,←pow_mul,pow_add]; congr 1; ring
      _ ≤ (‖riemannZeta 4‖^Module.finrank ℚ E)^n := by simpa [P,σ] using h
      _ ≤ ‖riemannZeta 4‖^(2^v) := by
        rw [←pow_mul]; exact pow_le_pow_right₀ base ((Nat.mul_comm _ _).trans_le h_le)
  have lin := one_add_mul_le_pow_of_sq_nonneg (a:=‖P‖^n-1) (sq_nonneg _) (sq_nonneg _)
    (by linarith [pow_nonneg (norm_nonneg P) n]) (2^u)
  rw [show 1+(‖P‖^n-1)=‖P‖^n by ring] at lin
  have upper := lin.trans hp
  rw [hfour] at upper
  push_cast at upper
  have target : ‖P‖^n ≤ 1+(Real.pi^4/90-1)*2⁻¹^u := by
    rw [inv_pow]; field_simp; linarith
  calc
    _ ≤ ENNReal.ofReal ‖P‖ ^ n := by grw [zeta_le_euler, re_le_norm]
    _ ≤ _ := by rw [← ENNReal.ofReal_pow (by positivity)]; exact ENNReal.ofReal_le_ofReal target
end TrackA42.SharpEuler
