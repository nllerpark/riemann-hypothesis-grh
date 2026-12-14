/-
Copyright (c) 2026 Park Junhu.
SPDX-License-Identifier: Apache-2.0
-/
import New.Congruences.FontaineLaffaille.CyclicExtensionSplitting
import New.Congruences.FontaineLaffaille.StrictnessPn
import New.Congruences.FontaineLaffaille.StronglyDivisibleLattice

/-!
# Extensions of a cyclic quotient by a rank-one object

The finite unramified theorem at the end of the file uses a twisted Ax estimate
when the quotient weights straddle the weight of the kernel.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000

namespace New.Congruences.FontaineLaffaille

open New New.Period New.Variety Ideal Submodule Module Nat Polynomial

/-! ============================================================================================
## Section 1: Twisted Ax 1970 Bound
============================================================================================ -/

section TwistedAxBound

variable {p : ℕ} [hp : ThePrime p]

/-- Auxiliary: `‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹`. -/
private lemma norm_p_Cp_eq_inv : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by
  have : Fact p.Prime := ⟨hp.out⟩
  have h1 : ‖(p : ℚ_[p])‖ = ‖(p : ℂ_[p])‖ := by
    simpa using (norm_algebraMap' ℂ_[p] (p : ℚ_[p])).symm
  rw [← h1, Padic.norm_p]

/-- Auxiliary: ultrametric subtraction inequality in `ℂ_[p]`. -/
private lemma norm_sub_le_max_Cp (x y : ℂ_[p]) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  rw [sub_eq_add_neg]
  simpa [norm_neg] using IsUltrametricDist.norm_add_le_max x (-y)

/-- Auxiliary: ultrametric equality `‖x + y‖ = ‖x‖` when `‖y‖ < ‖x‖`. -/
private lemma norm_add_eq_left_of_lt_Cp {x y : ℂ_[p]} (h : ‖y‖ < ‖x‖) : ‖x + y‖ = ‖x‖ := by
  apply le_antisymm
  · exact le_trans (IsUltrametricDist.norm_add_le_max x y) (max_le le_rfl h.le)
  · by_contra hlt; push Not at hlt
    have hle : ‖x‖ ≤ max ‖x + y‖ ‖y‖ := by
      simpa [add_sub_cancel_right] using norm_sub_le_max_Cp (x + y) y
    exact not_le_of_gt (max_lt hlt h) hle

/-- Auxiliary: nonneg real power injectivity. -/
private lemma eq_of_pow_eq_of_nonneg {a b : ℝ} {n : ℕ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hn : n ≠ 0)
    (h : a ^ n = b ^ n) : a = b := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ne_of_lt (pow_lt_pow_left₀ hlt ha hn) h
  · exact ne_of_gt (pow_lt_pow_left₀ hgt hb hn) h

/-- Auxiliary: product of reals `≥ 1` is `≥ 1`. -/
private lemma one_le_prod_real {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 1 ≤ f i) :
    1 ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.prod_cons]
    have h1 : 1 ≤ f a := hf a (Finset.mem_cons_self a s)
    have h2 : 1 ≤ ∏ i ∈ s, f i := ih fun i hi => hf i (Finset.mem_cons_of_mem hi)
    nlinarith

/-- Auxiliary: product of reals in `[0, 1]` is `≤ 1`. -/
private lemma prod_le_one_real {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) :
    ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.prod_cons]
    have ha0 : 0 ≤ f a := h0 a (Finset.mem_cons_self a s)
    have ha1 : f a ≤ 1 := h1 a (Finset.mem_cons_self a s)
    have hs0 : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi => h0 i (Finset.mem_cons_of_mem hi)
    have hs1 : ∏ i ∈ s, f i ≤ 1 := ih (fun i hi => h0 i (Finset.mem_cons_of_mem hi))
      (fun i hi => h1 i (Finset.mem_cons_of_mem hi))
    nlinarith

/-- Auxiliary: a monic polynomial of degree `n` with `n` distinct roots in a field equals the
product of linear factors. -/
private lemma poly_eq_prod_of_monic_roots {F : Type*} [Field F] {ι : Type*}
    (P : Polynomial F) (s : Finset ι) (f : ι → F)
    (hP_m : P.Monic) (hP_d : P.natDegree = s.card)
    (hinj : Set.InjOn f (s : Set ι)) (hroots : ∀ a ∈ s, P.IsRoot (f a)) :
    P = ∏ a ∈ s, (Polynomial.X - Polynomial.C (f a)) := by
  classical
  let Q : Polynomial F := ∏ a ∈ s, (Polynomial.X - Polynomial.C (f a))
  have hQ_m : Q.Monic := Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _
  have hQ_d : Q.natDegree = s.card := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _]
    simp
  by_contra hne
  have hsub_ne : P - Q ≠ 0 := sub_ne_zero.mpr hne
  have hdeg_eq : P.degree = Q.degree := by
    rw [Polynomial.degree_eq_natDegree hP_m.ne_zero, Polynomial.degree_eq_natDegree hQ_m.ne_zero, hP_d, hQ_d]
  have hsub_deg : (P - Q).natDegree < s.card := by
    have hlt := Polynomial.degree_sub_lt_left hdeg_eq hP_m.ne_zero
      (by rw [hP_m.leadingCoeff, hQ_m.leadingCoeff])
    rw [Polynomial.degree_eq_natDegree hsub_ne, Polynomial.degree_eq_natDegree hP_m.ne_zero, hP_d] at hlt
    exact WithBot.coe_lt_coe.mp hlt
  let S : Finset F := s.image f
  have hS_sub : S.val ⊆ (P - Q).roots := by
    intro x hx; rw [Finset.mem_val, Finset.mem_image] at hx; rcases hx with ⟨a, ha, rfl⟩
    rw [Polynomial.mem_roots hsub_ne, Polynomial.IsRoot.def, Polynomial.eval_sub,
      (hroots a ha).eq_zero, zero_sub, neg_eq_zero]
    simp only [Q, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact Finset.prod_eq_zero ha (sub_self _)
  have hle : S.card ≤ (P - Q).roots.card := by
    simpa using Multiset.card_le_card ((Multiset.le_iff_subset S.nodup).mpr hS_sub)
  rw [Finset.card_image_of_injOn hinj] at hle
  have hcr := Polynomial.card_roots' (P - Q)
  omega

/-- Auxiliary: `‖(n : ℂ_[p])‖ ≤ 1` for every `n : ℕ`. -/
private lemma norm_natCast_le_one_Cp (n : ℕ) : ‖(n : ℂ_[p])‖ ≤ 1 := by
  have : Fact p.Prime := ⟨hp.out⟩
  have h1 : ‖(n : ℚ_[p])‖ = ‖(n : ℂ_[p])‖ := by
    simpa using (norm_algebraMap' ℂ_[p] (n : ℚ_[p])).symm
  rw [← h1]
  simpa using Padic.norm_int_le_one (n : ℤ)

/-- Auxiliary: if `¬ (p : ℤ) ∣ m`, then `‖(m : ℂ_[p])‖ = 1`. -/
private lemma norm_intCast_eq_one_of_not_dvd_Cp {m : ℤ} (hnd : ¬ ((p : ℤ) ∣ m)) :
    ‖(m : ℂ_[p])‖ = 1 := by
  have : Fact p.Prime := ⟨hp.out⟩
  have h1 : ‖(m : ℚ_[p])‖ = ‖(m : ℂ_[p])‖ := by
    simpa using (norm_algebraMap' ℂ_[p] (m : ℚ_[p])).symm
  rw [← h1]
  have hm0 : m ≠ 0 := fun h0 => hnd (by rw [h0]; exact dvd_zero _)
  have hle : ‖(m : ℚ_[p])‖ ≤ 1 := Padic.norm_int_le_one m
  by_contra hne
  have hlt : ‖(m : ℚ_[p])‖ < 1 := lt_of_le_of_ne hle hne
  have hdvd_zp : (p : ℤ_[p]) ∣ (m : ℤ_[p]) := by
    have hm_zp_ne : (m : ℤ_[p]) ≠ 0 := by exact_mod_cast hm0
    have hle_p : ‖((m : ℤ_[p]) : ℚ_[p])‖ ≤ (p : ℝ) ^ (-(1 : ℤ)) := by
      rw [← PadicInt.norm_def, PadicInt.norm_eq_zpow_neg_valuation hm_zp_ne]
      have hv_pos : 1 ≤ PadicInt.valuation (m : ℤ_[p]) := by
        by_contra h0
        have hv0 : PadicInt.valuation (m : ℤ_[p]) = 0 := by omega
        have hnorm1 : ‖(m : ℚ_[p])‖ = 1 := by
          rw [← show ((m : ℤ_[p]) : ℚ_[p]) = (m : ℚ_[p]) by push_cast; rfl,
            ← PadicInt.norm_def, PadicInt.norm_eq_zpow_neg_valuation hm_zp_ne, hv0]; simp
        linarith
      exact zpow_le_zpow_right₀ (Nat.one_le_cast.mpr hp.out.one_lt.le) (by omega)
    have hmem := (PadicInt.norm_le_pow_iff_mem_span_pow (m : ℤ_[p]) 1).mp (by
      simpa [PadicInt.norm_def] using hle_p)
    simpa [Ideal.mem_span_singleton, pow_one] using hmem
  rcases hdvd_zp with ⟨q, hq⟩
  have hzmod : (m : ZMod (p ^ 1)) = 0 := by
    have h0 := congrArg (PadicInt.toZModPow (p := p) 1) hq
    rw [map_intCast, map_mul, map_natCast,
      show (p : ZMod (p ^ 1)) = 0 by rw [pow_one]; exact ZMod.natCast_self p, zero_mul] at h0
    exact h0
  rw [pow_one] at hzmod
  exact hnd ((ZMod.intCast_zmod_eq_zero_iff_dvd m p).mp hzmod)

/-- Auxiliary: `PreTilt.untilt` is `Gp p`-equivariant. -/
private lemma untilt_smul_oflat_local (g : Gp p) (x : OFlat (p := p)) :
    (g • x).untilt = g • x.untilt := by
  have : Fact p.Prime := ⟨hp.out⟩
  have h1 : theta (p := p) (WittVector.teichmuller p (g • x)) = (g • x).untilt :=
    theta_teichmuller (g • x)
  have h2 : WittVector.teichmuller p (g • x) = g • WittVector.teichmuller p x := by
    ext m
    change (WittVector.teichmuller p (g • x)).coeff m = g • (WittVector.teichmuller p x).coeff m
    rcases m with _ | m
    · simp [WittVector.teichmuller_coeff_zero]
    · simp [WittVector.teichmuller_coeff_pos p _ (m + 1) (Nat.succ_pos m)]
  rw [← h1, h2, ← theta_teichmuller x]
  exact theta_smul g (WittVector.teichmuller p x)

/-- Auxiliary: for `m : ℕ`, `p ∣ WittVector.teichmuller p (m : OFlat) - m` in `Ainf`. -/
private lemma ainf_p_dvd_teichmuller_natCast_sub_local (m : ℕ) :
    (p : Ainf (p := p)) ∣ WittVector.teichmuller p (m : OFlat (p := p)) - (m : Ainf (p := p)) := by
  have : Fact p.Prime := ⟨hp.out⟩
  set diff : Ainf (p := p) := WittVector.teichmuller p (m : OFlat (p := p)) - (m : Ainf (p := p))
  have hcc0 : diff.coeff 0 = 0 := by
    change WittVector.constantCoeff diff = 0
    simp only [diff, map_sub, map_natCast, WittVector.constantCoeff_apply,
      WittVector.teichmuller_coeff_zero, sub_self]
  let w' : Ainf (p := p) := WittVector.mk p (fun n => diff.coeff (n + 1))
  have hwV : WittVector.verschiebung w' = diff := by
    ext n; cases n with
    | zero => rw [WittVector.verschiebung_coeff_zero]; exact hcc0.symm
    | succ n => rw [WittVector.verschiebung_coeff_succ, WittVector.coeff_mk]
  have hperf : Function.Surjective (frobenius (OFlat (p := p)) p) :=
    (PerfectRing.bijective_frobenius (R := OFlat (p := p)) (p := p)).2
  obtain ⟨q, hq⟩ := WittVector.frobenius_surjective_of_perfect p hperf w'
  exact ⟨q, by rw [← hwV, ← hq, WittVector.verschiebung_frobenius, mul_comm]⟩

/-- Auxiliary: `t_a := theta (teichmuller p (a : OFlat)) ∈ ℂ_[p]` satisfies `‖t_a - a‖ ≤ ‖p‖`
and `X ^ (p - 1) - 1 = ∏_{a ∈ Ico 1 p} (X - t_a)`. -/
private lemma teichmuller_natCast_roots_spec :
    letI : Fact p.Prime := ⟨hp.out⟩
    let t : ℕ → ℂ_[p] := fun a => ((theta (WittVector.teichmuller p (a : OFlat (p := p))) : OC (p := p)) : ℂ_[p])
    (∀ a : ℕ, ‖t a - (a : ℂ_[p])‖ ≤ ‖(p : ℂ_[p])‖) ∧
    (Polynomial.X ^ (p - 1) - 1 : Polynomial ℂ_[p]) =
      ∏ a ∈ Finset.Ico 1 p, (Polynomial.X - Polynomial.C (t a)) := by
  have : Fact p.Prime := ⟨hp.out⟩
  let t : ℕ → ℂ_[p] := fun a => ((theta (WittVector.teichmuller p (a : OFlat (p := p))) : OC (p := p)) : ℂ_[p])
  have ht_norm : ∀ a : ℕ, ‖t a - (a : ℂ_[p])‖ ≤ ‖(p : ℂ_[p])‖ := fun a => by
    obtain ⟨q, hq⟩ := ainf_p_dvd_teichmuller_natCast_sub_local (p := p) a
    have hth := congrArg (theta (p := p)) hq
    rw [map_sub, map_mul] at hth
    have ha_th : theta (p := p) (a : Ainf (p := p)) = (a : OC (p := p)) := map_natCast (theta (p := p)) a
    have hp_th : theta (p := p) (p : Ainf (p := p)) = (p : OC (p := p)) := map_natCast (theta (p := p)) p
    rw [ha_th, hp_th] at hth
    have hcast : t a - (a : ℂ_[p]) = (p : ℂ_[p]) * ((theta q : OC (p := p)) : ℂ_[p]) := by
      have h1 := congrArg (fun x : OC (p := p) => (x : ℂ_[p])) hth
      simpa [t] using h1
    rw [hcast, norm_mul]
    calc ‖(p : ℂ_[p])‖ * ‖((theta q : OC (p := p)) : ℂ_[p])‖
        ≤ ‖(p : ℂ_[p])‖ * 1 := mul_le_mul_of_nonneg_left (mem_valRingCp.mp (theta q).2) (norm_nonneg _)
      _ = ‖(p : ℂ_[p])‖ := mul_one _
  have ht_pow : ∀ a ∈ Finset.Ico 1 p, (t a) ^ (p - 1) = 1 := fun a ha => by
    rw [Finset.mem_Ico] at ha
    have ha_ne : (a : ZMod p) ≠ 0 := fun h0 =>
      absurd (Nat.le_of_dvd ha.1 ((ZMod.natCast_eq_zero_iff a p).mp h0)) (by omega)
    have hpow_zmod : (a : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one ha_ne
    have hpow_oflat : (a : OFlat (p := p)) ^ (p - 1) = 1 := by
      have h1 : (a : OFlat (p := p)) = (ZMod.castHom (dvd_refl p) (OFlat (p := p))) (a : ZMod p) := by
        simp [map_natCast]
      rw [h1, ← map_pow, hpow_zmod, map_one]
    have hpow_oc : (theta (WittVector.teichmuller p (a : OFlat (p := p)))) ^ (p - 1) = 1 := by
      rw [← map_pow, ← map_pow (WittVector.teichmuller p), hpow_oflat, map_one, map_one]
    have hval := congrArg Subtype.val hpow_oc
    simpa [t] using hval
  have ht_inj : Set.InjOn t (Finset.Ico 1 p : Set ℕ) := by
    intro a ha b hb hab
    rw [Finset.coe_Ico, Set.mem_Ico] at ha hb
    have hlt1 : ‖(p : ℂ_[p])‖ < 1 := by
      rw [norm_p_Cp_eq_inv]; exact inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.mpr hp.out.one_lt)
    have hdiff_le : ‖((a : ℂ_[p]) - (b : ℂ_[p]))‖ ≤ ‖(p : ℂ_[p])‖ := by
      have hsplit : (a : ℂ_[p]) - (b : ℂ_[p]) = (t b - (b : ℂ_[p])) - (t a - (a : ℂ_[p])) := by rw [hab]; abel
      rw [hsplit]
      exact le_trans (norm_sub_le_max_Cp _ _) (max_le (ht_norm b) (ht_norm a))
    by_contra hne
    have hnotdvd : ¬ ((p : ℤ) ∣ ((a : ℤ) - (b : ℤ))) := by
      intro hdvd
      have hz : (((a : ℤ) - (b : ℤ) : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd
      push_cast at hz
      have hval := congrArg ZMod.val (sub_eq_zero.mp hz)
      rw [ZMod.val_natCast_of_lt ha.2, ZMod.val_natCast_of_lt hb.2] at hval; exact hne hval
    have hnorm1 : ‖((a : ℂ_[p]) - (b : ℂ_[p]))‖ = 1 := by
      have h := norm_intCast_eq_one_of_not_dvd_Cp (p := p) hnotdvd
      simpa using h
    linarith
  refine ⟨ht_norm, ?_⟩
  have hp2 : 0 < p - 1 := by have := hp.out.two_le; omega
  have hdeg_lt : (1 : Polynomial ℂ_[p]).degree < (Polynomial.X ^ (p - 1) : Polynomial ℂ_[p]).degree := by
    rw [Polynomial.degree_one, Polynomial.degree_X_pow]; exact WithBot.coe_lt_coe.mpr hp2
  refine poly_eq_prod_of_monic_roots _ (Finset.Ico 1 p) t
    ((Polynomial.monic_X_pow (p - 1)).sub_of_left hdeg_lt) ?_ ht_inj fun a ha => ?_
  · rw [Nat.card_Ico]
    refine Polynomial.natDegree_eq_of_degree_eq_some ?_
    rw [Polynomial.degree_sub_eq_left_of_degree_lt hdeg_lt, Polynomial.degree_X_pow]
  · simp [Polynomial.IsRoot.def, ht_pow a ha]

/-- Auxiliary: every `(p - 1)`-th root of unity `η : ℂ_[p]` satisfies `‖η - a‖ ≤ ‖p‖` for some
`a ∈ {1, ..., p - 1}`. -/
private lemma exists_nat_mem_Ico_norm_sub_le_p_of_pow_p_sub_one_eq_one
    (η : ℂ_[p]) (hη : η ^ (p - 1) = 1) :
    ∃ a : ℕ, 1 ≤ a ∧ a < p ∧ ‖η - (a : ℂ_[p])‖ ≤ ‖(p : ℂ_[p])‖ := by
  have : Fact p.Prime := ⟨hp.out⟩
  obtain ⟨ht_norm, hpoly⟩ := teichmuller_natCast_roots_spec (p := p)
  have hev := congrArg (Polynomial.eval η) hpoly
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
    hη, sub_self, Polynomial.eval_prod, Polynomial.eval_C] at hev
  obtain ⟨a, ha, hzero⟩ := Finset.prod_eq_zero_iff.mp hev.symm
  rw [Finset.mem_Ico] at ha
  have hη_eq : η = ((theta (WittVector.teichmuller p (a : OFlat (p := p))) : OC (p := p)) : ℂ_[p]) :=
    sub_eq_zero.mp hzero
  exact ⟨a, ha.1, ha.2, hη_eq ▸ ht_norm a⟩

/-- Auxiliary: existence of a primitive `p`-th root of unity `ζ : PadicAlgCl p` with
`‖(-p) / (ζ - 1)^(p - 1) - 1‖ < 1`. -/
private lemma exists_zeta_p_wilson_ratio (hp3 : 3 ≤ p) :
    ∃ ζ : PadicAlgCl p, ζ ^ p = 1 ∧ (ζ : ℂ_[p]) - 1 ≠ 0 ∧ ‖(ζ : ℂ_[p])‖ ≤ 1 ∧
      ‖(ζ : ℂ_[p]) - 1‖ < 1 ∧ ‖(-(p : ℂ_[p])) / ((ζ : ℂ_[p]) - 1) ^ (p - 1) - 1‖ < 1 := by
  have : Fact p.Prime := ⟨hp.out⟩
  let coeC : PadicAlgCl p →+* ℂ_[p] := UniformSpace.Completion.coeRingHom
  let Φ : Polynomial (PadicAlgCl p) := ∑ i ∈ Finset.range p, Polynomial.X ^ i
  have hΦ_split : Φ = Polynomial.X ^ (p - 1) + ∑ i ∈ Finset.range (p - 1), Polynomial.X ^ i := by
    have hsum : ∑ i ∈ Finset.range ((p - 1) + 1), (Polynomial.X : Polynomial (PadicAlgCl p)) ^ i =
        Polynomial.X ^ (p - 1) + ∑ i ∈ Finset.range (p - 1), Polynomial.X ^ i := by
      rw [Finset.sum_range_succ, add_comm]
    dsimp only [Φ]
    rwa [show (p - 1) + 1 = p by omega] at hsum
  have hΦ_tail_deg : (∑ i ∈ Finset.range (p - 1), (Polynomial.X : Polynomial (PadicAlgCl p)) ^ i).degree <
      (Polynomial.X ^ (p - 1) : Polynomial (PadicAlgCl p)).degree := by
    refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
    rw [Finset.sup_lt_iff (by rw [Polynomial.degree_X_pow]; exact WithBot.bot_lt_coe _)]
    intro i hi
    rw [Polynomial.degree_X_pow, Polynomial.degree_X_pow]
    exact WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hi)
  have hΦ_deg : Φ.natDegree = p - 1 := by
    refine Polynomial.natDegree_eq_of_degree_eq_some ?_
    rw [hΦ_split, Polynomial.degree_add_eq_left_of_degree_lt hΦ_tail_deg, Polynomial.degree_X_pow]
  have hΦ_monic : Φ.Monic := by
    rw [hΦ_split]; exact (Polynomial.monic_X_pow (p - 1)).add_of_left hΦ_tail_deg
  have hpm1_pos : 0 < p - 1 := by omega
  obtain ⟨ζ, hζ_root⟩ := IsAlgClosed.exists_root Φ (by
    rw [Polynomial.degree_eq_natDegree hΦ_monic.ne_zero, hΦ_deg]
    exact ne_of_gt (WithBot.coe_lt_coe.mpr hpm1_pos))
  have hζ_sum : ∑ i ∈ Finset.range p, ζ ^ i = 0 := by
    simpa [Φ, Polynomial.IsRoot.def, Polynomial.eval_finsetSum] using hζ_root
  have hζ_pow : ζ ^ p = 1 := by
    have h1 : ζ ^ p - 1 = (ζ - 1) * ∑ i ∈ Finset.range p, ζ ^ i := by rw [mul_comm, geom_sum_mul]
    rw [hζ_sum, mul_zero] at h1; exact sub_eq_zero.mp h1
  have hζ_ne1 : ζ ≠ 1 := by
    intro h1; rw [h1] at hζ_sum
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hζ_sum
    exact Nat.cast_ne_zero.mpr hp.out.ne_zero hζ_sum
  have hζ_ord : orderOf ζ = p := by
    rcases hp.out.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hζ_pow) with h1 | hp'
    · exact absurd (orderOf_eq_one_iff.mp h1) hζ_ne1
    · exact hp'
  have hζ_inj : Set.InjOn (fun a : ℕ => ζ ^ a) (Finset.Ico 1 p : Set ℕ) := by
    intro a ha b hb hab
    rw [Finset.coe_Ico, Set.mem_Ico] at ha hb
    by_contra hne
    wlog hlt : a < b generalizing a b
    · exact this hb ha hab.symm (Ne.symm hne) (by omega)
    have hζ_ne0 : ζ ≠ 0 := fun h0 => by
      have := hζ_pow; rw [h0, zero_pow hp.out.ne_zero] at this; exact zero_ne_one this
    have hpow_sub : ζ ^ (b - a) = 1 := by
      have h1 : ζ ^ a * ζ ^ (b - a) = ζ ^ a * 1 := by
        rw [← pow_add, Nat.add_sub_cancel' hlt.le, mul_one]; exact hab.symm
      exact mul_left_cancel₀ (pow_ne_zero a hζ_ne0) h1
    exact absurd (Nat.le_of_dvd (by omega) (hζ_ord ▸ orderOf_dvd_of_pow_eq_one hpow_sub)) (by omega)
  have hΦ_eq_prod : Φ = ∏ a ∈ Finset.Ico 1 p, (Polynomial.X - Polynomial.C (ζ ^ a)) := by
    refine poly_eq_prod_of_monic_roots Φ (Finset.Ico 1 p) (fun a => ζ ^ a) hΦ_monic
      (by rw [hΦ_deg, Nat.card_Ico]) hζ_inj fun a ha => ?_
    rw [Finset.mem_Ico] at ha
    have hne : ζ ^ a ≠ 1 := fun h1 =>
      absurd (Nat.le_of_dvd ha.1 (hζ_ord ▸ orderOf_dvd_of_pow_eq_one h1)) (by omega)
    have hmul : (ζ ^ a - 1) * Φ.eval (ζ ^ a) = 0 := by
      have hev : Φ.eval (ζ ^ a) = ∑ i ∈ Finset.range p, (ζ ^ a) ^ i := by
        simp [Φ, Polynomial.eval_finsetSum]
      rw [hev, show (ζ ^ a - 1) * ∑ i ∈ Finset.range p, (ζ ^ a) ^ i = (ζ ^ a) ^ p - 1 by
        rw [mul_comm, geom_sum_mul], ← pow_mul, mul_comm a p, pow_mul, hζ_pow, one_pow, sub_self]
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne)
  have hprod_p : ∏ a ∈ Finset.Ico 1 p, (1 - ζ ^ a) = (p : PadicAlgCl p) := by
    have h1 := congrArg (Polynomial.eval 1) hΦ_eq_prod
    simp only [Φ, Polynomial.eval_finsetSum, Polynomial.eval_pow, Polynomial.eval_X, one_pow,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Polynomial.eval_prod,
      Polynomial.eval_sub, Polynomial.eval_C] at h1
    exact h1.symm
  have hζ_pow_c : (ζ : ℂ_[p]) ^ p = 1 := by
    have h1 := congrArg coeC hζ_pow
    rw [map_pow, map_one] at h1; exact h1
  have hprod_c : ∏ a ∈ Finset.Ico 1 p, (1 - (ζ : ℂ_[p]) ^ a) = (p : ℂ_[p]) := by
    have h1 : (∏ a ∈ Finset.Ico 1 p, (1 - (ζ : ℂ_[p]) ^ a)) =
        coeC (∏ a ∈ Finset.Ico 1 p, (1 - ζ ^ a)) := by
      rw [map_prod]; refine Finset.prod_congr rfl fun a _ => ?_
      rw [map_sub, map_one, map_pow]; rfl
    rw [h1, hprod_p, map_natCast]
  have hζ_norm_le : ‖(ζ : ℂ_[p])‖ ≤ 1 := by
    have h1 : ‖(ζ : ℂ_[p])‖ ^ p = 1 := by rw [← norm_pow, hζ_pow_c, norm_one]
    by_contra hgt; push Not at hgt
    have : 1 < ‖(ζ : ℂ_[p])‖ ^ p := one_lt_pow₀ hgt hp.out.ne_zero
    linarith
  have hζ_sub_ne : (ζ : ℂ_[p]) - 1 ≠ 0 := by
    intro h0; apply hζ_ne1
    exact UniformSpace.Completion.coe_injective (PadicAlgCl p) (sub_eq_zero.mp h0)
  have hζ_sub_lt1 : ‖(ζ : ℂ_[p]) - 1‖ < 1 := by
    by_contra hge; push Not at hge
    have hall_ge : ∀ a ∈ Finset.Ico 1 p, 1 ≤ ‖1 - (ζ : ℂ_[p]) ^ a‖ := by
      intro a ha
      rw [Finset.mem_Ico] at ha
      obtain ⟨b, hb⟩ : ∃ b : ℕ, (a * b) % p = 1 := by
        refine ⟨(a : ZMod p)⁻¹.val, ?_⟩
        have h1 : ((a * (a : ZMod p)⁻¹.val : ℕ) : ZMod p) = 1 := by
          rw [Nat.cast_mul, ZMod.natCast_zmod_val, mul_inv_cancel₀]
          intro h0; exact absurd (Nat.le_of_dvd ha.1 ((ZMod.natCast_eq_zero_iff a p).mp h0)) (by omega)
        have h2 := congrArg ZMod.val h1
        rw [ZMod.val_natCast, ZMod.val_one] at h2; exact h2
      have hζ_eq : (ζ : ℂ_[p]) = ((ζ : ℂ_[p]) ^ a) ^ b := by
        rw [← pow_mul, ← Nat.div_add_mod (a * b) p, pow_add, pow_mul, hζ_pow_c, one_pow, one_mul, hb, pow_one]
      have hle : ‖(ζ : ℂ_[p]) - 1‖ ≤ ‖1 - (ζ : ℂ_[p]) ^ a‖ := by
        rw [norm_sub_rev]
        conv_lhs => rw [hζ_eq]
        rw [show 1 - ((ζ : ℂ_[p]) ^ a) ^ b =
            (1 - (ζ : ℂ_[p]) ^ a) * ∑ i ∈ Finset.range b, ((ζ : ℂ_[p]) ^ a) ^ i by
          rw [mul_comm, geom_sum_mul_neg], norm_mul]
        have hsum_le : ‖∑ i ∈ Finset.range b, ((ζ : ℂ_[p]) ^ a) ^ i‖ ≤ 1 :=
          IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => by
            rw [norm_pow, norm_pow]
            exact pow_le_one₀ (pow_nonneg (norm_nonneg _) _) (pow_le_one₀ (norm_nonneg _) hζ_norm_le)
        calc ‖1 - (ζ : ℂ_[p]) ^ a‖ * ‖∑ i ∈ Finset.range b, ((ζ : ℂ_[p]) ^ a) ^ i‖
            ≤ ‖1 - (ζ : ℂ_[p]) ^ a‖ * 1 := mul_le_mul_of_nonneg_left hsum_le (norm_nonneg _)
          _ = ‖1 - (ζ : ℂ_[p]) ^ a‖ := mul_one _
      linarith
    have hprod_ge : 1 ≤ ‖(p : ℂ_[p])‖ := by
      rw [← hprod_c, norm_prod]; exact one_le_prod_real _ _ hall_ge
    have hp_lt1 : ‖(p : ℂ_[p])‖ < 1 := by
      rw [norm_p_Cp_eq_inv]; exact inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.mpr hp.out.one_lt)
    linarith
  have hsum_approx : ∀ a : ℕ, ‖(∑ i ∈ Finset.range a, (ζ : ℂ_[p]) ^ i) - (a : ℂ_[p])‖ ≤ ‖(ζ : ℂ_[p]) - 1‖ := by
    intro a
    have h1 : (∑ i ∈ Finset.range a, (ζ : ℂ_[p]) ^ i) - (a : ℂ_[p]) =
        ∑ i ∈ Finset.range a, ((ζ : ℂ_[p]) ^ i - 1) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    rw [h1]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun i _ => ?_
    rw [show (ζ : ℂ_[p]) ^ i - 1 = ((ζ : ℂ_[p]) - 1) * ∑ j ∈ Finset.range i, (ζ : ℂ_[p]) ^ j by
      rw [mul_comm, geom_sum_mul], norm_mul]
    have hsum_le : ‖∑ j ∈ Finset.range i, (ζ : ℂ_[p]) ^ j‖ ≤ 1 :=
      IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun j _ => by
        rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hζ_norm_le
    calc ‖(ζ : ℂ_[p]) - 1‖ * ‖∑ j ∈ Finset.range i, (ζ : ℂ_[p]) ^ j‖
        ≤ ‖(ζ : ℂ_[p]) - 1‖ * 1 := mul_le_mul_of_nonneg_left hsum_le (norm_nonneg _)
      _ = ‖(ζ : ℂ_[p]) - 1‖ := mul_one _
  have hprod_factor : (p : ℂ_[p]) = ((ζ : ℂ_[p]) - 1) ^ (p - 1) *
      ∏ a ∈ Finset.Ico 1 p, (∑ i ∈ Finset.range a, (ζ : ℂ_[p]) ^ i) := by
    rw [← hprod_c]
    have hrew : ∀ a ∈ Finset.Ico 1 p, 1 - (ζ : ℂ_[p]) ^ a =
        (1 - (ζ : ℂ_[p])) * ∑ i ∈ Finset.range a, (ζ : ℂ_[p]) ^ i := fun a _ => by
      rw [mul_comm, geom_sum_mul_neg]
    rw [Finset.prod_congr rfl hrew, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Ico]
    have heven : Even (p - 1) := by
      rcases hp.out.eq_two_or_odd with rfl | hodd
      · omega
      · exact Nat.Odd.sub_odd (Nat.odd_iff.mpr hodd) odd_one
    rw [show (1 - (ζ : ℂ_[p])) ^ (p - 1) = ((ζ : ℂ_[p]) - 1) ^ (p - 1) by
      rw [show (1 - (ζ : ℂ_[p])) = -((ζ : ℂ_[p]) - 1) by ring, heven.neg_pow]]
  have hprod_sub_fac : ‖(∏ a ∈ Finset.Ico 1 p, (∑ i ∈ Finset.range a, (ζ : ℂ_[p]) ^ i)) -
      (((p - 1)! : ℕ) : ℂ_[p])‖ < 1 := by
    have hfac_eq : (((p - 1)! : ℕ) : ℂ_[p]) = ∏ a ∈ Finset.Ico 1 p, (a : ℂ_[p]) := by
      have hnat : (p - 1)! = ∏ a ∈ Finset.Ico 1 p, a := by
        have h1 := Finset.prod_Ico_id_eq_factorial (p - 1)
        rw [show (p - 1) + 1 = p by omega] at h1
        exact h1.symm
      rw [hnat, Nat.cast_prod]
    rw [hfac_eq]
    have hgeneral : ∀ s : Finset ℕ, (∀ a ∈ s, ‖(∑ i ∈ Finset.range a, (ζ : ℂ_[p]) ^ i)‖ ≤ 1 ∧
        ‖(a : ℂ_[p])‖ ≤ 1 ∧ ‖(∑ i ∈ Finset.range a, (ζ : ℂ_[p]) ^ i) - (a : ℂ_[p])‖ < 1) →
        ‖(∏ a ∈ s, (∑ i ∈ Finset.range a, (ζ : ℂ_[p]) ^ i)) - ∏ a ∈ s, (a : ℂ_[p])‖ < 1 := by
      intro s
      induction s using Finset.cons_induction with
      | empty => intro _; simp
      | cons a s ha ih =>
        intro hs
        rw [Finset.prod_cons, Finset.prod_cons]
        have ha_spec := hs a (Finset.mem_cons_self a s)
        have hs_spec : ∀ b ∈ s, _ := fun b hb => hs b (Finset.mem_cons_of_mem hb)
        have hih := ih hs_spec
        have hprod_le : ‖∏ b ∈ s, (∑ i ∈ Finset.range b, (ζ : ℂ_[p]) ^ i)‖ ≤ 1 := by
          rw [norm_prod]
          exact prod_le_one_real s _ (fun _ _ => norm_nonneg _) (fun b hb => (hs_spec b hb).1)
        have hsplit : (∑ i ∈ Finset.range a, (ζ : ℂ_[p]) ^ i) * (∏ b ∈ s, (∑ i ∈ Finset.range b, (ζ : ℂ_[p]) ^ i)) -
            (a : ℂ_[p]) * (∏ b ∈ s, (b : ℂ_[p])) =
            ((∑ i ∈ Finset.range a, (ζ : ℂ_[p]) ^ i) - (a : ℂ_[p])) * (∏ b ∈ s, (∑ i ∈ Finset.range b, (ζ : ℂ_[p]) ^ i)) +
            (a : ℂ_[p]) * ((∏ b ∈ s, (∑ i ∈ Finset.range b, (ζ : ℂ_[p]) ^ i)) - ∏ b ∈ s, (b : ℂ_[p])) := by ring
        rw [hsplit]
        refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ?_)
        · rw [norm_mul]
          exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hprod_le (norm_nonneg _)) (by simpa using ha_spec.2.2)
        · rw [norm_mul]
          exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right ha_spec.2.1 (norm_nonneg _)) (by simpa using hih)
    refine hgeneral (Finset.Ico 1 p) fun a _ => ⟨?_, norm_natCast_le_one_Cp a, lt_of_le_of_lt (hsum_approx a) hζ_sub_lt1⟩
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hζ_norm_le
  have hwilson : ‖(((p - 1)! : ℕ) : ℂ_[p]) + 1‖ < 1 := by
    have hw : (((p - 1)! : ℕ) : ZMod p) = -1 := ZMod.wilsons_lemma p
    have hdvd : p ∣ ((p - 1)! + 1) := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one, hw, neg_add_cancel]
    rcases hdvd with ⟨q, hq⟩
    have hcast : (((p - 1)! : ℕ) : ℂ_[p]) + 1 = (p : ℂ_[p]) * (q : ℂ_[p]) := by exact_mod_cast hq
    rw [hcast, norm_mul]
    have hp_lt1 : ‖(p : ℂ_[p])‖ < 1 := by
      rw [norm_p_Cp_eq_inv]; exact inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.mpr hp.out.one_lt)
    calc ‖(p : ℂ_[p])‖ * ‖(q : ℂ_[p])‖ ≤ ‖(p : ℂ_[p])‖ * 1 := mul_le_mul_of_nonneg_left (norm_natCast_le_one_Cp q) (norm_nonneg _)
      _ = ‖(p : ℂ_[p])‖ := mul_one _
      _ < 1 := hp_lt1
  refine ⟨ζ, hζ_pow, hζ_sub_ne, hζ_norm_le, hζ_sub_lt1, ?_⟩
  have hpow_ne : ((ζ : ℂ_[p]) - 1) ^ (p - 1) ≠ 0 := pow_ne_zero _ hζ_sub_ne
  have hdiv : (-(p : ℂ_[p])) / ((ζ : ℂ_[p]) - 1) ^ (p - 1) =
      -(∏ a ∈ Finset.Ico 1 p, (∑ i ∈ Finset.range a, (ζ : ℂ_[p]) ^ i)) := by
    rw [hprod_factor, neg_mul_eq_mul_neg, mul_div_cancel_left₀ _ hpow_ne]
  rw [hdiv, show -(∏ a ∈ Finset.Ico 1 p, (∑ i ∈ Finset.range a, (ζ : ℂ_[p]) ^ i)) - 1 =
      -((∏ a ∈ Finset.Ico 1 p, (∑ i ∈ Finset.range a, (ζ : ℂ_[p]) ^ i) - (((p - 1)! : ℕ) : ℂ_[p])) +
        ((((p - 1)! : ℕ) : ℂ_[p]) + 1)) by ring, norm_neg]
  exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hprod_sub_fac hwilson)

/-- **Existence of `ϖ ∈ PadicAlgCl p` with `ϖ ^ (p - 1) = -p` and Cyclotomic Action Mod `p`:** -/
theorem exists_pi_cyc_pow_p_sub_one (hp3 : 3 ≤ p) :
    ∃ ϖ : PadicAlgCl p,
      ϖ ^ (p - 1) = -(p : PadicAlgCl p) ∧
      ‖(ϖ : ℂ_[p])‖ ^ (p - 1) = ‖(p : ℂ_[p])‖ ∧
      ∀ g : Gp p, ∃ η : ℂ_[p],
        η ^ (p - 1) = 1 ∧ ‖η‖ = 1 ∧
        g • (ϖ : ℂ_[p]) = η * (ϖ : ℂ_[p]) ∧
        ‖η - (((cyclotomicGp (p := p) g : ℤ_[p]) : ℚ_[p]) : ℂ_[p])‖ ≤ ‖(p : ℂ_[p])‖ := by
  have : Fact p.Prime := ⟨hp.out⟩
  let coeC : PadicAlgCl p →+* ℂ_[p] := UniformSpace.Completion.coeRingHom
  obtain ⟨ζ, hζ_pow, hζ_sub_ne, hζ_norm_le, hζ_sub_lt1, hratio_lt1⟩ := exists_zeta_p_wilson_ratio (p := p) hp3
  have hpm1_pos : 0 < p - 1 := by omega
  let R : Polynomial (PadicAlgCl p) := Polynomial.X ^ (p - 1) - Polynomial.C (-(p : PadicAlgCl p))
  have hR_lt : (Polynomial.C (-(p : PadicAlgCl p))).degree < (Polynomial.X ^ (p - 1) : Polynomial (PadicAlgCl p)).degree :=
    lt_of_le_of_lt Polynomial.degree_C_le (by rw [Polynomial.degree_X_pow]; exact WithBot.coe_lt_coe.mpr hpm1_pos)
  have hR_deg : R.degree = (p - 1 : ℕ) := by
    rw [Polynomial.degree_sub_eq_left_of_degree_lt hR_lt, Polynomial.degree_X_pow]
  obtain ⟨ϖ, hϖ_root⟩ := IsAlgClosed.exists_root R (by rw [hR_deg]; exact ne_of_gt (WithBot.coe_lt_coe.mpr hpm1_pos))
  have hϖ_pow : ϖ ^ (p - 1) = -(p : PadicAlgCl p) :=
    sub_eq_zero.mp (by simpa [R, Polynomial.IsRoot.def] using hϖ_root)
  have hϖ_pow_c : (ϖ : ℂ_[p]) ^ (p - 1) = -(p : ℂ_[p]) := by
    have h1 := congrArg coeC hϖ_pow
    rw [map_pow, map_neg, map_natCast] at h1; exact h1
  have hϖ_norm : ‖(ϖ : ℂ_[p])‖ ^ (p - 1) = ‖(p : ℂ_[p])‖ := by
    rw [← norm_pow, hϖ_pow_c, norm_neg]
  have hϖ_ne : (ϖ : ℂ_[p]) ≠ 0 := by
    intro h0; have h1 := hϖ_norm
    rw [h0, norm_zero, zero_pow (by omega : p - 1 ≠ 0)] at h1
    have hp_pos : 0 < ‖(p : ℂ_[p])‖ := by rw [norm_p_Cp_eq_inv]; positivity
    linarith
  let u : ℂ_[p] := (ϖ : ℂ_[p]) / ((ζ : ℂ_[p]) - 1)
  have hu_pow : u ^ (p - 1) = (-(p : ℂ_[p])) / ((ζ : ℂ_[p]) - 1) ^ (p - 1) := by
    dsimp only [u]; rw [div_pow, hϖ_pow_c]
  have hu_root_lt : ∃ a₀ : ℕ, 1 ≤ a₀ ∧ a₀ < p ∧ ‖u - (a₀ : ℂ_[p])‖ < 1 := by
    obtain ⟨ht_norm, hpoly⟩ := teichmuller_natCast_roots_spec (p := p)
    let t : ℕ → ℂ_[p] := fun a => ((theta (WittVector.teichmuller p (a : OFlat (p := p))) : OC (p := p)) : ℂ_[p])
    have hprod_lt : ∏ a ∈ Finset.Ico 1 p, ‖u - t a‖ < 1 := by
      rw [← norm_prod]
      have hev := congrArg (Polynomial.eval u) hpoly
      simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
        Polynomial.eval_prod, Polynomial.eval_C] at hev
      rw [← hev, hu_pow]; exact hratio_lt1
    have hex : ∃ a ∈ Finset.Ico 1 p, ‖u - t a‖ < 1 := by
      by_contra hall; push Not at hall
      have : 1 ≤ ∏ a ∈ Finset.Ico 1 p, ‖u - t a‖ := one_le_prod_real _ _ hall
      linarith
    rcases hex with ⟨a₀, ha₀, hlt_t⟩
    rw [Finset.mem_Ico] at ha₀
    have hp_lt1 : ‖(p : ℂ_[p])‖ < 1 := by
      rw [norm_p_Cp_eq_inv]; exact inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.mpr hp.out.one_lt)
    refine ⟨a₀, ha₀.1, ha₀.2, ?_⟩
    rw [show u - (a₀ : ℂ_[p]) = (u - t a₀) + (t a₀ - (a₀ : ℂ_[p])) by ring]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _)
      (max_lt hlt_t (lt_of_le_of_lt (ht_norm a₀) hp_lt1))
  obtain ⟨a₀, ha₀_ge, ha₀_lt, hu_a₀⟩ := hu_root_lt
  refine ⟨ϖ, hϖ_pow, hϖ_norm, fun g => ?_⟩
  let η : ℂ_[p] := (g • (ϖ : ℂ_[p])) / (ϖ : ℂ_[p])
  have hη_mul : g • (ϖ : ℂ_[p]) = η * (ϖ : ℂ_[p]) := (div_mul_cancel₀ _ hϖ_ne).symm
  have hη_pow : η ^ (p - 1) = 1 := by
    dsimp only [η]
    rw [div_pow, ← smul_pow', hϖ_pow_c]
    have hfix_p : g • (-(p : ℂ_[p])) = -(p : ℂ_[p]) := by
      rw [smul_neg]
      exact congrArg Neg.neg (map_natCast (MulSemiringAction.toRingHom (Gp p) ℂ_[p] g) p)
    rw [hfix_p, div_self (by
      intro h0; have := norm_p_Cp_eq_inv (p := p)
      rw [neg_eq_zero.mp h0, norm_zero] at this
      exact absurd this.symm (inv_ne_zero (Nat.cast_ne_zero.mpr hp.out.ne_zero)))]
  have hη_norm : ‖η‖ = 1 := by
    dsimp only [η]; rw [norm_div, norm_smul_Cp, div_self (norm_ne_zero_iff.mpr hϖ_ne)]
  set kC : ℕ := (PadicInt.toZModPow (p := p) 1 (cyclotomicGp (p := p) g : ℤ_[p])).val
  have hkC_le_p : ‖(((cyclotomicGp (p := p) g : ℤ_[p]) : ℚ_[p]) : ℂ_[p]) - (kC : ℂ_[p])‖ ≤ ‖(p : ℂ_[p])‖ := by
    have hdvd : (p : ℤ_[p]) ∣ ((cyclotomicGp (p := p) g : ℤ_[p]) - (kC : ℤ_[p])) := by
      have hker : ((cyclotomicGp (p := p) g : ℤ_[p]) - (kC : ℤ_[p])) ∈
          RingHom.ker (PadicInt.toZModPow (p := p) 1) := by
        rw [RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
      rw [PadicInt.ker_toZModPow (p := p) 1, Ideal.mem_span_singleton, pow_one] at hker; exact hker
    rcases hdvd with ⟨q, hq⟩
    have hq_c : (((cyclotomicGp (p := p) g : ℤ_[p]) : ℚ_[p]) : ℂ_[p]) - (kC : ℂ_[p]) =
        (p : ℂ_[p]) * (((q : ℚ_[p]) : PadicAlgCl p) : ℂ_[p]) := by
      let fZp : ℤ_[p] →+* ℂ_[p] := coeC.comp ((algebraMap ℚ_[p] (PadicAlgCl p)).comp (algebraMap ℤ_[p] ℚ_[p]))
      have h1 := congrArg fZp hq
      rw [map_sub, map_natCast, map_mul, map_natCast] at h1
      exact h1
    rw [hq_c, norm_mul]
    have hq_le : ‖(((q : ℚ_[p]) : PadicAlgCl p) : ℂ_[p])‖ ≤ 1 := by
      have h1 : ‖(q : ℚ_[p])‖ = ‖(((q : ℚ_[p]) : PadicAlgCl p) : ℂ_[p])‖ := by
        simp [norm_algebraMap']
      rw [← h1]; exact PadicInt.norm_le_one q
    calc ‖(p : ℂ_[p])‖ * ‖(((q : ℚ_[p]) : PadicAlgCl p) : ℂ_[p])‖ ≤ ‖(p : ℂ_[p])‖ * 1 :=
          mul_le_mul_of_nonneg_left hq_le (norm_nonneg _)
      _ = ‖(p : ℂ_[p])‖ := mul_one _
  have hgz : g • (ζ : ℂ_[p]) = (ζ : ℂ_[p]) ^ kC := by
    have h1 : g • ζ = ζ ^ (cyclotomicCharMod (PadicAlgCl p) (p ^ 1) g).val.val :=
      smul_eq_pow_cyclotomicCharMod g (by simpa [pow_one] using hζ_pow)
    have hval_eq : (cyclotomicCharMod (PadicAlgCl p) (p ^ 1) g).val.val = kC := by
      have h2 := congrArg (fun fn => (fn g).val)
        (cyclotomicCharMod_prime_pow_eq (Γ := Gp p) (Ω := PadicAlgCl p) (l := p) 1)
      have h3 : (cyclotomicCharMod (PadicAlgCl p) (p ^ 1) g).val =
          PadicInt.toZModPow (p := p) 1 (cyclotomicGp (p := p) g : ℤ_[p]) := h2
      exact congrArg ZMod.val h3
    rw [hval_eq] at h1
    have h2 : g • (ζ : ℂ_[p]) = ((g • ζ : PadicAlgCl p) : ℂ_[p]) := by
      change g • (ζ : ℂ_[p]) = (g ζ : ℂ_[p]); exact smul_coe_Cp g ζ
    rw [h2, h1]; exact map_pow coeC ζ kC
  have hgu_a₀ : ‖g • u - (a₀ : ℂ_[p])‖ < 1 := by
    have h1 : g • (u - (a₀ : ℂ_[p])) = g • u - (a₀ : ℂ_[p]) := by
      rw [smul_sub]; congr 1
      exact map_natCast (MulSemiringAction.toRingHom (Gp p) ℂ_[p] g) a₀
    rw [← h1, norm_smul_Cp]; exact hu_a₀
  have hsum_approx : ‖(∑ i ∈ Finset.range kC, (ζ : ℂ_[p]) ^ i) - (kC : ℂ_[p])‖ ≤ ‖(ζ : ℂ_[p]) - 1‖ := by
    have h1 : (∑ i ∈ Finset.range kC, (ζ : ℂ_[p]) ^ i) - (kC : ℂ_[p]) =
        ∑ i ∈ Finset.range kC, ((ζ : ℂ_[p]) ^ i - 1) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    rw [h1]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun i _ => ?_
    rw [show (ζ : ℂ_[p]) ^ i - 1 = ((ζ : ℂ_[p]) - 1) * ∑ j ∈ Finset.range i, (ζ : ℂ_[p]) ^ j by
      rw [mul_comm, geom_sum_mul], norm_mul]
    have hsum_le : ‖∑ j ∈ Finset.range i, (ζ : ℂ_[p]) ^ j‖ ≤ 1 :=
      IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun j _ => by
        rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hζ_norm_le
    calc ‖(ζ : ℂ_[p]) - 1‖ * ‖∑ j ∈ Finset.range i, (ζ : ℂ_[p]) ^ j‖
        ≤ ‖(ζ : ℂ_[p]) - 1‖ * 1 := mul_le_mul_of_nonneg_left hsum_le (norm_nonneg _)
      _ = ‖(ζ : ℂ_[p]) - 1‖ := mul_one _
  have hgz_ratio : ‖(g • ((ζ : ℂ_[p]) - 1)) / ((ζ : ℂ_[p]) - 1) - (kC : ℂ_[p])‖ < 1 := by
    have h1 : g • ((ζ : ℂ_[p]) - 1) = (ζ : ℂ_[p]) ^ kC - 1 := by
      rw [smul_sub, hgz, smul_one]
    rw [h1, show (ζ : ℂ_[p]) ^ kC - 1 = ((ζ : ℂ_[p]) - 1) * ∑ i ∈ Finset.range kC, (ζ : ℂ_[p]) ^ i by
      rw [mul_comm, geom_sum_mul], mul_div_cancel_left₀ _ hζ_sub_ne]
    exact lt_of_le_of_lt hsum_approx hζ_sub_lt1
  have hηu_eq : η * u = (g • u) * ((g • ((ζ : ℂ_[p]) - 1)) / ((ζ : ℂ_[p]) - 1)) := by
    have hgu : g • u = (g • (ϖ : ℂ_[p])) / (g • ((ζ : ℂ_[p]) - 1)) := by
      dsimp only [u]; exact map_div₀ (MulSemiringAction.toRingHom (Gp p) ℂ_[p] g) _ _
    have hgz_ne : g • ((ζ : ℂ_[p]) - 1) ≠ 0 := by
      intro h0; exact hζ_sub_ne (by have := congrArg (g⁻¹ • ·) h0; simpa using this)
    rw [hgu, div_mul_div_cancel₀ hgz_ne, hη_mul, mul_div_assoc]
  have ha₀_norm : ‖(a₀ : ℂ_[p])‖ = 1 := by
    have hnotdvd : ¬ ((p : ℤ) ∣ (a₀ : ℤ)) := fun h =>
      absurd (Nat.le_of_dvd ha₀_ge (Int.ofNat_dvd.mp h)) (by omega)
    simpa using norm_intCast_eq_one_of_not_dvd_Cp (p := p) hnotdvd
  have hη_sub_kC_lt1 : ‖η - (kC : ℂ_[p])‖ < 1 := by
    have hmul_lt : ‖(a₀ : ℂ_[p]) * (η - (kC : ℂ_[p]))‖ < 1 := by
      set rZ : ℂ_[p] := (g • ((ζ : ℂ_[p]) - 1)) / ((ζ : ℂ_[p]) - 1)
      have hsplit : (a₀ : ℂ_[p]) * (η - (kC : ℂ_[p])) =
          ((g • u - (a₀ : ℂ_[p])) * rZ + (a₀ : ℂ_[p]) * (rZ - (kC : ℂ_[p]))) - η * (u - (a₀ : ℂ_[p])) := by
        calc (a₀ : ℂ_[p]) * (η - (kC : ℂ_[p]))
            = (η * u - (a₀ : ℂ_[p]) * (kC : ℂ_[p])) - η * (u - (a₀ : ℂ_[p])) := by ring
          _ = ((g • u) * rZ - (a₀ : ℂ_[p]) * (kC : ℂ_[p])) - η * (u - (a₀ : ℂ_[p])) := by rw [hηu_eq]
          _ = ((g • u - (a₀ : ℂ_[p])) * rZ + (a₀ : ℂ_[p]) * (rZ - (kC : ℂ_[p]))) - η * (u - (a₀ : ℂ_[p])) := by ring
      rw [hsplit]
      have hgz_r_le : ‖rZ‖ = 1 := by
        dsimp only [rZ]; rw [norm_div, norm_smul_Cp, div_self (norm_ne_zero_iff.mpr hζ_sub_ne)]
      refine lt_of_le_of_lt (norm_sub_le_max_Cp _ _) (max_lt ?_ ?_)
      · refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ?_)
        · rw [norm_mul, hgz_r_le, mul_one]; exact hgu_a₀
        · rw [norm_mul, ha₀_norm, one_mul]; exact hgz_ratio
      · rw [norm_mul, hη_norm, one_mul]; exact hu_a₀
    rwa [norm_mul, ha₀_norm, one_mul] at hmul_lt
  obtain ⟨a, ha1, hap, hη_a⟩ := exists_nat_mem_Ico_norm_sub_le_p_of_pow_p_sub_one_eq_one η hη_pow
  have ha_eq_kC : a = kC := by
    have hp_lt1 : ‖(p : ℂ_[p])‖ < 1 := by
      rw [norm_p_Cp_eq_inv]; exact inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.mpr hp.out.one_lt)
    have hdiff_lt1 : ‖((a : ℂ_[p]) - (kC : ℂ_[p]))‖ < 1 := by
      rw [show (a : ℂ_[p]) - (kC : ℂ_[p]) = (η - (kC : ℂ_[p])) - (η - (a : ℂ_[p])) by ring]
      exact lt_of_le_of_lt (norm_sub_le_max_Cp _ _)
        (max_lt hη_sub_kC_lt1 (lt_of_le_of_lt hη_a hp_lt1))
    by_contra hne
    have hkC_lt : kC < p := by
      have h := ZMod.val_lt (PadicInt.toZModPow (p := p) 1 (cyclotomicGp (p := p) g : ℤ_[p]))
      simpa [pow_one] using h
    have hnotdvd : ¬ ((p : ℤ) ∣ ((a : ℤ) - (kC : ℤ))) := by
      intro hdvd
      have hz : (((a : ℤ) - (kC : ℤ) : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd
      push_cast at hz
      have hval := congrArg ZMod.val (sub_eq_zero.mp hz)
      rw [ZMod.val_natCast_of_lt hap, ZMod.val_natCast_of_lt hkC_lt] at hval; exact hne hval
    have hnorm1 : ‖((a : ℂ_[p]) - (kC : ℂ_[p]))‖ = 1 := by
      have h := norm_intCast_eq_one_of_not_dvd_Cp (p := p) hnotdvd
      simpa using h
    linarith
  refine ⟨η, hη_pow, hη_norm, hη_mul, ?_⟩
  rw [show η - (((cyclotomicGp (p := p) g : ℤ_[p]) : ℚ_[p]) : ℂ_[p]) =
      (η - (a : ℂ_[p])) - ((((cyclotomicGp (p := p) g : ℤ_[p]) : ℚ_[p]) : ℂ_[p]) - (kC : ℂ_[p])) by
    rw [ha_eq_kC]; ring]
  exact le_trans (norm_sub_le_max_Cp _ _) (max_le hη_a hkC_le_p)

/-- Auxiliary: geometric series bound `∑ j ∈ range k, 1 / (p^j * (p - 1)) < p / (p - 1)^2`. -/
private lemma axExp_sum_lt (k : ℕ) :
    (∑ j ∈ Finset.range k, (1 : ℝ) / ((p : ℝ) ^ j * ((p : ℝ) - 1))) <
      (p : ℝ) / ((p : ℝ) - 1) ^ 2 := by
  have hp1 : (1 : ℝ) < p := Nat.one_lt_cast.mpr hp.out.one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have hpm1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hgeom : ∑ j ∈ Finset.range k, ((p : ℝ)⁻¹) ^ j =
      (1 - ((p : ℝ)⁻¹) ^ k) / (1 - (p : ℝ)⁻¹) := by
    rw [geom_sum_eq (ne_of_lt (inv_lt_one_of_one_lt₀ hp1)), ← neg_div_neg_eq, neg_sub, neg_sub]
  have hrew : (∑ j ∈ Finset.range k, (1 : ℝ) / ((p : ℝ) ^ j * ((p : ℝ) - 1))) =
      (1 / ((p : ℝ) - 1)) * ∑ j ∈ Finset.range k, ((p : ℝ)⁻¹) ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inv_pow]; field_simp
  rw [hrew, hgeom]
  have hpos : (0 : ℝ) < ((p : ℝ)⁻¹) ^ k := pow_pos (inv_pos.mpr hp0) k
  have hden : 1 - (p : ℝ)⁻¹ = ((p : ℝ) - 1) / (p : ℝ) := by field_simp
  rw [hden]
  have h1 : (1 - ((p : ℝ)⁻¹) ^ k) / (((p : ℝ) - 1) / (p : ℝ)) < 1 / (((p : ℝ) - 1) / (p : ℝ)) :=
    div_lt_div_of_pos_right (by linarith) (div_pos hpm1 hp0)
  have h2 := mul_lt_mul_of_pos_left h1 (one_div_pos.mpr hpm1)
  have h3 : 1 / ((p : ℝ) - 1) * (1 / (((p : ℝ) - 1) / (p : ℝ))) = (p : ℝ) / ((p : ℝ) - 1) ^ 2 := by
    field_simp
  linarith

/-- **Sharpened Ax 1970 Bound over `ℚ_p` for Arbitrary `N > 0`, `¬ (N ∣ K)`, and General `δ`:** -/
theorem not_exists_norm_pow_eq_p_pow_of_smul_sub_le_delta
    {N K : ℕ} (hN : 0 < N) (hnd : ¬ (N ∣ K))
    {δ : ℝ} (hδ_pos : 0 < δ)
    (z : ℂ_[p]) (hnorm : ‖z‖ ^ N = ‖(p : ℂ_[p])‖ ^ K)
    (hδ_bound : (p : ℝ) ^ ((p : ℝ) / ((p : ℝ) - 1) ^ 2) * δ ≤ ‖z‖)
    (hgal : ∀ g : Gp p, ‖g • z - z‖ ≤ δ) : False := by
  have : Fact p.Prime := ⟨hp.out⟩
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.out.pos
  have hp1 : (1 : ℝ) < p := Nat.one_lt_cast.mpr hp.out.one_lt
  have hδ_lt_z : δ < ‖z‖ := by
    have hgt1 : 1 < (p : ℝ) ^ ((p : ℝ) / ((p : ℝ) - 1) ^ 2) :=
      Real.one_lt_rpow hp1 (div_pos hp_pos (pow_pos (by linarith) 2))
    nlinarith
  obtain ⟨w, hw_dist⟩ : ∃ w : PadicAlgCl p, ‖z - (w : ℂ_[p])‖ < δ := by
    simpa [dist_eq_norm] using UniformSpace.Completion.denseRange_coe.exists_dist_lt z hδ_pos
  have hw_norm : ‖(w : ℂ_[p])‖ = ‖z‖ := by
    have h1 : (w : ℂ_[p]) = z + ((w : ℂ_[p]) - z) := by abel
    rw [h1]
    exact norm_add_eq_left_of_lt_Cp (by rw [norm_sub_rev]; exact lt_trans hw_dist hδ_lt_z)
  have hw_gal : ∀ g : Gp p, ‖(g w : ℂ_[p]) - (w : ℂ_[p])‖ ≤ δ := by
    intro g
    have hsplit : (g w : ℂ_[p]) - (w : ℂ_[p]) =
        ((g w : ℂ_[p]) - g • z) + ((g • z - z) + (z - (w : ℂ_[p]))) := by abel
    rw [hsplit]
    refine le_trans (IsUltrametricDist.norm_add_le_max _ _)
      (max_le ?_ (le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le (hgal g) hw_dist.le)))
    have hiso : ‖(g w : ℂ_[p]) - g • z‖ = ‖z - (w : ℂ_[p])‖ := by
      rw [norm_sub_rev, ← norm_smul_Cp g (z - (w : ℂ_[p])), smul_sub, smul_coe_Cp]
    rw [hiso]; exact hw_dist.le
  obtain ⟨a, ha⟩ := exists_padic_norm_sub_le_axExp (minpoly ℚ_[p] w).natDegree w le_rfl hδ_pos.le hw_gal
  change ‖(w : ℂ_[p]) - (a : ℂ_[p])‖ ≤
    (p : ℝ) ^ (∑ j ∈ Finset.range (Nat.log p (minpoly ℚ_[p] w).natDegree),
      (1 : ℝ) / ((p : ℝ) ^ j * ((p : ℝ) - 1))) * δ at ha
  have hax_lt : (p : ℝ) ^ (∑ j ∈ Finset.range (Nat.log p (minpoly ℚ_[p] w).natDegree),
      (1 : ℝ) / ((p : ℝ) ^ j * ((p : ℝ) - 1))) * δ < ‖z‖ := by
    have h1 := Real.rpow_lt_rpow_of_exponent_lt hp1 (axExp_sum_lt (p := p) (Nat.log p (minpoly ℚ_[p] w).natDegree))
    calc _ < (p : ℝ) ^ ((p : ℝ) / ((p : ℝ) - 1) ^ 2) * δ := mul_lt_mul_of_pos_right h1 hδ_pos
      _ ≤ ‖z‖ := hδ_bound
  have ha_norm : ‖(a : ℂ_[p])‖ = ‖z‖ := by
    have h1 : (a : ℂ_[p]) = (w : ℂ_[p]) + ((a : ℂ_[p]) - (w : ℂ_[p])) := by abel
    rw [h1, norm_add_eq_left_of_lt_Cp]
    · exact hw_norm
    · rw [hw_norm, norm_sub_rev]; exact lt_of_le_of_lt ha hax_lt
  have ha_ne : a ≠ 0 := by
    intro h0
    have h0c : ((a : ℚ_[p]) : ℂ_[p]) = 0 := by rw [h0]; simp
    rw [h0c, norm_zero] at ha_norm
    have h0' : (0 : ℝ) = ‖(p : ℂ_[p])‖ ^ K := by
      rw [← hnorm, ← ha_norm, zero_pow (Nat.ne_of_gt hN)]
    exact (pow_pos (by rw [norm_p_Cp_eq_inv]; positivity) K).ne h0'
  have ha_padic : ‖(a : ℚ_[p])‖ = (p : ℝ) ^ (-Padic.valuation a) := Padic.norm_eq_zpow_neg_valuation ha_ne
  have ha_eq : ‖(a : ℚ_[p])‖ = ‖(a : ℂ_[p])‖ := (norm_algebraMap' ℂ_[p] a).symm
  have hpow_eq : ((p : ℝ) ^ (-Padic.valuation a)) ^ N = ((p : ℝ)⁻¹) ^ K := by
    rw [← ha_padic, ha_eq, ha_norm, hnorm, norm_p_Cp_eq_inv]
  have hzpow : (p : ℝ) ^ ((-Padic.valuation a) * (N : ℤ)) = (p : ℝ) ^ (-(K : ℤ)) := by
    rw [zpow_mul, zpow_natCast, hpow_eq, zpow_neg, zpow_natCast, inv_pow]
  have hexp_eq : (-Padic.valuation a) * (N : ℤ) = -(K : ℤ) := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ne_of_lt (zpow_lt_zpow_right₀ hp1 hlt) hzpow
    · exact ne_of_gt (zpow_lt_zpow_right₀ hp1 hgt) hzpow
  have hdvd : (N : ℤ) ∣ (K : ℤ) := ⟨Padic.valuation a, by linarith⟩
  exact hnd (Int.ofNat_dvd.mp hdvd)

/-- **Unramified Trace-Matrix Descent for the Sharpened Ax Bound (`N > 0`, `¬ (N ∣ K)`, general `δ`):** -/
theorem not_exists_norm_pow_eq_p_pow_of_smul_sub_le_delta_finite
    {k : Type*} [Field k] [CharP k p] [Fintype k]
    (ι : k →+* OFlat (p := p))
    {N K : ℕ} (hN : 0 < N) (hnd : ¬ (N ∣ K))
    {δ : ℝ} (hδ_pos : 0 < δ)
    (z : ℂ_[p]) (hnorm : ‖z‖ ^ N = ‖(p : ℂ_[p])‖ ^ K)
    (hδ_bound : (p : ℝ) ^ ((p : ℝ) / ((p : ℝ) - 1) ^ 2) * δ ≤ ‖z‖)
    (hgal : ∀ g : Gp p, (∀ x : k, g • ι x = ι x) → ‖g • z - z‖ ≤ δ) : False := by
  classical
  have : Fact p.Prime := ⟨hp.out⟩
  obtain ⟨fP, _, hcard⟩ := FiniteField.card k p
  let f : ℕ := fP.val
  have hf : 0 < f := fP.pos
  obtain ⟨frobG, hfrobG_frob⟩ := (isLocalGalois_padic (p := p)).frobenius_spec.1
  have hfrobG : IsFrob (intQpBar p) p frobG := by simpa [Selmer.residueCard_padic] using hfrobG_frob
  let : Algebra (ZMod p) k := ZMod.algebra k p
  have hfinrank : Module.finrank (ZMod p) k = f := by
    have h1 : Nat.card k = (Nat.card (ZMod p)) ^ Module.finrank (ZMod p) k :=
      Module.natCard_eq_pow_finrank (K := ZMod p) (V := k)
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ZMod.card p, hcard] at h1
    exact (Nat.pow_right_injective hp.out.two_le h1).symm
  let b : Module.Basis (Fin f) (ZMod p) k := (Module.finBasis (ZMod p) k).reindex (finCongr hfinrank)
  let Mk : Matrix (Fin f) (Fin f) k := Matrix.of fun j i => (b j) ^ (p ^ i.val)
  have hMk_det_ne : Mk.det ≠ 0 := by
    intro hdet0
    obtain ⟨c, hc_ne, hMc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    let Q : Polynomial k := ∑ i : Fin f, Polynomial.C (c i) * Polynomial.X ^ (p ^ i.val)
    have hQ_ne : Q ≠ 0 := by
      intro hQ0; apply hc_ne; funext i
      have hcoeff := congrArg (fun P : Polynomial k => P.coeff (p ^ i.val)) hQ0
      rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single i] at hcoeff
      · simpa [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] using hcoeff
      · intro i' _ hne
        have hpow_ne : p ^ i.val ≠ p ^ i'.val := fun heq =>
          hne (Fin.ext (Nat.pow_right_injective hp.out.two_le heq).symm)
        simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hpow_ne]
      · intro h; exact absurd (Finset.mem_univ i) h
    have hQ_deg : Q.natDegree ≤ p ^ (f - 1) := by
      refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
      rw [Finset.fold_max_le]; refine ⟨Nat.zero_le _, fun i _ => ?_⟩
      refine le_trans (Polynomial.natDegree_C_mul_le (c i) (Polynomial.X ^ (p ^ i.val))) ?_
      exact le_trans (Polynomial.natDegree_X_pow_le _) (Nat.pow_le_pow_right hp.out.pos (by omega))
    have hQ_eval : ∀ x : k, Q.eval x = ∑ i : Fin f, c i * x ^ (p ^ i.val) := fun x => by
      simp [Q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow]
    have hQ_zero_all : ∀ x : k, Q.eval x = 0 := by
      intro x
      have hrepr : x = ∑ j : Fin f, b.repr x j • b j := (b.sum_repr x).symm
      rw [hQ_eval, hrepr]
      have hpow_sum : ∀ (i : Fin f),
          (∑ j : Fin f, b.repr x j • b j) ^ (p ^ i.val) =
            ∑ j : Fin f, (algebraMap (ZMod p) k (b.repr x j)) * (b j) ^ (p ^ i.val) := by
        intro i
        have h1 : (∑ j : Fin f, b.repr x j • b j) ^ (p ^ i.val) =
            ∑ j : Fin f, (b.repr x j • b j) ^ (p ^ i.val) := by
          have := map_sum (iterateFrobenius k p i.val) (fun j => b.repr x j • b j) Finset.univ
          simpa [iterateFrobenius_def] using this
        rw [h1]; refine Finset.sum_congr rfl fun j _ => ?_
        rw [Algebra.smul_def, mul_pow]
        have hfix_zmod : ∀ n : ℕ, (algebraMap (ZMod p) k (b.repr x j)) ^ (p ^ n) =
            algebraMap (ZMod p) k (b.repr x j) := by
          intro n; induction n with
          | zero => simp
          | succ n ih => rw [pow_succ, pow_mul, ih, ← map_pow, ZMod.pow_card]
        rw [hfix_zmod i.val]
      simp_rw [hpow_sum, Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hrow : ∑ i : Fin f, (b j) ^ (p ^ i.val) * c i = 0 := congrFun hMc j
      calc ∑ i : Fin f, c i * (algebraMap (ZMod p) k (b.repr x j) * (b j) ^ (p ^ i.val))
          = algebraMap (ZMod p) k (b.repr x j) * ∑ i : Fin f, (b j) ^ (p ^ i.val) * c i := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        _ = 0 := by rw [hrow, mul_zero]
    have hroots : Fintype.card k ≤ Q.roots.card := by
      have hsub : (Finset.univ : Finset k).val ⊆ Q.roots := fun x _ =>
        (Polynomial.mem_roots hQ_ne).mpr (hQ_zero_all x)
      simpa using Multiset.card_le_card ((Multiset.le_iff_subset (Finset.univ : Finset k).nodup).mpr hsub)
    have hdeg_lt : Q.natDegree < Fintype.card k := by
      rw [hcard]; exact lt_of_le_of_lt hQ_deg (Nat.pow_lt_pow_right hp.out.one_lt (by omega))
    have := Polynomial.card_roots' Q; omega
  let e : Fin f → OC (p := p) := fun j => (ι (b j)).untilt
  let M : Matrix (Fin f) (Fin f) (OC (p := p)) := Matrix.of fun j i => (frobG ^ i.val) • e j
  have hM_entry : ∀ j i : Fin f, M j i = (ι ((b j) ^ (p ^ i.val))).untilt := fun j i => by
    simp only [M, e, Matrix.of_apply]
    rw [← untilt_smul_oflat_local (frobG ^ i.val) (ι (b j)),
      isFrob_pow_smul_oflat_of_finite_field ι hfrobG i.val (b j)]
  let resOC := IsLocalRing.residue (OC (p := p))
  have hp_mem_max : (p : OC (p := p)) ∈ IsLocalRing.maximalIdeal (OC (p := p)) := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu; obtain ⟨v, hv⟩ := hu.exists_right_inv
    have hmul : ‖(p : ℂ_[p])‖ * ‖((v : OC (p := p)) : ℂ_[p])‖ = 1 := by
      rw [← norm_mul]
      have hcast : (p : ℂ_[p]) * ((v : OC (p := p)) : ℂ_[p]) = 1 := by simpa using congrArg Subtype.val hv
      rw [hcast, norm_one]
    have hle1 : ‖((v : OC (p := p)) : ℂ_[p])‖ ≤ 1 := mem_valRingCp.mp v.2
    have hlt1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.mpr hp.out.one_lt)
    rw [norm_p_Cp_eq_inv] at hmul
    nlinarith [norm_nonneg ((v : OC (p := p)) : ℂ_[p]), inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) p)]
  let quotToRes : (OC (p := p) ⧸ Ideal.span {(p : OC (p := p))}) →+* IsLocalRing.ResidueField (OC (p := p)) :=
    Ideal.Quotient.lift (Ideal.span {(p : OC (p := p))}) resOC fun a ha => by
      rcases Ideal.mem_span_singleton.mp ha with ⟨q, rfl⟩
      rw [map_mul, (IsLocalRing.residue_eq_zero_iff _).mpr hp_mem_max, zero_mul]
  let phiRes : k →+* IsLocalRing.ResidueField (OC (p := p)) :=
    quotToRes.comp ((PreTilt.coeff 0 : OFlat (p := p) →+* _).comp ι)
  have hphiRes_eq : ∀ x : k, phiRes x = resOC ((ι x).untilt) := fun x => by
    change quotToRes ((ι x).coeff 0) = resOC ((ι x).untilt)
    rw [← OFlat.mk_untiltRoot 0 (ι x)]; rfl
  have hM_det_unit : IsUnit M.det := by
    by_contra hnu
    have hres0 : resOC M.det = 0 :=
      (IsLocalRing.residue_eq_zero_iff _).mpr ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
    have hmap : M.map resOC = Mk.map phiRes := by
      ext j i; simp only [M, Mk, Matrix.map_apply, Matrix.of_apply, hM_entry, map_pow, hphiRes_eq, e]
    have hdet_eq : resOC M.det = phiRes Mk.det := by
      rw [RingHom.map_det resOC M, RingHom.map_det phiRes Mk]
      change (M.map resOC).det = (Mk.map phiRes).det; rw [hmap]
    rw [hdet_eq] at hres0
    exact hMk_det_ne (phiRes.injective (hres0.trans (map_zero phiRes).symm))
  have hdet_norm : ‖((M.det : OC (p := p)) : ℂ_[p])‖ = 1 := by
    obtain ⟨v, hv⟩ := hM_det_unit.exists_right_inv
    have hle1 : ‖((M.det : OC (p := p)) : ℂ_[p])‖ ≤ 1 := mem_valRingCp.mp M.det.2
    have hle2 : ‖((v : OC (p := p)) : ℂ_[p])‖ ≤ 1 := mem_valRingCp.mp v.2
    have hmul : ‖((M.det : OC (p := p)) : ℂ_[p])‖ * ‖((v : OC (p := p)) : ℂ_[p])‖ = 1 := by
      rw [← norm_mul]
      have hcast : ((M.det : OC (p := p)) : ℂ_[p]) * ((v : OC (p := p)) : ℂ_[p]) = 1 := by
        simpa using congrArg Subtype.val hv
      rw [hcast, norm_one]
    nlinarith [norm_nonneg ((M.det : OC (p := p)) : ℂ_[p]), norm_nonneg ((v : OC (p := p)) : ℂ_[p])]
  let T : Fin f → ℂ_[p] := fun j => ∑ i : Fin f, ((M j i : OC (p := p)) : ℂ_[p]) * ((frobG ^ i.val) • z)
  have hT_le : ∀ j : Fin f, ‖T j‖ ≤ ‖z‖ := fun j => by
    refine le_trans (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg z) fun i _ => ?_) le_rfl
    rw [norm_mul, norm_smul_Cp]
    calc ‖((M j i : OC (p := p)) : ℂ_[p])‖ * ‖z‖
        ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right (mem_valRingCp.mp (M j i).2) (norm_nonneg z)
      _ = ‖z‖ := one_mul _
  let i0 : Fin f := ⟨0, hf⟩
  have hcramer : ((M.det : OC (p := p)) : ℂ_[p]) * z =
      ∑ j : Fin f, ((M.adjugate i0 j : OC (p := p)) : ℂ_[p]) * T j := by
    have hsum : ∑ j : Fin f, ((M.adjugate i0 j : OC (p := p)) : ℂ_[p]) * T j =
        ∑ i : Fin f, (((M.adjugate * M) i0 i : OC (p := p)) : ℂ_[p]) * ((frobG ^ i.val) • z) := by
      simp_rw [T, Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.mul_apply, AddSubmonoidClass.coe_finsetSum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_; push_cast; ring
    rw [hsum, Matrix.adjugate_mul, Finset.sum_eq_single i0]
    · simp [i0]
    · intro i _ hne; simp [Matrix.smul_apply, hne.symm]
    · intro h; exact absurd (Finset.mem_univ i0) h
  have hex_j0 : ∃ j₀ : Fin f, ‖T j₀‖ = ‖z‖ := by
    by_contra hnone; push Not at hnone
    have hlt_all : ∀ j : Fin f, ‖T j‖ < ‖z‖ := fun j => lt_of_le_of_ne (hT_le j) (hnone j)
    have hle_max : ‖z‖ ≤ (Finset.univ.image (fun j : Fin f => ‖T j‖)).max'
        (Finset.image_nonempty.mpr ⟨i0, Finset.mem_univ _⟩) := by
      set B := (Finset.univ.image (fun j : Fin f => ‖T j‖)).max'
        (Finset.image_nonempty.mpr ⟨i0, Finset.mem_univ _⟩)
      have hB_nonneg : 0 ≤ B := le_trans (norm_nonneg (T i0))
        (Finset.le_max' (Finset.univ.image (fun j : Fin f => ‖T j‖)) ‖T i0‖
          (Finset.mem_image_of_mem (fun j : Fin f => ‖T j‖) (Finset.mem_univ i0)))
      have h1 : ‖((M.det : OC (p := p)) : ℂ_[p]) * z‖ ≤ B := by
        rw [hcramer]
        refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hB_nonneg fun j _ => ?_
        rw [norm_mul]
        calc ‖((M.adjugate i0 j : OC (p := p)) : ℂ_[p])‖ * ‖T j‖
            ≤ 1 * ‖T j‖ := mul_le_mul_of_nonneg_right (mem_valRingCp.mp (M.adjugate i0 j).2) (norm_nonneg _)
          _ = ‖T j‖ := one_mul _
          _ ≤ B := Finset.le_max' (Finset.univ.image (fun j : Fin f => ‖T j‖)) ‖T j‖
              (Finset.mem_image_of_mem (fun j : Fin f => ‖T j‖) (Finset.mem_univ j))
      rwa [norm_mul, hdet_norm, one_mul] at h1
    obtain ⟨j1, _, hj1⟩ := Finset.mem_image.mp (Finset.max'_mem (Finset.univ.image (fun j : Fin f => ‖T j‖)) _)
    linarith [hlt_all j1]
  obtain ⟨j₀, hj₀_norm⟩ := hex_j0
  have hT_norm : ‖T j₀‖ ^ N = ‖(p : ℂ_[p])‖ ^ K := by rw [hj₀_norm, hnorm]
  have hT_gal : ∀ g : Gp p, ‖g • T j₀ - T j₀‖ ≤ δ := by
    intro g
    obtain ⟨m, hm⟩ := exists_isFrob_pow_eq_on_finite_field hf hcard ι hfrobG g
    let ePerm : Fin f ≃ Fin f :=
      { toFun := fun i => ⟨(m.val + i.val) % f, Nat.mod_lt _ hf⟩
        invFun := fun i => ⟨(f - m.val % f + i.val) % f, Nat.mod_lt _ hf⟩
        left_inv := fun i => Fin.ext (by
          dsimp only; have hi := i.isLt; have hm' := m.isLt; rw [Nat.mod_eq_of_lt hm']
          by_cases hsum : m.val + i.val < f
          · rw [Nat.mod_eq_of_lt hsum]
            have : f - m.val + (m.val + i.val) = f + i.val := by omega
            rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt hi]
          · have h1 : (m.val + i.val) % f = m.val + i.val - f := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
            rw [h1]
            have : f - m.val + (m.val + i.val - f) = i.val := by omega
            rw [this, Nat.mod_eq_of_lt hi])
        right_inv := fun i => Fin.ext (by
          dsimp only; have hi := i.isLt; have hm' := m.isLt; rw [Nat.mod_eq_of_lt hm']
          by_cases hsum : f - m.val + i.val < f
          · rw [Nat.mod_eq_of_lt hsum]
            have : m.val + (f - m.val + i.val) = f + i.val := by omega
            rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt hi]
          · have h1 : (f - m.val + i.val) % f = f - m.val + i.val - f := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
            rw [h1]
            have : m.val + (f - m.val + i.val - f) = i.val := by omega
            rw [this, Nat.mod_eq_of_lt hi]) }
    have hT_reind : T j₀ = ∑ i : Fin f, ((M j₀ (ePerm i) : OC (p := p)) : ℂ_[p]) * ((frobG ^ (ePerm i).val) • z) :=
      (Equiv.sum_comp ePerm (fun i => ((M j₀ i : OC (p := p)) : ℂ_[p]) * ((frobG ^ i.val) • z))).symm
    have hdiff : g • T j₀ - T j₀ =
        ∑ i : Fin f, (g • (((M j₀ i : OC (p := p)) : ℂ_[p]) * ((frobG ^ i.val) • z)) -
          ((M j₀ (ePerm i) : OC (p := p)) : ℂ_[p]) * ((frobG ^ (ePerm i).val) • z)) := by
      have h1 : g • T j₀ = ∑ i : Fin f, g • (((M j₀ i : OC (p := p)) : ℂ_[p]) * ((frobG ^ i.val) • z)) :=
        Finset.smul_sum
      rw [h1, hT_reind, ← Finset.sum_sub_distrib]
    rw [hdiff]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hδ_pos.le fun i _ => ?_
    let h : Gp p := (frobG ^ (ePerm i).val)⁻¹ * (g * frobG ^ i.val)
    have hh_fix : ∀ x : k, h • ι x = ι x := by
      intro x
      have h1 : (g * frobG ^ i.val) • ι x = (frobG ^ (ePerm i).val) • ι x := by
        rw [mul_smul, isFrob_pow_smul_oflat_of_finite_field ι hfrobG i.val x, hm,
          isFrob_pow_smul_oflat_of_finite_field ι hfrobG m.val,
          isFrob_pow_smul_oflat_of_finite_field ι hfrobG (ePerm i).val, ← pow_mul, ← pow_add]
        have hq : p ^ (m.val + i.val) = p ^ (ePerm i).val * (p ^ f) ^ ((m.val + i.val) / f) := by
          rw [← pow_mul, ← pow_add]; congr 1
          have hdiv := Nat.div_add_mod (m.val + i.val) f
          change m.val + i.val = (m.val + i.val) % f + f * ((m.val + i.val) / f); omega
        congr 1; rw [add_comm i.val m.val, hq, pow_mul]
        have hxpf : ∀ n : ℕ, (x ^ (p ^ (ePerm i).val)) ^ ((p ^ f) ^ n) = x ^ (p ^ (ePerm i).val) := by
          intro n; induction n with
          | zero => simp
          | succ n ih =>
            rw [pow_succ, pow_mul, ih]
            have hcf := FiniteField.pow_card (x ^ (p ^ (ePerm i).val))
            rwa [hcard] at hcf
        exact hxpf ((m.val + i.val) / f)
      dsimp only [h]; rw [mul_smul, h1, inv_smul_smul]
    have hgh : g * frobG ^ i.val = frobG ^ (ePerm i).val * h := by dsimp only [h]; group
    have hM_act : g • ((M j₀ i : OC (p := p)) : ℂ_[p]) = ((M j₀ (ePerm i) : OC (p := p)) : ℂ_[p]) := by
      have h1 : g • M j₀ i = M j₀ (ePerm i) := by
        simp only [M, Matrix.of_apply]
        rw [← mul_smul, hgh, mul_smul]; congr 1; dsimp only [e]
        rw [← untilt_smul_oflat_local h (ι (b j₀)), hh_fix (b j₀)]
      exact congrArg Subtype.val h1
    have hterm : g • (((M j₀ i : OC (p := p)) : ℂ_[p]) * ((frobG ^ i.val) • z)) -
        ((M j₀ (ePerm i) : OC (p := p)) : ℂ_[p]) * ((frobG ^ (ePerm i).val) • z) =
        ((M j₀ (ePerm i) : OC (p := p)) : ℂ_[p]) * ((frobG ^ (ePerm i).val) • (h • z - z)) := by
      rw [smul_mul', hM_act, ← mul_smul, hgh, mul_smul, smul_sub, mul_sub]
    rw [hterm, norm_mul, norm_smul_Cp]
    calc ‖((M j₀ (ePerm i) : OC (p := p)) : ℂ_[p])‖ * ‖h • z - z‖
        ≤ 1 * δ := mul_le_mul (mem_valRingCp.mp (M j₀ (ePerm i)).2) (hgal h hh_fix) (norm_nonneg _) zero_le_one
      _ = δ := one_mul _
  exact not_exists_norm_pow_eq_p_pow_of_smul_sub_le_delta hN hnd hδ_pos (T j₀) hT_norm
    (hj₀_norm ▸ hδ_bound) hT_gal

omit hp in
/-- Auxiliary real-exponent inequality for `not_exists_twisted_norm_pow_of_smul_sub_le_finite`. -/
private lemma twisted_ax_real_bound (hp5 : 5 ≤ p) (m A s K : ℕ)
    (hs : s < p - 1) (hA_lt : A < p ^ (m + 1))
    (hK_eq : K * (p - 1) = A * (p - 1) + s + (p - 1 - s) * p ^ (m + 1))
    (hgap : p ^ (m + 2) ≤ ((p - 1) * (p ^ (m + 1) - A) - s) * (p - 1)) :
    (p : ℝ) / ((p : ℝ) - 1) ^ 2 + (-1 + -(1 : ℝ) / ((p : ℝ) - 1) * ((p - 1 - s : ℕ) : ℝ)) ≤
      -((K : ℝ) / ((p ^ (m + 1) : ℕ) : ℝ)) := by
  have hp_r : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hpm1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hN_pos : (0 : ℝ) < ((p ^ (m + 1) : ℕ) : ℝ) := Nat.cast_pos.mpr (pow_pos (by omega) _)
  have hpm1_cast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
  have hpm1s_cast : ((p - 1 - s : ℕ) : ℝ) = (p : ℝ) - 1 - (s : ℝ) := by
    rw [Nat.cast_sub (by omega), hpm1_cast]
  have hK_cast : (K : ℝ) * ((p : ℝ) - 1) =
      (A : ℝ) * ((p : ℝ) - 1) + (s : ℝ) + ((p : ℝ) - 1 - (s : ℝ)) * ((p ^ (m + 1) : ℕ) : ℝ) := by
    have h1 : (K : ℝ) * ((p - 1 : ℕ) : ℝ) =
        (A : ℝ) * ((p - 1 : ℕ) : ℝ) + (s : ℝ) + ((p - 1 - s : ℕ) : ℝ) * ((p ^ (m + 1) : ℕ) : ℝ) := by
      exact_mod_cast hK_eq
    rwa [hpm1_cast, hpm1s_cast] at h1
  have hgap_r : (p : ℝ) * ((p ^ (m + 1) : ℕ) : ℝ) ≤
      (((p : ℝ) - 1) * (((p ^ (m + 1) : ℕ) : ℝ) - (A : ℝ)) - (s : ℝ)) * ((p : ℝ) - 1) := by
    have h1 : ((p ^ (m + 2) : ℕ) : ℝ) ≤ ((((p - 1) * (p ^ (m + 1) - A) - s) * (p - 1) : ℕ) : ℝ) := by
      exact_mod_cast hgap
    have hsub1 : s ≤ (p - 1) * (p ^ (m + 1) - A) := le_of_lt (by
      have h1' : 1 ≤ p ^ (m + 1) - A := by omega
      calc s < p - 1 := hs
        _ = (p - 1) * 1 := (mul_one _).symm
        _ ≤ (p - 1) * (p ^ (m + 1) - A) := Nat.mul_le_mul_left _ h1')
    have hpow2 : ((p ^ (m + 2) : ℕ) : ℝ) = (p : ℝ) * ((p ^ (m + 1) : ℕ) : ℝ) := by
      rw [show p ^ (m + 2) = p * p ^ (m + 1) by rw [show m + 2 = (m + 1) + 1 by omega, _root_.pow_succ'],
        Nat.cast_mul]
    rw [hpow2, Nat.cast_mul, Nat.cast_sub hsub1, Nat.cast_mul, Nat.cast_sub hA_lt.le, hpm1_cast] at h1
    exact h1
  rw [hpm1s_cast]
  have hdiff_eq : -((K : ℝ) / ((p ^ (m + 1) : ℕ) : ℝ)) -
      (-1 + -(1 : ℝ) / ((p : ℝ) - 1) * ((p : ℝ) - 1 - (s : ℝ))) =
      (((p : ℝ) - 1) * (((p ^ (m + 1) : ℕ) : ℝ) - (A : ℝ)) - (s : ℝ)) /
        (((p ^ (m + 1) : ℕ) : ℝ) * ((p : ℝ) - 1)) := by
    field_simp [hN_pos.ne', hpm1_pos.ne']
    linear_combination -hK_cast
  have hle_div : (p : ℝ) / ((p : ℝ) - 1) ^ 2 ≤
      (((p : ℝ) - 1) * (((p ^ (m + 1) : ℕ) : ℝ) - (A : ℝ)) - (s : ℝ)) /
        (((p ^ (m + 1) : ℕ) : ℝ) * ((p : ℝ) - 1)) := by
    rw [div_le_div_iff₀ (pow_pos hpm1_pos 2) (mul_pos hN_pos hpm1_pos)]
    nlinarith
  linarith

/-- Auxiliary: algebraic norm bound for `g • (z * ϖ^e) - z * ϖ^e`. -/
private lemma norm_smul_mul_pow_sub_le_Cp {g : Gp p} {z w η χ : ℂ_[p]} {s e : ℕ} {δ₀ : ℝ}
    (hη1 : ‖η‖ = 1) (hχ1 : ‖χ‖ ≤ 1) (hz1 : ‖z‖ ≤ 1) (hδ₀ : 0 ≤ δ₀)
    (hηχ : ‖η - χ‖ ≤ δ₀) (hη_inv : η ^ e * η ^ s = 1)
    (hw : g • w = η * w) (hz : ‖g • z - χ ^ s * z‖ ≤ δ₀) :
    ‖g • (z * w ^ e) - z * w ^ e‖ ≤ δ₀ * ‖w‖ ^ e := by
  have hfac : ∀ n : ℕ, ∃ S : ℂ_[p], ‖S‖ ≤ 1 ∧ η ^ n - χ ^ n = (η - χ) * S := by
    intro n; induction n with
    | zero => exact ⟨0, by simp, by simp⟩
    | succ n ih =>
      obtain ⟨S, hS_le, hS_eq⟩ := ih
      refine ⟨η ^ n + χ * S, ?_, by linear_combination χ * hS_eq⟩
      refine le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le ?_ ?_)
      · rw [norm_pow, hη1, one_pow]
      · rw [norm_mul]; exact le_trans (mul_le_mul hχ1 hS_le (norm_nonneg _) zero_le_one) (by norm_num)
  obtain ⟨S, hS_le, hS_eq⟩ := hfac s
  have hpow_le : ‖η ^ s - χ ^ s‖ ≤ δ₀ := by
    rw [hS_eq, norm_mul]
    calc ‖η - χ‖ * ‖S‖ ≤ δ₀ * 1 := mul_le_mul hηχ hS_le (norm_nonneg _) hδ₀
      _ = δ₀ := mul_one _
  have hgz_η : ‖g • z - η ^ s * z‖ ≤ δ₀ := by
    rw [show g • z - η ^ s * z = (g • z - χ ^ s * z) - (η ^ s - χ ^ s) * z by ring]
    refine le_trans (norm_sub_le_max_Cp _ _) (max_le hz ?_)
    rw [norm_mul]
    calc ‖η ^ s - χ ^ s‖ * ‖z‖ ≤ δ₀ * 1 := mul_le_mul hpow_le hz1 (norm_nonneg _) hδ₀
      _ = δ₀ := mul_one _
  have hsplit : g • (z * w ^ e) - z * w ^ e = η ^ e * w ^ e * (g • z - η ^ s * z) := by
    rw [smul_mul', smul_pow', hw, mul_pow]
    calc (g • z) * (η ^ e * w ^ e) - z * w ^ e
        = η ^ e * w ^ e * (g • z) - (η ^ e * η ^ s) * (z * w ^ e) := by rw [hη_inv, one_mul]; ring
      _ = η ^ e * w ^ e * (g • z - η ^ s * z) := by ring
  rw [hsplit, norm_mul, norm_mul, norm_pow, norm_pow, hη1, one_pow, one_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right hgz_η (pow_nonneg (norm_nonneg _) _)

/-- **Unified Twisted Ax 1970 Obstruction (`5 ≤ p`, any Finite Field `k`, any `m ≥ 0`):** -/
theorem not_exists_twisted_norm_pow_of_smul_sub_le_finite
    (hp5 : 5 ≤ p)
    {k : Type*} [Field k] [CharP k p] [Fintype k]
    (ι : k →+* OFlat (p := p))
    (m : ℕ) {A s : ℕ} (hs : s < p - 1) (hA_lt : A < p ^ (m + 1))
    (hA_ne : A ≠ s * ∑ i ∈ Finset.range (m + 1), p ^ i)
    (hgap : p ^ (m + 2) ≤ ((p - 1) * (p ^ (m + 1) - A) - s) * (p - 1))
    (z : ℂ_[p]) (hnorm : ‖z‖ ^ (p ^ (m + 1) * (p - 1)) = ‖(p : ℂ_[p])‖ ^ (A * (p - 1) + s))
    (hgal : ∀ g : Gp p, (∀ x : k, g • ι x = ι x) →
      ‖g • z - ((((cyclotomicGp (p := p) g : ℤ_[p]) : ℚ_[p]) : ℂ_[p]) ^ s) * z‖ ≤ ‖(p : ℂ_[p])‖) :
    False := by
  have : Fact p.Prime := ⟨hp.out⟩
  obtain ⟨ϖ, _, hϖ_norm, hϖ_gal⟩ := exists_pi_cyc_pow_p_sub_one (p := p) (by omega)
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.out.pos
  have hp_norm_pos : 0 < ‖(p : ℂ_[p])‖ := by rw [norm_p_Cp_eq_inv]; positivity
  have hϖ_norm_pos : 0 < ‖(ϖ : ℂ_[p])‖ := by
    by_contra hle; push Not at hle
    have h0 : ‖(ϖ : ℂ_[p])‖ = 0 := le_antisymm hle (norm_nonneg _)
    rw [h0, zero_pow (by omega : p - 1 ≠ 0)] at hϖ_norm; linarith
  have hpm1_ne_nat : p - 1 ≠ 0 := by omega
  have hpm1_pos_real : (0 : ℝ) < (p : ℝ) - 1 := by
    have hp_r : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
    linarith
  have hz_le1 : ‖z‖ ≤ 1 := by
    by_contra hgt; push Not at hgt
    have h1 : 1 < ‖z‖ ^ (p ^ (m + 1) * (p - 1)) :=
      one_lt_pow₀ hgt (mul_ne_zero (pow_ne_zero _ hp.out.ne_zero) hpm1_ne_nat)
    have h2 : ‖(p : ℂ_[p])‖ ^ (A * (p - 1) + s) ≤ 1 :=
      pow_le_one₀ (norm_nonneg _) (by rw [norm_p_Cp_eq_inv]; exact inv_le_one_of_one_le₀ (by exact_mod_cast hp.out.one_lt.le))
    linarith
  set q : ℕ := ∑ i ∈ Finset.range (m + 1), p ^ i
  have hq_mul : q * (p - 1) + 1 = p ^ (m + 1) := by
    have hgeom : (p - 1) * q = p ^ (m + 1) - 1 := by
      zify [show 1 ≤ p by omega, show 1 ≤ p ^ (m + 1) by exact Nat.one_le_pow _ _ hp.out.pos]
      dsimp only [q]; push_cast; rw [mul_comm, geom_sum_mul]
    have h1 : 1 ≤ p ^ (m + 1) := Nat.one_le_pow _ _ hp.out.pos
    rw [mul_comm] at hgeom; omega
  have hsq_lt : s * q < p ^ (m + 1) := by
    have h1 : s * q ≤ (p - 1) * q := Nat.mul_le_mul_right q (by omega)
    rw [mul_comm (p - 1) q] at h1; omega
  let N : ℕ := p ^ (m + 1)
  let K : ℕ := A + N - s * q
  have hN_pos : 0 < N := pow_pos hp.out.pos _
  have hnd : ¬ (N ∣ K) := by
    intro ⟨t, ht⟩
    have hK_lt : K < 2 * N := by dsimp only [K, N]; omega
    have hK_pos : 0 < K := by dsimp only [K, N]; omega
    have ht1 : t = 1 := by
      have hmul : t * N = K := by rw [mul_comm]; exact ht.symm
      rcases lt_trichotomy t 1 with h0 | rfl | h2
      · have ht0 : t = 0 := by omega
        rw [ht0, zero_mul] at hmul; omega
      · rfl
      · have : 2 * N ≤ t * N := Nat.mul_le_mul_right N h2
        omega
    rw [ht1, mul_one] at ht
    exact hA_ne (by dsimp only [K, N] at ht; omega)
  have hK_eq : K * (p - 1) = A * (p - 1) + s + (p - 1 - s) * p ^ (m + 1) := by
    dsimp only [K, N]
    have h1 : (A + p ^ (m + 1) - s * q) * (p - 1) + s * (q * (p - 1)) =
        (A + p ^ (m + 1)) * (p - 1) := by
      rw [← mul_assoc, ← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    have h2 : s * (q * (p - 1)) + s = s * p ^ (m + 1) := by
      rw [← hq_mul, mul_add, mul_one]
    have h3 : (p - 1 - s) * p ^ (m + 1) + s * p ^ (m + 1) = (p - 1) * p ^ (m + 1) := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    have h4 : (A + p ^ (m + 1)) * (p - 1) = A * (p - 1) + (p - 1) * p ^ (m + 1) := by ring
    omega
  let z' : ℂ_[p] := z * (ϖ : ℂ_[p]) ^ (p - 1 - s)
  let δ : ℝ := ‖(p : ℂ_[p])‖ * ‖(ϖ : ℂ_[p])‖ ^ (p - 1 - s)
  have hδ_pos : 0 < δ := mul_pos hp_norm_pos (pow_pos hϖ_norm_pos _)
  have hz'_norm : ‖z'‖ ^ N = ‖(p : ℂ_[p])‖ ^ K := by
    have hpow_pm1 : (‖z'‖ ^ N) ^ (p - 1) = (‖(p : ℂ_[p])‖ ^ K) ^ (p - 1) := by
      dsimp only [z', N]
      rw [norm_mul, norm_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul,
        hnorm, show (p - 1 - s) * (p ^ (m + 1) * (p - 1)) = (p - 1) * ((p - 1 - s) * p ^ (m + 1)) by ring,
        pow_mul, hϖ_norm, ← pow_add, ← pow_mul, hK_eq]
    exact eq_of_pow_eq_of_nonneg (pow_nonneg (norm_nonneg _) _) (pow_nonneg (norm_nonneg _) _) hpm1_ne_nat hpow_pm1
  have hϖ_rpow : ‖(ϖ : ℂ_[p])‖ = (p : ℝ) ^ (-(1 : ℝ) / ((p : ℝ) - 1)) := by
    have h1 : ‖(ϖ : ℂ_[p])‖ ^ (p - 1) = ((p : ℝ) ^ (-(1 : ℝ) / ((p : ℝ) - 1))) ^ (p - 1) := by
      rw [hϖ_norm, norm_p_Cp_eq_inv, ← Real.rpow_natCast ((p : ℝ) ^ _), ← Real.rpow_mul hp_pos.le]
      have hpm1_cast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
      rw [hpm1_cast, div_mul_cancel₀ _ hpm1_pos_real.ne', Real.rpow_neg_one]
    exact eq_of_pow_eq_of_nonneg (norm_nonneg _) (Real.rpow_nonneg hp_pos.le _) hpm1_ne_nat h1
  have hz'_rpow : ‖z'‖ = (p : ℝ) ^ (-((K : ℝ) / (N : ℝ))) := by
    have hN_pos_r : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
    have h1 : ‖z'‖ ^ N = ((p : ℝ) ^ (-((K : ℝ) / (N : ℝ)))) ^ N := by
      rw [hz'_norm, norm_p_Cp_eq_inv, inv_pow, ← Real.rpow_natCast ((p : ℝ) ^ _),
        ← Real.rpow_mul hp_pos.le, neg_mul, div_mul_cancel₀ _ hN_pos_r.ne', Real.rpow_neg hp_pos.le,
        Real.rpow_natCast]
    exact eq_of_pow_eq_of_nonneg (norm_nonneg _) (Real.rpow_nonneg hp_pos.le _) (Nat.ne_of_gt hN_pos) h1
  have hδ_bound : (p : ℝ) ^ ((p : ℝ) / ((p : ℝ) - 1) ^ 2) * δ ≤ ‖z'‖ := by
    dsimp only [δ]
    rw [norm_p_Cp_eq_inv, hϖ_rpow, ← Real.rpow_natCast ((p : ℝ) ^ _), ← Real.rpow_mul hp_pos.le,
      ← Real.rpow_neg_one (p : ℝ), ← Real.rpow_add hp_pos, ← Real.rpow_add hp_pos, hz'_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hp.out.one_lt.le)
      (twisted_ax_real_bound hp5 m A s K hs hA_lt hK_eq hgap)
  have hz'_gal : ∀ g : Gp p, (∀ x : k, g • ι x = ι x) → ‖g • z' - z'‖ ≤ δ := by
    intro g hg
    obtain ⟨η, hη_pow, hη_norm, hη_mul, hη_p⟩ := hϖ_gal g
    have hχ_le1 : ‖(((cyclotomicGp (p := p) g : ℤ_[p]) : ℚ_[p]) : ℂ_[p])‖ ≤ 1 := by
      have h1 : ‖((cyclotomicGp (p := p) g : ℤ_[p]) : ℚ_[p])‖ =
          ‖(((cyclotomicGp (p := p) g : ℤ_[p]) : ℚ_[p]) : ℂ_[p])‖ := (norm_algebraMap' ℂ_[p] _).symm
      rw [← h1]; exact PadicInt.norm_le_one _
    have hη_inv : η ^ (p - 1 - s) * η ^ s = 1 := by
      rw [← pow_add, Nat.sub_add_cancel (by omega), hη_pow]
    exact norm_smul_mul_pow_sub_le_Cp hη_norm hχ_le1 hz_le1 (norm_nonneg _) hη_p hη_inv hη_mul (hgal g hg)
  exact not_exists_norm_pow_eq_p_pow_of_smul_sub_le_delta_finite ι hN_pos hnd hδ_pos z' hz'_norm hδ_bound hz'_gal

end TwistedAxBound

/-! ============================================================================================
## Section 2: `hExt1_CR` for all Weights (`s < p - 1`, Including Straddling)
============================================================================================ -/

section UnconditionalCR

variable {p : ℕ} [hp : ThePrime p]

/-- Auxiliary: if `u ∈ Acris` is a unit and `u = Acris.ofAinf uA + z` with `z ∈ Acris.pdFil p`,
then `WittVector.constantCoeff uA` is a unit in `OFlat`. -/
private lemma isUnit_constantCoeff_of_acris_isUnit
    {u : Acris (p := p)} (hu : IsUnit u) {uA : Ainf (p := p)} {zu : Acris (p := p)}
    (hzu : zu ∈ Acris.pdFil (p := p) p) (hu_eq : u = Acris.ofAinf uA + zu) :
    IsUnit (WittVector.constantCoeff uA) := by
  have : Fact p.Prime := ⟨hp.out⟩
  obtain ⟨uinv, huinv⟩ := hu.exists_right_inv
  obtain ⟨vA, zv, hzv, hv_eq⟩ := Acris.exists_ofAinf_add_mem_pdFil uinv
  have h1 : (p : Acris (p := p)) ∣
      Acris.ofAinf (uA * vA - 1) + (Acris.ofAinf uA * zv + zu * Acris.ofAinf vA + zu * zv) := by
    have h0 : Acris.ofAinf (uA * vA - 1) + (Acris.ofAinf uA * zv + zu * Acris.ofAinf vA + zu * zv) = 0 := by
      have hm : Acris.ofAinf (uA * vA - 1) = Acris.ofAinf uA * Acris.ofAinf vA - 1 := by
        rw [map_sub, map_mul, map_one]
      rw [hm]
      have hmul : (Acris.ofAinf uA + zu) * (Acris.ofAinf vA + zv) = 1 := by rw [← hu_eq, ← hv_eq, huinv]
      linear_combination hmul
    rw [h0]; exact dvd_zero _
  have hz_mem : Acris.ofAinf uA * zv + zu * Acris.ofAinf vA + zu * zv ∈ Acris.pdFil (p := p) p :=
    Submodule.add_mem _ (Submodule.add_mem _ (Ideal.mul_mem_left _ _ hzv)
      (Ideal.mul_mem_right _ _ hzu)) (Ideal.mul_mem_right _ _ hzu)
  have hdvd := Acris.xi_pow_p_dvd_constantCoeff_of_mem_p_add_pdFil_p hz_mem h1
  rw [map_sub, map_mul, map_one] at hdvd
  rcases hdvd with ⟨q, hq⟩
  have hnorm_lt : ‖(((WittVector.constantCoeff uA * WittVector.constantCoeff vA - 1).untilt : OC (p := p)) : ℂ_[p])‖ < 1 := by
    rw [hq, map_mul, map_pow]
    have hcast : ((((WittVector.constantCoeff (xi (p := p))).untilt ^ p * q.untilt : OC (p := p)) : ℂ_[p])) =
        (((WittVector.constantCoeff (xi (p := p))).untilt : OC (p := p)) : ℂ_[p]) ^ p * ((q.untilt : OC (p := p)) : ℂ_[p]) := by
      push_cast; rfl
    rw [hcast, norm_mul, norm_pow, norm_untilt_constantCoeff_xi]
    have hlt1 : ‖(p : ℂ_[p])‖ < 1 := by
      rw [norm_p_Cp_eq_inv]; exact inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.mpr hp.out.one_lt)
    calc ‖(p : ℂ_[p])‖ ^ p * ‖((q.untilt : OC (p := p)) : ℂ_[p])‖
        ≤ ‖(p : ℂ_[p])‖ ^ p * 1 := mul_le_mul_of_nonneg_left (mem_valRingCp.mp q.untilt.2) (pow_nonneg (norm_nonneg _) _)
      _ = ‖(p : ℂ_[p])‖ ^ p := mul_one _
      _ < 1 := pow_lt_one₀ (norm_nonneg _) hlt1 hp.out.ne_zero
  by_contra hnu
  have hnu_prod : ¬ IsUnit (WittVector.constantCoeff uA * WittVector.constantCoeff vA) :=
    fun h => hnu (isUnit_of_mul_isUnit_left h)
  have hunit_sub : IsUnit (WittVector.constantCoeff uA * WittVector.constantCoeff vA - 1) := by
    have h1 := IsLocalRing.isUnit_one_sub_self_of_mem_nonunits _ hnu_prod
    have hneg : WittVector.constantCoeff uA * WittVector.constantCoeff vA - 1 =
        -(1 - WittVector.constantCoeff uA * WittVector.constantCoeff vA) := by ring
    rw [hneg]; exact h1.neg
  linarith [norm_untilt_eq_one_of_isUnit hunit_sub]

/-- Auxiliary: `Acris.tPrim ^ s = Acris.ofAinf tA + z_t` (`z_t ∈ Acris.pdFil p`) with
`‖(constantCoeff tA).untilt‖ ^ (p - 1) = ‖p‖ ^ (s * p)`. -/
private lemma exists_tPrim_pow_decomp (s : ℕ) :
    ∃ (tA : Ainf (p := p)) (zt : Acris (p := p)),
      zt ∈ Acris.pdFil (p := p) p ∧
      Acris.tPrim (p := p) ^ s = Acris.ofAinf tA + zt ∧
      ‖(((WittVector.constantCoeff tA).untilt : OC (p := p)) : ℂ_[p])‖ ^ (p - 1) =
        ‖(p : ℂ_[p])‖ ^ (s * p) := by
  have : Fact p.Prime := ⟨hp.out⟩
  obtain ⟨ut, hut⟩ := Acris.associated_mu_tPrim (p := p)
  obtain ⟨uA, zu, hzu, hu_eq⟩ := Acris.exists_ofAinf_add_mem_pdFil (ut.val ^ s)
  have huA_unit : IsUnit (WittVector.constantCoeff uA) :=
    isUnit_constantCoeff_of_acris_isUnit (ut.isUnit.pow s) hzu hu_eq
  refine ⟨mu (p := p) ^ s * uA, Acris.ofAinf (mu (p := p) ^ s) * zu,
    Ideal.mul_mem_left _ _ hzu, ?_, ?_⟩
  · rw [← hut, mul_pow, hu_eq, map_mul, map_pow, mul_add]
  · have hcc_mu : WittVector.constantCoeff (mu (p := p)) = (WittVector.constantCoeff (tau (p := p))) ^ p := by
      rw [← frobEnd_tau, constantCoeff_frobEnd]
    have htau_norm : ‖(((WittVector.constantCoeff (tau (p := p))).untilt : OC (p := p)) : ℂ_[p])‖ ^ (p - 1) =
        ‖(p : ℂ_[p])‖ := by
      rw [← norm_pow]
      have h1 : (((WittVector.constantCoeff (tau (p := p))).untilt : OC (p := p)) : ℂ_[p]) ^ (p - 1) =
          (((WittVector.constantCoeff (xi (p := p))).untilt : OC (p := p)) : ℂ_[p]) := by
        rw [(constantCoeff_xi_eq_pow_tau (p := p)).1, map_pow]; push_cast; rfl
      rw [h1, norm_untilt_constantCoeff_xi]
    rw [map_mul, map_pow, hcc_mu, ← pow_mul, mul_comm p s, map_mul, map_pow]
    have hcast : ((((WittVector.constantCoeff (tau (p := p))).untilt ^ (s * p) *
        (WittVector.constantCoeff uA).untilt : OC (p := p)) : ℂ_[p])) =
        (((WittVector.constantCoeff (tau (p := p))).untilt : OC (p := p)) : ℂ_[p]) ^ (s * p) *
        (((WittVector.constantCoeff uA).untilt : OC (p := p)) : ℂ_[p]) := by push_cast; rfl
    rw [hcast, norm_mul, norm_pow, norm_untilt_eq_one_of_isUnit huA_unit, mul_one,
      ← pow_mul, mul_comm (s * p) (p - 1), pow_mul, htau_norm]

/-- Auxiliary: `Acris.pdFil r` decomposition `x = Acris.ofAinf (xi^r * b) + y` (`y ∈ pdFil p`). -/
lemma acris_pdFil_decomp_xi_pow_o1 {r : ℕ} (hr : r < p - 1)
    {x : Acris (p := p)} (hx : x ∈ Acris.pdFil (p := p) r) :
    ∃ (b : Ainf (p := p)) (y : Acris (p := p)),
      y ∈ Acris.pdFil (p := p) p ∧ x = Acris.ofAinf (xi (p := p) ^ r * b) + y := by
  obtain ⟨a, y, hy_pd, hx_eq⟩ := Acris.exists_ofAinf_add_mem_pdFil x
  have hy_r : y ∈ Acris.pdFil (p := p) r := Acris.pdFil_antitone (by omega) hy_pd
  have ha_pd : Acris.ofAinf a ∈ Acris.pdFil (p := p) r := by
    have := Submodule.sub_mem _ hx hy_r; rwa [hx_eq, add_sub_cancel_right] at this
  have hdvd_bdr : (algebraMap Ainf BdRPlus (xi (p := p))) ^ r ∣ algebraMap Ainf BdRPlus a := by
    simpa [Acris.fil, Ideal.mem_comap, Ideal.mem_span_singleton, Acris.toBdRPlus_ofAinf] using
      Acris.pdFil_le_fil r ha_pd
  have hdvd_bplus : (algebraMap Ainf BPlus (xi (p := p))) ^ r ∣ algebraMap Ainf BPlus a := by
    rw [IsScalarTower.algebraMap_apply Ainf BPlus BdRPlus] at hdvd_bdr
    exact BdRPlus.xi_pow_dvd_iff.mp hdvd_bdr
  obtain ⟨b, rfl⟩ : xi (p := p) ^ r ∣ a := xi_pow_dvd_of_algebraMap_BPlus_dvd hdvd_bplus
  exact ⟨b, y, hy_pd, hx_eq⟩

/-- Auxiliary: `OFlat` `untiltRoot 1` lemmas (matching `O1MixedWeightExt1`). -/
private lemma untiltRoot_one_pow_o1 (w : OFlat (p := p)) :
    (w.untiltRoot 1 : OC (p := p)) ^ p = w.untilt := by
  have : Fact p.Prime := ⟨hp.out⟩
  change (PreTilt.untilt ((frobeniusEquiv (PreTilt (OC (p := p)) p) p).symm w)) ^ p = PreTilt.untilt w
  rw [← map_pow]; congr 1
  exact (frobeniusEquiv (PreTilt (OC (p := p)) p) p).apply_symm_apply w

private lemma coeff_one_smul_oflat_o1 (g : Gp p) (w : OFlat (p := p)) :
    Ideal.Quotient.mk (Ideal.span {(p : OC (p := p))}) (g • w.untiltRoot 1) = (g • w).coeff 1 := by
  have : Fact p.Prime := ⟨hp.out⟩
  have hsm : g • w = tiltMap (MulSemiringAction.toRingHom (Gp p) (OC (p := p)) g) w := pow_one _
  exact ((congrArg (fun y : OFlat (p := p) => y.coeff 1) hsm).trans
    (coeff_tiltMap _ (w.mk_untiltRoot 1)).symm).symm

private lemma xi_constantCoeff_p_coeff_one_o1 :
    ((WittVector.constantCoeff (xi (p := p))) ^ p).coeff 1 = 0 := by
  have : Fact p.Prime := ⟨hp.out⟩
  have h1 : ((WittVector.constantCoeff (xi (p := p))) ^ p).coeff 1 =
      (WittVector.constantCoeff (xi (p := p))).coeff 0 := by
    rw [map_pow, PreTilt.coeff_pow_p]
  rw [h1, ← OFlat.mk_untiltRoot 0, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  obtain ⟨u, hu⟩ := associated_p_xi_sub_teichmuller (p := p)
  have hth := congrArg (theta (p := p)) hu
  rw [map_mul, map_natCast, map_sub, theta_xi, zero_sub, theta_teichmuller] at hth
  refine ⟨-theta u.val, ?_⟩
  change PreTilt.untilt (WittVector.constantCoeff (xi (p := p))) = (p : OC (p := p)) * (-theta u.val)
  linear_combination hth

/-- Auxiliary: `OFlat` norm-equality lemma for `a - b - c = ξ₀^p * q` when `‖a.untilt‖` dominates
or matches `‖c.untilt‖` or `‖b.untilt‖`. -/
private lemma norm_untilt_eq_of_oflat_sub_eq {x y : OFlat (p := p)}
    (hlt : ‖(((x - y).untilt : OC (p := p)) : ℂ_[p])‖ < ‖((y.untilt : OC (p := p)) : ℂ_[p])‖) :
    ‖((x.untilt : OC (p := p)) : ℂ_[p])‖ = ‖((y.untilt : OC (p := p)) : ℂ_[p])‖ := by
  have : Fact p.Prime := ⟨hp.out⟩
  -- In `OFlat` (which is a valuation ring), `x = y + (x - y)` and `v(x - y) > v(y)` implies `y ∣ x - y`,
  -- so `x = y * (1 + q)` with `q` in the maximal ideal, hence `1 + q` is a unit.
  have hy_ne : y ≠ 0 := by
    intro h0; rw [h0, sub_zero] at hlt
    have h0u : ((0 : OFlat (p := p)).untilt : OC (p := p)) = 0 := by
      rw [← theta_teichmuller, WittVector.teichmuller_zero, map_zero]
    rw [h0u, ZeroMemClass.coe_zero, norm_zero] at hlt
    linarith [norm_nonneg ((x.untilt : OC (p := p)) : ℂ_[p])]
  have hdiv : y ∣ (x - y) := by
    rcases ValuationRing.dvd_total y (x - y) with h | ⟨q, hq⟩
    · exact h
    · exfalso
      have hnorm : ‖((y.untilt : OC (p := p)) : ℂ_[p])‖ ≤ ‖(((x - y).untilt : OC (p := p)) : ℂ_[p])‖ := by
        conv_lhs => rw [hq, map_mul]
        have hcast : ((((x - y).untilt * q.untilt : OC (p := p)) : ℂ_[p])) =
            (((x - y).untilt : OC (p := p)) : ℂ_[p]) * ((q.untilt : OC (p := p)) : ℂ_[p]) := by push_cast; rfl
        rw [hcast, norm_mul]
        calc ‖(((x - y).untilt : OC (p := p)) : ℂ_[p])‖ * ‖((q.untilt : OC (p := p)) : ℂ_[p])‖
            ≤ ‖(((x - y).untilt : OC (p := p)) : ℂ_[p])‖ * 1 :=
              mul_le_mul_of_nonneg_left (mem_valRingCp.mp q.untilt.2) (norm_nonneg _)
          _ = ‖(((x - y).untilt : OC (p := p)) : ℂ_[p])‖ := mul_one _
      linarith
  rcases hdiv with ⟨q, hq⟩
  have hq_nu : ¬ IsUnit q := by
    intro hu
    have hnorm : ‖(((x - y).untilt : OC (p := p)) : ℂ_[p])‖ = ‖((y.untilt : OC (p := p)) : ℂ_[p])‖ := by
      rw [hq, map_mul]
      have hcast : (((y.untilt * q.untilt : OC (p := p)) : ℂ_[p])) =
          ((y.untilt : OC (p := p)) : ℂ_[p]) * ((q.untilt : OC (p := p)) : ℂ_[p]) := by push_cast; rfl
      rw [hcast, norm_mul, norm_untilt_eq_one_of_isUnit hu, mul_one]
    linarith
  have h1q_unit : IsUnit (1 + q) := by
    have hneg_nu : ¬ IsUnit (-q) := fun h => hq_nu (by simpa using h.neg)
    simpa [sub_neg_eq_add] using IsLocalRing.isUnit_one_sub_self_of_mem_nonunits _ hneg_nu
  have hx_eq : x = y * (1 + q) := by linear_combination hq
  rw [hx_eq, map_mul]
  have hcast : (((y.untilt * (1 + q).untilt : OC (p := p)) : ℂ_[p])) =
      ((y.untilt : OC (p := p)) : ℂ_[p]) * (((1 + q).untilt : OC (p := p)) : ℂ_[p]) := by push_cast; rfl
  rw [hcast, norm_mul, norm_untilt_eq_one_of_isUnit h1q_unit, mul_one]

/-- Auxiliary: ultrametric triangle inequality for `PreTilt.untilt` on `OFlat`:
`‖((a + b).untilt : ℂ_[p])‖ ≤ max ‖(a.untilt : ℂ_[p])‖ ‖(b.untilt : ℂ_[p])‖`. -/
private lemma norm_untilt_add_le_max (a b : OFlat (p := p)) :
    ‖(((a + b).untilt : OC (p := p)) : ℂ_[p])‖ ≤
      max ‖((a.untilt : OC (p := p)) : ℂ_[p])‖ ‖((b.untilt : OC (p := p)) : ℂ_[p])‖ := by
  have hle_of_dvd : ∀ x y : OFlat (p := p), x ∣ y →
      ‖((y.untilt : OC (p := p)) : ℂ_[p])‖ ≤ ‖((x.untilt : OC (p := p)) : ℂ_[p])‖ := by
    rintro x y ⟨q, rfl⟩
    rw [map_mul]
    have hcast : (((x.untilt * q.untilt : OC (p := p)) : ℂ_[p])) =
        ((x.untilt : OC (p := p)) : ℂ_[p]) * ((q.untilt : OC (p := p)) : ℂ_[p]) := by push_cast; rfl
    rw [hcast, norm_mul]
    calc ‖((x.untilt : OC (p := p)) : ℂ_[p])‖ * ‖((q.untilt : OC (p := p)) : ℂ_[p])‖
        ≤ ‖((x.untilt : OC (p := p)) : ℂ_[p])‖ * 1 :=
          mul_le_mul_of_nonneg_left (mem_valRingCp.mp q.untilt.2) (norm_nonneg _)
      _ = ‖((x.untilt : OC (p := p)) : ℂ_[p])‖ := mul_one _
  rcases ValuationRing.dvd_total a b with hab | hba
  · exact le_trans (hle_of_dvd a (a + b) (dvd_add dvd_rfl hab)) (le_max_left _ _)
  · exact le_trans (hle_of_dvd b (a + b) (dvd_add hba dvd_rfl)) (le_max_right _ _)

/-- Auxiliary: from `AcrisMod.galAct 1 g (mk 1 (ofAinf (xi^r * b) + yRem)) = χ(g)^s • ...`,
deduce `‖g • z - χ(g)^s * z‖ ≤ ‖p‖` for `z = ((ξ₀^r * b₀).untiltRoot 1 : ℂ_[p])`. -/
private lemma norm_smul_sub_cyclotomic_le_p_of_acris_gal
    (g : Gp p) (r s : ℕ) (b : Ainf (p := p)) (yRem : Acris (p := p))
    (hyRem_pd : yRem ∈ Acris.pdFil (p := p) p)
    (hgal : AcrisMod.galAct (p := p) 1 g (AcrisMod.mk 1 (Acris.ofAinf (xi (p := p) ^ r * b) + yRem)) =
      ((cyclotomicGp (p := p) g : ℤ_[p]) ^ s) • AcrisMod.mk 1 (Acris.ofAinf (xi (p := p) ^ r * b) + yRem)) :
    let w : OFlat (p := p) := (WittVector.constantCoeff (xi (p := p))) ^ r * WittVector.constantCoeff b
    let z : ℂ_[p] := ((w.untiltRoot 1 : OC (p := p)) : ℂ_[p])
    ‖g • z - ((((cyclotomicGp (p := p) g : ℤ_[p]) : ℚ_[p]) : ℂ_[p]) ^ s) * z‖ ≤ ‖(p : ℂ_[p])‖ := by
  dsimp only
  have : Fact p.Prime := ⟨hp.out⟩
  set ξ₀ : OFlat (p := p) := WittVector.constantCoeff (xi (p := p))
  set w : OFlat (p := p) := ξ₀ ^ r * WittVector.constantCoeff b
  set z : ℂ_[p] := ((w.untiltRoot 1 : OC (p := p)) : ℂ_[p])
  set xL : Acris (p := p) := Acris.ofAinf (xi (p := p) ^ r * b) + yRem
  set kC : ℕ := (PadicInt.toZModPow (p := p) 1 ((cyclotomicGp (p := p) g : ℤ_[p]) ^ s)).val
  have hkC_gal : (p : Acris (p := p)) ∣ Acris.galAct g xL - kC • xL := by
    have hmk0 : AcrisMod.mk (p := p) 1 (Acris.galAct g xL - kC • xL) = 0 := by
      rw [map_sub, ← AcrisMod.galAct_mk, map_nsmul, hgal, ← Nat.cast_smul_eq_nsmul ℤ_[p], ← sub_smul]
      have hdvd : (p : ℤ_[p]) ∣ ((cyclotomicGp (p := p) g : ℤ_[p]) ^ s - (kC : ℤ_[p])) := by
        have hker : ((cyclotomicGp (p := p) g : ℤ_[p]) ^ s - (kC : ℤ_[p])) ∈
            RingHom.ker (PadicInt.toZModPow (p := p) 1) := by
          rw [RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
        rw [PadicInt.ker_toZModPow (p := p) 1, Ideal.mem_span_singleton, pow_one] at hker; exact hker
      rcases hdvd with ⟨q, hq⟩
      have hp0 : (p : AcrisMod (p := p) 1) = 0 := by simpa [pow_one] using AcrisMod.natCast_p_pow_eq_zero' (p := p) 1
      rw [hq, mul_smul, Nat.cast_smul_eq_nsmul, nsmul_eq_mul, hp0, zero_mul]
    have hmem := Ideal.Quotient.eq_zero_iff_mem.mp hmk0
    rwa [Ideal.mem_span_singleton, pow_one] at hmem
  have hgal_oflat : ξ₀ ^ p ∣ g • w - (kC : OFlat (p := p)) * w := by
    have hy_gal : Acris.galAct g yRem - kC • yRem ∈ Acris.pdFil (p := p) p :=
      Submodule.sub_mem _ (Acris.galAct_mem_pdFil g p hyRem_pd) (nsmul_mem hyRem_pd kC)
    have hdiv_ac : (p : Acris (p := p)) ∣
        Acris.ofAinf (g • (xi (p := p) ^ r * b) - (kC : Ainf (p := p)) * (xi (p := p) ^ r * b)) +
        (Acris.galAct g yRem - kC • yRem) := by
      rcases hkC_gal with ⟨wg, hwg⟩
      refine ⟨wg, ?_⟩
      have hmap : Acris.ofAinf (g • (xi (p := p) ^ r * b) - (kC : Ainf (p := p)) * (xi (p := p) ^ r * b)) =
          Acris.galAct g (Acris.ofAinf (xi (p := p) ^ r * b)) - kC • Acris.ofAinf (xi (p := p) ^ r * b) := by
        rw [map_sub, map_mul, map_natCast, nsmul_eq_mul]; congr 1
        exact (Acris.act_ofAinf (1, g) _).symm
      rw [hmap]
      have hgx : Acris.galAct g xL = Acris.galAct g (Acris.ofAinf (xi (p := p) ^ r * b)) + Acris.galAct g yRem :=
        (Acris.galAct (p := p) g).map_add' _ _
      have hkx : kC • xL = kC • Acris.ofAinf (xi (p := p) ^ r * b) + kC • yRem := smul_add _ _ _
      rw [hgx, hkx] at hwg; linear_combination hwg
    have hdvd := Acris.xi_pow_p_dvd_constantCoeff_of_mem_p_add_pdFil_p hy_gal hdiv_ac
    have hcc_w : WittVector.constantCoeff (xi (p := p) ^ r * b) = w := by simp only [w, ξ₀, map_mul, map_pow]
    have hcc_gw : WittVector.constantCoeff (g • (xi (p := p) ^ r * b)) = g • w := by
      change g • WittVector.constantCoeff (xi (p := p) ^ r * b) = g • w; rw [hcc_w]
    rwa [map_sub, map_mul, map_natCast, hcc_gw, hcc_w] at hdvd
  have hcoeff_eq : (g • w).coeff 1 = ((kC : OC (p := p)) : OC (p := p) ⧸ Ideal.span {(p : OC (p := p))}) * w.coeff 1 := by
    rcases hgal_oflat with ⟨q, hq⟩
    have h1 := congrArg (fun u : OFlat (p := p) => u.coeff 1) hq
    rw [map_sub, map_mul (PreTilt.coeff 1) (ξ₀ ^ p) q, xi_constantCoeff_p_coeff_one_o1, zero_mul,
      map_mul, map_natCast] at h1
    have h2 := sub_eq_zero.mp h1; simpa [map_natCast] using h2
  have hp_dvd_oc : (p : OC (p := p)) ∣ g • w.untiltRoot 1 - (kC : OC (p := p)) * w.untiltRoot 1 := by
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul,
      coeff_one_smul_oflat_o1 g w, OFlat.mk_untiltRoot 1, hcoeff_eq, sub_self]
  have hkC_z : ‖g • z - (kC : ℂ_[p]) * z‖ ≤ ‖(p : ℂ_[p])‖ := by
    rcases hp_dvd_oc with ⟨q, hq⟩
    have hcast : g • z - (kC : ℂ_[p]) * z = (p : ℂ_[p]) * ((q : OC (p := p)) : ℂ_[p]) := by
      simpa [z] using congrArg Subtype.val hq
    rw [hcast, norm_mul]
    calc ‖(p : ℂ_[p])‖ * ‖((q : OC (p := p)) : ℂ_[p])‖ ≤ ‖(p : ℂ_[p])‖ * 1 :=
          mul_le_mul_of_nonneg_left (mem_valRingCp.mp q.2) (norm_nonneg _)
      _ = ‖(p : ℂ_[p])‖ := mul_one _
  have hχ_kC : ‖((((cyclotomicGp (p := p) g : ℤ_[p]) : ℚ_[p]) : ℂ_[p]) ^ s) - (kC : ℂ_[p])‖ ≤ ‖(p : ℂ_[p])‖ := by
    have hdvd : (p : ℤ_[p]) ∣ ((cyclotomicGp (p := p) g : ℤ_[p]) ^ s - (kC : ℤ_[p])) := by
      have hker : ((cyclotomicGp (p := p) g : ℤ_[p]) ^ s - (kC : ℤ_[p])) ∈
          RingHom.ker (PadicInt.toZModPow (p := p) 1) := by
        rw [RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
      rw [PadicInt.ker_toZModPow (p := p) 1, Ideal.mem_span_singleton, pow_one] at hker; exact hker
    rcases hdvd with ⟨q, hq⟩
    let fZp : ℤ_[p] →+* ℂ_[p] :=
      (UniformSpace.Completion.coeRingHom).comp ((algebraMap ℚ_[p] (PadicAlgCl p)).comp (algebraMap ℤ_[p] ℚ_[p]))
    have h1 := congrArg fZp hq
    rw [map_sub, map_pow, map_natCast, map_mul, map_natCast] at h1
    change ((((cyclotomicGp (p := p) g : ℤ_[p]) : ℚ_[p]) : ℂ_[p]) ^ s) - (kC : ℂ_[p]) =
      (p : ℂ_[p]) * (((q : ℚ_[p]) : PadicAlgCl p) : ℂ_[p]) at h1
    rw [h1, norm_mul]
    have hq_le : ‖(((q : ℚ_[p]) : PadicAlgCl p) : ℂ_[p])‖ ≤ 1 := by
      have h2 : ‖(q : ℚ_[p])‖ = ‖(((q : ℚ_[p]) : PadicAlgCl p) : ℂ_[p])‖ := (norm_algebraMap' ℂ_[p] _).symm
      rw [← h2]; exact PadicInt.norm_le_one q
    calc ‖(p : ℂ_[p])‖ * ‖(((q : ℚ_[p]) : PadicAlgCl p) : ℂ_[p])‖ ≤ ‖(p : ℂ_[p])‖ * 1 :=
          mul_le_mul_of_nonneg_left hq_le (norm_nonneg _)
      _ = ‖(p : ℂ_[p])‖ := mul_one _
  have hz_le1 : ‖z‖ ≤ 1 := mem_valRingCp.mp (w.untiltRoot 1).2
  rw [show g • z - ((((cyclotomicGp (p := p) g : ℤ_[p]) : ℚ_[p]) : ℂ_[p]) ^ s) * z =
      (g • z - (kC : ℂ_[p]) * z) -
      (((((cyclotomicGp (p := p) g : ℤ_[p]) : ℚ_[p]) : ℂ_[p]) ^ s) - (kC : ℂ_[p])) * z by ring]
  refine le_trans (norm_sub_le_max_Cp _ _) (max_le hkC_z ?_)
  rw [norm_mul]
  calc ‖((((cyclotomicGp (p := p) g : ℤ_[p]) : ℚ_[p]) : ℂ_[p]) ^ s) - (kC : ℂ_[p])‖ * ‖z‖
      ≤ ‖(p : ℂ_[p])‖ * 1 := mul_le_mul hχ_kC hz_le1 (norm_nonneg _) (norm_nonneg _)
    _ = ‖(p : ℂ_[p])‖ := mul_one _

set_option maxHeartbeats 1200000 in
/-- **Core Twisted Cyclic `A_cris/p` Obstruction (Straddling `CR`, `5 ≤ p`, any Finite Field `k`):**
Given `j_lo` with `r j_lo < s < p - 2`, `hc_ex : ∃ j, c j ≠ 0`, `hc_norm : ∀ j, r (finNext hd j) ≤ s → c j = 0`,
and `y : Fin d → AcrisMod 1` solving the twisted cyclic `divFrob` system with
`g • y j = χ_cyc(g)^s • y j` for all `g ∈ G_{K_0}`, derive `False`. -/
private lemma acris_not_exists_twisted_cyclic_divFrob_system_finite
    (hp5 : 5 ≤ p)
    {k : Type*} [Field k] [CharP k p] [Fintype k]
    (hperf : Function.Surjective (frobenius k p))
    (ι : k →+* OFlat (p := p))
    {d : ℕ} (hd : 0 < d) (r : Fin d → ℕ) (hr : ∀ j : Fin d, r j < p - 1)
    (s : ℕ) (hs2 : s + 2 < p) (j_lo : Fin d) (hj_lo : r j_lo < s)
    (v : Fin d → kˣ) (c : Fin d → k)
    (hc_ex : ∃ j : Fin d, c j ≠ 0)
    (hc_norm : ∀ j : Fin d, r (finNext hd j) ≤ s → c j = 0)
    (y : Fin d → AcrisMod (p := p) 1) (hy_fil : ∀ j, y j ∈ AcrisMod.fil (p := p) 1 (r j))
    (hdiv_y : ∀ j : Fin d,
      letI : Fact p.Prime := ⟨hp.out⟩
      let eW := WittMod.equivModOne p hperf
      AcrisMod.divFrob 1 (r j) (Nat.le_of_lt (hr j)) ⟨y j, hy_fil j⟩ -
        AcrisMod.ofWittMod (p := p) ι 1 (eW.symm (v j).val) * y (finNext hd j) =
      AcrisMod.ofWittMod (p := p) ι 1 (eW.symm (c j)) * AcrisMod.mk 1 (Acris.tPrim (p := p) ^ s))
    (hgal_y : ∀ g : Gp p, (∀ a : k, g • ι a = ι a) → ∀ j : Fin d,
      AcrisMod.galAct (p := p) 1 g (y j) = ((cyclotomicGp (p := p) g : ℤ_[p]) ^ s) • y j) :
    False := by
  classical
  have : Fact p.Prime := ⟨hp.out⟩
  have hs : s < p - 1 := by omega
  let eW := WittMod.equivModOne p hperf
  -- Step 1: Decompose `frob (ofAinf xi) = p * (ofAinf u₀ + z_xi)` and `tPrim^s = ofAinf tA + z_t`.
  obtain ⟨uF, huF⟩ := Acris.associated_p_frob_ofAinf_xi (p := p)
  obtain ⟨u₀, z_xi, hz_xi, huF_eq⟩ := Acris.exists_ofAinf_add_mem_pdFil uF.val
  have hu₀_unit : IsUnit (WittVector.constantCoeff u₀) :=
    isUnit_constantCoeff_of_acris_isUnit uF.isUnit hz_xi huF_eq
  have hfrob_xi : Acris.frob (Acris.ofAinf (xi (p := p))) =
      (p : Acris (p := p)) * (Acris.ofAinf u₀ + z_xi) := by
    rw [← huF_eq, ← huF]
  have hexp_u : ∀ m : ℕ, ∃ z₁ : Acris (p := p), z₁ ∈ Acris.pdFil (p := p) p ∧
      (Acris.ofAinf u₀ + z_xi) ^ m = Acris.ofAinf (u₀ ^ m) + z₁ := by
    intro m; induction m with
    | zero => exact ⟨0, Submodule.zero_mem _, by simp⟩
    | succ m ih =>
      obtain ⟨z₁, hz₁, hm⟩ := ih
      refine ⟨Acris.ofAinf (u₀ ^ m) * z_xi + z₁ * (Acris.ofAinf u₀ + z_xi),
        Submodule.add_mem _ (Ideal.mul_mem_left _ _ hz_xi) (Ideal.mul_mem_right _ _ hz₁), ?_⟩
      rw [pow_succ, hm, pow_succ, map_mul]; ring
  obtain ⟨tA, zt, hzt_pd, htA_eq, htA_norm⟩ := exists_tPrim_pow_decomp (p := p) s
  -- Step 2: Lift each `y j` to `xLift j = ofAinf (xi^(r j) * b j) + yRem j` (`yRem j ∈ pdFil p`).
  have hlift : ∀ j : Fin d, ∃ (xL : Acris (p := p)) (hxL : xL ∈ Acris.pdFil (p := p) (r j))
      (bj : Ainf (p := p)) (yr : Acris (p := p)),
      yr ∈ Acris.pdFil (p := p) p ∧ AcrisMod.mk 1 xL = y j ∧ xL = Acris.ofAinf (xi (p := p) ^ (r j) * bj) + yr := by
    intro j
    obtain ⟨xL, hxL, hxL_mk⟩ := (AcrisMod.mem_fil_iff (p := p) 1 (r j) (y j)).mp (hy_fil j)
    obtain ⟨bj, yr, hyr, hxL_eq⟩ := acris_pdFil_decomp_xi_pow_o1 (p := p) (hr j) hxL
    exact ⟨xL, hxL, bj, yr, hyr, hxL_mk, hxL_eq⟩
  let xL : Fin d → Acris (p := p) := fun j => (hlift j).choose
  have hxL_pd : ∀ j, xL j ∈ Acris.pdFil (p := p) (r j) := fun j => (hlift j).choose_spec.choose
  let b : Fin d → Ainf (p := p) := fun j => (hlift j).choose_spec.choose_spec.choose
  let yRem : Fin d → Acris (p := p) := fun j => (hlift j).choose_spec.choose_spec.choose_spec.choose
  have hyRem_pd : ∀ j, yRem j ∈ Acris.pdFil (p := p) p :=
    fun j => (hlift j).choose_spec.choose_spec.choose_spec.choose_spec.1
  have hxL_mk : ∀ j, AcrisMod.mk 1 (xL j) = y j :=
    fun j => (hlift j).choose_spec.choose_spec.choose_spec.choose_spec.2.1
  have hxL_eq : ∀ j, xL j = Acris.ofAinf (xi (p := p) ^ (r j) * b j) + yRem j :=
    fun j => (hlift j).choose_spec.choose_spec.choose_spec.choose_spec.2.2
  set ξ₀ : OFlat (p := p) := WittVector.constantCoeff (xi (p := p))
  let b₀ : Fin d → OFlat (p := p) := fun j => WittVector.constantCoeff (b j)
  set t₀ : OFlat (p := p) := WittVector.constantCoeff tA
  set u₀O : OFlat (p := p) := WittVector.constantCoeff u₀
  have hofW_symm : ∀ a : k, AcrisMod.ofWittMod (p := p) ι 1 (eW.symm a) =
      AcrisMod.mk 1 (Acris.ofAinf (WittVector.teichmuller p (ι a))) := fun a => by
    have heq : eW.symm a = WittMod.mk p k 1 (WittVector.teichmuller p a) := by
      apply eW.injective; rw [eW.apply_symm_apply, WittMod.equivModOne_mk, WittVector.teichmuller_coeff_zero]
    rw [heq, AcrisMod.ofWittMod_mk]
    congr 1; exact congrArg Acris.ofAinf (WittVector.map_teichmuller p ι a)
  -- Step 3: Extract `ξ₀ ^ p ∣ u₀O^(r j) * (b₀ j)^p - ι(v j) * ξ₀^(r (next j)) * b₀ (next j) - ι(c j) * t₀`.
  have hoflat_dvd : ∀ j : Fin d, ξ₀ ^ p ∣
      u₀O ^ (r j) * (b₀ j) ^ p -
        ι (v j).val * (ξ₀ ^ (r (finNext hd j)) * b₀ (finNext hd j)) -
        ι (c j) * t₀ := by
    intro j
    have ha_pd : Acris.ofAinf (xi (p := p) ^ (r j) * b j) ∈ Acris.pdFil (p := p) (r j) := by
      rw [map_mul, map_pow]
      have hxi : (Acris.ofAinf (xi (p := p))) ^ (r j) ∈ Acris.pdFil (p := p) (r j) := by
        rw [← Acris.factorial_mul_pd (r j) (Acris.ofAinf (xi (p := p))) Acris.ofAinf_xi_mem_pdIdeal]
        exact Ideal.mul_mem_left _ _ (Acris.pd_xi_mem_pdFil (r j))
      exact Ideal.mul_mem_right _ _ hxi
    have hyr_r : yRem j ∈ Acris.pdFil (p := p) (r j) := Acris.pdFil_antitone (by have := hr j; omega) (hyRem_pd j)
    have hdiv_x : Acris.divFrob (r j) (Nat.le_of_lt (hr j)) ⟨xL j, hxL_pd j⟩ =
        Acris.divFrob (r j) (Nat.le_of_lt (hr j)) ⟨Acris.ofAinf (xi (p := p) ^ (r j) * b j), ha_pd⟩ +
        Acris.divFrob (r j) (Nat.le_of_lt (hr j)) ⟨yRem j, hyr_r⟩ := by
      have hsub : (⟨xL j, hxL_pd j⟩ : Acris.pdFil (p := p) (r j)) =
          ⟨Acris.ofAinf (xi (p := p) ^ (r j) * b j), ha_pd⟩ + ⟨yRem j, hyr_r⟩ := Subtype.ext (hxL_eq j)
      rw [hsub, map_add]
    have hdiv_a : Acris.divFrob (r j) (Nat.le_of_lt (hr j)) ⟨Acris.ofAinf (xi (p := p) ^ (r j) * b j), ha_pd⟩ =
        (Acris.ofAinf u₀ + z_xi) ^ (r j) * Acris.ofAinf (frobEnd (b j)) := by
      apply Acris.p_pow_regular (p := p) (r j)
      change (p : Acris (p := p)) ^ (r j) * Acris.divFrob (r j) (Nat.le_of_lt (hr j)) _ = _
      rw [Acris.p_pow_mul_divFrob]
      change Acris.frob (Acris.ofAinf (xi (p := p) ^ (r j) * b j)) = _
      rw [map_mul, map_pow, map_mul, map_pow, hfrob_xi, mul_pow]
      have hf3 : Acris.frob (Acris.ofAinf (b j)) = Acris.ofAinf (frobEnd (b j)) := by
        rw [Acris.frob, Acris.act_ofAinf]; rfl
      rw [hf3]; ring
    obtain ⟨z₁, hz₁, hu_pow⟩ := hexp_u (r j)
    obtain ⟨wy, hwy⟩ := Acris.p_dvd_divFrob_of_mem_pdFil_p (hr j) (hyRem_pd j)
    have hfrob_p : (p : Acris (p := p)) ∣
        Acris.divFrob (r j) (Nat.le_of_lt (hr j)) ⟨xL j, hxL_pd j⟩ -
          Acris.ofAinf (WittVector.teichmuller p (ι (v j).val)) * xL (finNext hd j) -
          Acris.ofAinf (WittVector.teichmuller p (ι (c j))) * Acris.tPrim (p := p) ^ s := by
      have hmk0 : AcrisMod.mk (p := p) 1
          (Acris.divFrob (r j) (Nat.le_of_lt (hr j)) ⟨xL j, hxL_pd j⟩ -
            Acris.ofAinf (WittVector.teichmuller p (ι (v j).val)) * xL (finNext hd j) -
            Acris.ofAinf (WittVector.teichmuller p (ι (c j))) * Acris.tPrim (p := p) ^ s) = 0 := by
        rw [map_sub, map_sub, map_mul, map_mul, ← hofW_symm (v j).val, ← hofW_symm (c j),
          hxL_mk (finNext hd j), ← AcrisMod.divFrob_mk 1 (r j) (Nat.le_of_lt (hr j)) ⟨xL j, hxL_pd j⟩,
          show (⟨AcrisMod.mk 1 (xL j), Ideal.mem_map_of_mem _ (hxL_pd j)⟩ :
                (AcrisMod.fil (p := p) 1 (r j)).restrictScalars ℤ_[p]) = ⟨y j, hy_fil j⟩ from Subtype.ext (hxL_mk j),
          hdiv_y j, sub_self]
      have hmem := Ideal.Quotient.eq_zero_iff_mem.mp hmk0
      rwa [Ideal.mem_span_singleton, pow_one] at hmem
    have hmem_z : z₁ * Acris.ofAinf (frobEnd (b j)) -
        Acris.ofAinf (WittVector.teichmuller p (ι (v j).val)) * yRem (finNext hd j) -
        Acris.ofAinf (WittVector.teichmuller p (ι (c j))) * zt ∈ Acris.pdFil (p := p) p :=
      Submodule.sub_mem _ (Submodule.sub_mem _ (Ideal.mul_mem_right _ _ hz₁)
        (Ideal.mul_mem_left _ _ (hyRem_pd (finNext hd j)))) (Ideal.mul_mem_left _ _ hzt_pd)
    have hdvd := Acris.xi_pow_p_dvd_constantCoeff_of_mem_p_add_pdFil_p hmem_z (by
      rcases hfrob_p with ⟨wf, hwf⟩
      refine ⟨wf - wy, ?_⟩
      have hmap : Acris.ofAinf (u₀ ^ (r j) * frobEnd (b j) -
            WittVector.teichmuller p (ι (v j).val) * (xi (p := p) ^ (r (finNext hd j)) * b (finNext hd j)) -
            WittVector.teichmuller p (ι (c j)) * tA) =
          Acris.ofAinf (u₀ ^ (r j)) * Acris.ofAinf (frobEnd (b j)) -
            Acris.ofAinf (WittVector.teichmuller p (ι (v j).val)) *
              Acris.ofAinf (xi (p := p) ^ (r (finNext hd j)) * b (finNext hd j)) -
            Acris.ofAinf (WittVector.teichmuller p (ι (c j))) * Acris.ofAinf tA := by
        simp only [map_sub, map_mul]
      rw [hmap]; rw [hdiv_x, hdiv_a, hu_pow, hwy, hxL_eq (finNext hd j), htA_eq] at hwf
      linear_combination hwf)
    have htc : ∀ a : OFlat (p := p), WittVector.constantCoeff (WittVector.teichmuller p a) = a :=
      fun a => WittVector.teichmuller_coeff_zero p a
    simpa only [map_sub, map_mul, map_pow, constantCoeff_frobEnd, htc, ξ₀, b₀, t₀, u₀O] using hdvd
  -- Step 4: Norm propagation along `j : Fin d`.
  have hp_norm_pos : 0 < ‖(p : ℂ_[p])‖ := by rw [norm_p_Cp_eq_inv]; positivity
  have hp_lt1 : ‖(p : ℂ_[p])‖ < 1 := by
    rw [norm_p_Cp_eq_inv]; exact inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.mpr hp.out.one_lt)
  have hnorm_b0_of_c_ne : ∀ j : Fin d, c j ≠ 0 →
      ‖(((b₀ j).untilt : OC (p := p)) : ℂ_[p])‖ ^ (p - 1) = ‖(p : ℂ_[p])‖ ^ s := by
    intro j hcj
    have hr_gt : s < r (finNext hd j) := by
      by_contra hle; push Not at hle; exact hcj (hc_norm j hle)
    rcases hoflat_dvd j with ⟨q, hq⟩
    have hdiff : u₀O ^ (r j) * (b₀ j) ^ p - ι (c j) * t₀ =
        ι (v j).val * (ξ₀ ^ (r (finNext hd j)) * b₀ (finNext hd j)) + ξ₀ ^ p * q := by
      linear_combination hq
    have hc_unit : IsUnit (ι (c j)) := (IsUnit.mk0 (c j) hcj).map ι
    have hv_unit : IsUnit (ι (v j).val) := (v j).isUnit.map ι
    have hRHS_norm : ‖(((ι (c j) * t₀).untilt : OC (p := p)) : ℂ_[p])‖ ^ (p - 1) = ‖(p : ℂ_[p])‖ ^ (s * p) := by
      rw [map_mul]
      have hcast : ((((ι (c j)).untilt * t₀.untilt : OC (p := p)) : ℂ_[p])) =
          (((ι (c j)).untilt : OC (p := p)) : ℂ_[p]) * ((t₀.untilt : OC (p := p)) : ℂ_[p]) := by push_cast; rfl
      rw [hcast, norm_mul, norm_untilt_eq_one_of_isUnit hc_unit, one_mul, htA_norm]
    have hterm2_lt : ‖(((ι (v j).val * (ξ₀ ^ (r (finNext hd j)) * b₀ (finNext hd j))).untilt : OC (p := p)) : ℂ_[p])‖ <
        ‖(((ι (c j) * t₀).untilt : OC (p := p)) : ℂ_[p])‖ := by
      have hpow : ‖(((ι (v j).val * (ξ₀ ^ (r (finNext hd j)) * b₀ (finNext hd j))).untilt : OC (p := p)) : ℂ_[p])‖ ^ (p - 1) <
          ‖(((ι (c j) * t₀).untilt : OC (p := p)) : ℂ_[p])‖ ^ (p - 1) := by
        rw [hRHS_norm, map_mul, map_mul, map_pow]
        have hcast : ((((ι (v j).val).untilt * (ξ₀.untilt ^ r (finNext hd j) * (b₀ (finNext hd j)).untilt) : OC (p := p)) : ℂ_[p])) =
            (((ι (v j).val).untilt : OC (p := p)) : ℂ_[p]) *
            ((((ξ₀.untilt : OC (p := p)) : ℂ_[p]) ^ r (finNext hd j)) * (((b₀ (finNext hd j)).untilt : OC (p := p)) : ℂ_[p])) := by
          push_cast; rfl
        rw [hcast, norm_mul, norm_mul, norm_pow, norm_untilt_eq_one_of_isUnit hv_unit, one_mul,
          norm_untilt_constantCoeff_xi, mul_pow, ← pow_mul]
        have hle1 : ‖(((b₀ (finNext hd j)).untilt : OC (p := p)) : ℂ_[p])‖ ^ (p - 1) ≤ 1 :=
          pow_le_one₀ (norm_nonneg _) (mem_valRingCp.mp (b₀ (finNext hd j)).untilt.2)
        have hexp : s * p < r (finNext hd j) * (p - 1) := by
          have : (s + 1) * (p - 1) ≤ r (finNext hd j) * (p - 1) := Nat.mul_le_mul_right _ hr_gt
          have h2 : s * p < (s + 1) * (p - 1) := by
            zify [show 1 ≤ p by omega]
            have : (s : ℤ) < (p : ℤ) - 1 := by omega
            nlinarith
          omega
        calc ‖(p : ℂ_[p])‖ ^ (r (finNext hd j) * (p - 1)) *
              ‖(((b₀ (finNext hd j)).untilt : OC (p := p)) : ℂ_[p])‖ ^ (p - 1)
            ≤ ‖(p : ℂ_[p])‖ ^ (r (finNext hd j) * (p - 1)) * 1 :=
              mul_le_mul_of_nonneg_left hle1 (pow_nonneg (norm_nonneg _) _)
          _ = ‖(p : ℂ_[p])‖ ^ (r (finNext hd j) * (p - 1)) := mul_one _
          _ < ‖(p : ℂ_[p])‖ ^ (s * p) := pow_lt_pow_right_of_lt_one₀ hp_norm_pos hp_lt1 hexp
      exact lt_of_pow_lt_pow_left₀ (p - 1) (norm_nonneg _) hpow
    have hterm3_lt : ‖(((ξ₀ ^ p * q).untilt : OC (p := p)) : ℂ_[p])‖ <
        ‖(((ι (c j) * t₀).untilt : OC (p := p)) : ℂ_[p])‖ := by
      have hpow : ‖(((ξ₀ ^ p * q).untilt : OC (p := p)) : ℂ_[p])‖ ^ (p - 1) <
          ‖(((ι (c j) * t₀).untilt : OC (p := p)) : ℂ_[p])‖ ^ (p - 1) := by
        rw [hRHS_norm, map_mul, map_pow]
        have hcast : (((ξ₀.untilt ^ p * q.untilt : OC (p := p)) : ℂ_[p])) =
            (((ξ₀.untilt : OC (p := p)) : ℂ_[p]) ^ p) * ((q.untilt : OC (p := p)) : ℂ_[p]) := by push_cast; rfl
        rw [hcast, norm_mul, norm_pow, norm_untilt_constantCoeff_xi, mul_pow, ← pow_mul]
        have hle1 : ‖((q.untilt : OC (p := p)) : ℂ_[p])‖ ^ (p - 1) ≤ 1 :=
          pow_le_one₀ (norm_nonneg _) (mem_valRingCp.mp q.untilt.2)
        have hexp : s * p < p * (p - 1) := by
          rw [mul_comm p (p - 1)]; exact Nat.mul_lt_mul_of_pos_right hs hp.out.pos
        calc ‖(p : ℂ_[p])‖ ^ (p * (p - 1)) * ‖((q.untilt : OC (p := p)) : ℂ_[p])‖ ^ (p - 1)
            ≤ ‖(p : ℂ_[p])‖ ^ (p * (p - 1)) * 1 := mul_le_mul_of_nonneg_left hle1 (pow_nonneg (norm_nonneg _) _)
          _ = ‖(p : ℂ_[p])‖ ^ (p * (p - 1)) := mul_one _
          _ < ‖(p : ℂ_[p])‖ ^ (s * p) := pow_lt_pow_right_of_lt_one₀ hp_norm_pos hp_lt1 hexp
      exact lt_of_pow_lt_pow_left₀ (p - 1) (norm_nonneg _) hpow
    have hlt_diff : ‖(((u₀O ^ (r j) * (b₀ j) ^ p - ι (c j) * t₀).untilt : OC (p := p)) : ℂ_[p])‖ <
        ‖(((ι (c j) * t₀).untilt : OC (p := p)) : ℂ_[p])‖ := by
      rw [hdiff]
      exact lt_of_le_of_lt (norm_untilt_add_le_max _ _) (max_lt hterm2_lt hterm3_lt)
    have heq_norm := norm_untilt_eq_of_oflat_sub_eq hlt_diff
    have heq_pow := congrArg (· ^ (p - 1)) heq_norm
    rw [hRHS_norm, map_mul, map_pow, map_pow] at heq_pow
    have hcast : (((u₀O.untilt ^ r j * (b₀ j).untilt ^ p : OC (p := p)) : ℂ_[p])) =
        (((u₀O.untilt : OC (p := p)) : ℂ_[p]) ^ r j) * (((b₀ j).untilt : OC (p := p)) : ℂ_[p]) ^ p := by
      push_cast; rfl
    rw [hcast, norm_mul, norm_pow, norm_pow, norm_untilt_eq_one_of_isUnit hu₀_unit, one_pow, one_mul,
      ← pow_mul, mul_comm p (p - 1), pow_mul, pow_mul] at heq_pow
    exact eq_of_pow_eq_of_nonneg (pow_nonneg (norm_nonneg _) _) (pow_nonneg (norm_nonneg _) _)
      hp.out.ne_zero heq_pow
  have hnorm_b0_step : ∀ (j : Fin d) (n B : ℕ), c j = 0 → B < p ^ n →
      ‖(((b₀ (finNext hd j)).untilt : OC (p := p)) : ℂ_[p])‖ ^ (p ^ n * (p - 1)) =
        ‖(p : ℂ_[p])‖ ^ (B * (p - 1) + s) →
      ‖(((b₀ j).untilt : OC (p := p)) : ℂ_[p])‖ ^ (p ^ (n + 1) * (p - 1)) =
        ‖(p : ℂ_[p])‖ ^ ((r (finNext hd j) * p ^ n + B) * (p - 1) + s) := by
    intro j n B hcj hB_lt hnext_norm
    rcases hoflat_dvd j with ⟨q, hq⟩
    rw [hcj, map_zero, zero_mul, sub_zero] at hq
    have hv_unit : IsUnit (ι (v j).val) := (v j).isUnit.map ι
    have hRHS_norm : ‖(((ι (v j).val * (ξ₀ ^ (r (finNext hd j)) * b₀ (finNext hd j))).untilt : OC (p := p)) : ℂ_[p])‖ ^
        (p ^ n * (p - 1)) = ‖(p : ℂ_[p])‖ ^ ((r (finNext hd j) * p ^ n + B) * (p - 1) + s) := by
      rw [map_mul, map_mul, map_pow]
      have hcast : ((((ι (v j).val).untilt * (ξ₀.untilt ^ r (finNext hd j) * (b₀ (finNext hd j)).untilt) : OC (p := p)) : ℂ_[p])) =
          (((ι (v j).val).untilt : OC (p := p)) : ℂ_[p]) *
          ((((ξ₀.untilt : OC (p := p)) : ℂ_[p]) ^ r (finNext hd j)) * (((b₀ (finNext hd j)).untilt : OC (p := p)) : ℂ_[p])) := by
        push_cast; rfl
      rw [hcast, norm_mul, norm_mul, norm_pow, norm_untilt_eq_one_of_isUnit hv_unit, one_mul,
        norm_untilt_constantCoeff_xi, mul_pow, ← pow_mul, hnext_norm, ← pow_add]
      congr 1; ring
    have hlt_diff : ‖(((u₀O ^ (r j) * (b₀ j) ^ p -
          ι (v j).val * (ξ₀ ^ (r (finNext hd j)) * b₀ (finNext hd j))).untilt : OC (p := p)) : ℂ_[p])‖ <
        ‖(((ι (v j).val * (ξ₀ ^ (r (finNext hd j)) * b₀ (finNext hd j))).untilt : OC (p := p)) : ℂ_[p])‖ := by
      have hpow : ‖(((u₀O ^ (r j) * (b₀ j) ^ p -
            ι (v j).val * (ξ₀ ^ (r (finNext hd j)) * b₀ (finNext hd j))).untilt : OC (p := p)) : ℂ_[p])‖ ^ (p ^ n * (p - 1)) <
          ‖(((ι (v j).val * (ξ₀ ^ (r (finNext hd j)) * b₀ (finNext hd j))).untilt : OC (p := p)) : ℂ_[p])‖ ^ (p ^ n * (p - 1)) := by
        rw [hq, hRHS_norm, map_mul, map_pow]
        have hcast : (((ξ₀.untilt ^ p * q.untilt : OC (p := p)) : ℂ_[p])) =
            (((ξ₀.untilt : OC (p := p)) : ℂ_[p]) ^ p) * ((q.untilt : OC (p := p)) : ℂ_[p]) := by push_cast; rfl
        rw [hcast, norm_mul, norm_pow, norm_untilt_constantCoeff_xi, mul_pow, ← pow_mul]
        have hle1 : ‖((q.untilt : OC (p := p)) : ℂ_[p])‖ ^ (p ^ n * (p - 1)) ≤ 1 :=
          pow_le_one₀ (norm_nonneg _) (mem_valRingCp.mp q.untilt.2)
        have hexp : (r (finNext hd j) * p ^ n + B) * (p - 1) + s < p * (p ^ n * (p - 1)) := by
          have hr_le : r (finNext hd j) ≤ p - 2 := by have := hr (finNext hd j); omega
          have h1 : r (finNext hd j) * p ^ n + B < (p - 1) * p ^ n := by
            have : r (finNext hd j) * p ^ n ≤ (p - 2) * p ^ n := Nat.mul_le_mul_right _ hr_le
            have h2 : (p - 2) * p ^ n + p ^ n = (p - 1) * p ^ n := by
              rw [← Nat.add_one_mul]; congr 1; omega
            omega
          have h2 : (r (finNext hd j) * p ^ n + B + 1) * (p - 1) ≤ (p - 1) * p ^ n * (p - 1) :=
            Nat.mul_le_mul_right (p - 1) h1
          have h3 : (p - 1) * p ^ n * (p - 1) < p * (p ^ n * (p - 1)) := by
            rw [show (p - 1) * p ^ n * (p - 1) = (p - 1) * (p ^ n * (p - 1)) by ring]
            exact Nat.mul_lt_mul_of_pos_right (by omega) (mul_pos (pow_pos hp.out.pos n) (by omega))
          have h4 : (r (finNext hd j) * p ^ n + B) * (p - 1) + s < (r (finNext hd j) * p ^ n + B + 1) * (p - 1) := by
            rw [Nat.add_one_mul]; omega
          omega
        calc ‖(p : ℂ_[p])‖ ^ (p * (p ^ n * (p - 1))) * ‖((q.untilt : OC (p := p)) : ℂ_[p])‖ ^ (p ^ n * (p - 1))
            ≤ ‖(p : ℂ_[p])‖ ^ (p * (p ^ n * (p - 1))) * 1 :=
              mul_le_mul_of_nonneg_left hle1 (pow_nonneg (norm_nonneg _) _)
          _ = ‖(p : ℂ_[p])‖ ^ (p * (p ^ n * (p - 1))) := mul_one _
          _ < ‖(p : ℂ_[p])‖ ^ ((r (finNext hd j) * p ^ n + B) * (p - 1) + s) :=
              pow_lt_pow_right_of_lt_one₀ hp_norm_pos hp_lt1 hexp
      exact lt_of_pow_lt_pow_left₀ (p ^ n * (p - 1)) (norm_nonneg _) hpow
    have heq_norm := norm_untilt_eq_of_oflat_sub_eq hlt_diff
    have heq_pow := congrArg (· ^ (p ^ n * (p - 1))) heq_norm
    rw [hRHS_norm, map_mul, map_pow, map_pow] at heq_pow
    have hcast : (((u₀O.untilt ^ r j * (b₀ j).untilt ^ p : OC (p := p)) : ℂ_[p])) =
        (((u₀O.untilt : OC (p := p)) : ℂ_[p]) ^ r j) * (((b₀ j).untilt : OC (p := p)) : ℂ_[p]) ^ p := by
      push_cast; rfl
    rw [hcast, norm_mul, norm_pow, norm_pow, norm_untilt_eq_one_of_isUnit hu₀_unit, one_pow, one_mul,
      ← pow_mul] at heq_pow
    rwa [show p * (p ^ n * (p - 1)) = p ^ (n + 1) * (p - 1) by rw [_root_.pow_succ']; ring] at heq_pow
  -- Step 5: Find minimal `m : ℕ` with `c ((finNext hd)^[m] j_lo) ≠ 0`, then induct backwards to `j_lo`.
  have hex_m : ∃ m : ℕ, c ((finNext hd)^[m] j_lo) ≠ 0 := by
    obtain ⟨j₀, hj₀⟩ := hc_ex
    refine ⟨(j₀.val + d - j_lo.val) % d, ?_⟩
    have hm_eq : (finNext hd)^[(j₀.val + d - j_lo.val) % d] j_lo = j₀ := by
      apply Fin.ext; rw [finNext_iterate_val, Nat.add_mod_mod]
      have h1 : j_lo.val + (j₀.val + d - j_lo.val) = j₀.val + d := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt j₀.isLt]
    rwa [hm_eq]
  let m := Nat.find hex_m
  have hm_spec : c ((finNext hd)^[m] j_lo) ≠ 0 := Nat.find_spec hex_m
  have hm_min : ∀ t < m, c ((finNext hd)^[t] j_lo) = 0 := fun t ht =>
    not_not.mp (Nat.find_min hex_m ht)
  have hind : ∀ k_step ≤ m, ∃ B < p ^ k_step,
      ‖(((b₀ ((finNext hd)^[m - k_step] j_lo)).untilt : OC (p := p)) : ℂ_[p])‖ ^ (p ^ k_step * (p - 1)) =
        ‖(p : ℂ_[p])‖ ^ (B * (p - 1) + s) := by
    intro k_step
    induction k_step with
    | zero =>
      intro _
      refine ⟨0, by simp, ?_⟩
      simpa using hnorm_b0_of_c_ne ((finNext hd)^[m] j_lo) hm_spec
    | succ k_step ih =>
      intro hk_le
      obtain ⟨B, hB_lt, hB_norm⟩ := ih (by omega)
      set j := (finNext hd)^[m - (k_step + 1)] j_lo
      have hnext_j : finNext hd j = (finNext hd)^[m - k_step] j_lo := by
        dsimp only [j]
        rw [← Function.iterate_succ_apply' (finNext hd), show (m - (k_step + 1)).succ = m - k_step by omega]
      have hcj : c j = 0 := hm_min (m - (k_step + 1)) (by omega)
      refine ⟨r (finNext hd j) * p ^ k_step + B, ?_, ?_⟩
      · have hr_le : r (finNext hd j) ≤ p - 1 := by have := hr (finNext hd j); omega
        have h1 : r (finNext hd j) * p ^ k_step ≤ (p - 1) * p ^ k_step := Nat.mul_le_mul_right _ hr_le
        have h2 : (p - 1) * p ^ k_step + p ^ k_step = p ^ (k_step + 1) := by
          rw [← Nat.add_one_mul, Nat.sub_add_cancel hp.out.pos, _root_.pow_succ']
        omega
      · exact hnorm_b0_step j k_step B hcj hB_lt (hnext_j ▸ hB_norm)
  obtain ⟨B, hB_lt, hB_norm⟩ := hind m le_rfl
  rw [Nat.sub_self, Function.iterate_zero, id_eq] at hB_norm
  -- Step 6: Build `w = ξ₀^(r j_lo) * b₀ j_lo` and `z = w.untiltRoot 1`, and invoke Section 1.
  set w : OFlat (p := p) := ξ₀ ^ (r j_lo) * b₀ j_lo
  set z : ℂ_[p] := ((w.untiltRoot 1 : OC (p := p)) : ℂ_[p])
  set A : ℕ := r j_lo * p ^ m + B
  have hz_norm : ‖z‖ ^ (p ^ (m + 1) * (p - 1)) = ‖(p : ℂ_[p])‖ ^ (A * (p - 1) + s) := by
    have hpow : z ^ p = ((w.untilt : OC (p := p)) : ℂ_[p]) := by
      simpa [z] using congrArg Subtype.val (untiltRoot_one_pow_o1 w)
    have h1 : ‖z‖ ^ (p ^ (m + 1) * (p - 1)) = ‖((w.untilt : OC (p := p)) : ℂ_[p])‖ ^ (p ^ m * (p - 1)) := by
      rw [show p ^ (m + 1) * (p - 1) = p * (p ^ m * (p - 1)) by rw [_root_.pow_succ']; ring,
        pow_mul, ← norm_pow, hpow]
    rw [h1]
    have hw_cast : ((w.untilt : OC (p := p)) : ℂ_[p]) =
        (((ξ₀.untilt : OC (p := p)) : ℂ_[p]) ^ (r j_lo)) * (((b₀ j_lo).untilt : OC (p := p)) : ℂ_[p]) := by
      simp only [w, map_mul, map_pow]; push_cast; rfl
    rw [hw_cast, norm_mul, norm_pow, norm_untilt_constantCoeff_xi, mul_pow, ← pow_mul, hB_norm, ← pow_add]
    congr 1; dsimp only [A]; ring
  have hA_lt : A < p ^ (m + 1) := by
    have hr_le : r j_lo ≤ p - 3 := by omega
    have h1 : r j_lo * p ^ m ≤ (p - 1) * p ^ m := Nat.mul_le_mul_right _ (by omega)
    have h2 : (p - 1) * p ^ m + p ^ m = p ^ (m + 1) := by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel hp.out.pos, _root_.pow_succ']
    omega
  have hA_ne : A ≠ s * ∑ i ∈ Finset.range (m + 1), p ^ i := by
    have hpm_le : p ^ m ≤ ∑ i ∈ Finset.range (m + 1), p ^ i :=
      Finset.single_le_sum (fun i _ => Nat.zero_le (p ^ i)) (Finset.mem_range.mpr (Nat.lt_succ_self m))
    have hlt : A < s * p ^ m := by
      have h1 : (r j_lo + 1) * p ^ m ≤ s * p ^ m := Nat.mul_le_mul_right _ hj_lo
      rw [Nat.add_one_mul] at h1; dsimp only [A]; omega
    have hle : s * p ^ m ≤ s * ∑ i ∈ Finset.range (m + 1), p ^ i := Nat.mul_le_mul_left s hpm_le
    omega
  have hgap : p ^ (m + 2) ≤ ((p - 1) * (p ^ (m + 1) - A) - s) * (p - 1) := by
    have hr_le : r j_lo ≤ p - 4 := by omega
    have hA_le : A + 3 * p ^ m ≤ p ^ (m + 1) := by
      have h1 : r j_lo * p ^ m ≤ (p - 4) * p ^ m := Nat.mul_le_mul_right _ hr_le
      have h2 : (p - 4) * p ^ m + p ^ m + 3 * p ^ m = p ^ (m + 1) := by
        have h3 : (p - 4) + 1 + 3 = p := by omega
        calc (p - 4) * p ^ m + p ^ m + 3 * p ^ m = ((p - 4) + 1 + 3) * p ^ m := by ring
          _ = p * p ^ m := by rw [h3]
          _ = p ^ (m + 1) := (_root_.pow_succ' p m).symm
      dsimp only [A]; omega
    have hsub_ge : 3 * p ^ m ≤ p ^ (m + 1) - A := by omega
    have hpm_pos : 1 ≤ p ^ m := Nat.one_le_pow m p hp.out.pos
    have h1 : (p - 1) * (3 * p ^ m) ≤ (p - 1) * (p ^ (m + 1) - A) := Nat.mul_le_mul_left _ hsub_ge
    have hs_le : s ≤ (p - 1) * (p ^ (m + 1) - A) := by
      have : p - 1 ≤ (p - 1) * (3 * p ^ m) := Nat.le_mul_of_pos_right _ (by positivity)
      omega
    have h2 : (2 * p - 2) * p ^ m ≤ (p - 1) * (p ^ (m + 1) - A) - s := by
      have hpm1_ge : p - 1 ≤ (p - 1) * p ^ m := Nat.le_mul_of_pos_right _ hpm_pos
      have h3 : (2 * p - 2) * p ^ m + (p - 1) * p ^ m ≤ (p - 1) * (3 * p ^ m) := by
        have : (2 * p - 2) + (p - 1) ≤ (p - 1) * 3 := by omega
        calc (2 * p - 2) * p ^ m + (p - 1) * p ^ m = ((2 * p - 2) + (p - 1)) * p ^ m := (Nat.add_mul _ _ _).symm
          _ ≤ ((p - 1) * 3) * p ^ m := Nat.mul_le_mul_right _ this
          _ = (p - 1) * (3 * p ^ m) := mul_assoc _ _ _
      omega
    have h3 : p ^ (m + 2) ≤ (2 * p - 2) * p ^ m * (p - 1) := by
      have hpp : p * p ≤ (2 * p - 2) * (p - 1) := by
        zify [show 1 ≤ p by omega, show 2 ≤ 2 * p by omega]; nlinarith
      calc p ^ (m + 2) = p * p * p ^ m := by
            rw [show m + 2 = (m + 1) + 1 by omega, _root_.pow_succ', _root_.pow_succ']; ring
        _ ≤ (2 * p - 2) * (p - 1) * p ^ m := Nat.mul_le_mul_right _ hpp
        _ = (2 * p - 2) * p ^ m * (p - 1) := by ring
    exact le_trans h3 (Nat.mul_le_mul_right (p - 1) h2)
  have hz_gal : ∀ g : Gp p, (∀ a : k, g • ι a = ι a) →
      ‖g • z - ((((cyclotomicGp (p := p) g : ℤ_[p]) : ℚ_[p]) : ℂ_[p]) ^ s) * z‖ ≤ ‖(p : ℂ_[p])‖ := fun g hg_fix =>
    norm_smul_sub_cyclotomic_le_p_of_acris_gal g (r j_lo) s (b j_lo) (yRem j_lo) (hyRem_pd j_lo) (by
      rw [← hxL_eq j_lo, hxL_mk j_lo]; exact hgal_y g hg_fix j_lo)
  exact not_exists_twisted_norm_pow_of_smul_sub_le_finite hp5 ι m hs hA_lt hA_ne hgap z hz_norm hz_gal

/-- Step 1 of straddling `CR`: normalize lifts `eL j ∈ E.fil (r j)` starting from `j_hi`
(`s < r j_hi`) so that the extension cocycle `cW j` vanishes whenever `r (finNext hd j) ≤ s`. -/
private lemma cr_straddling_normalize
    {k : Type*} [Field k] [CharP k p] (hperf : Function.Surjective (frobenius k p))
    {d : ℕ} (hd : 0 < d) (r : Fin d → ℕ) (hr : ∀ j, r j < p - 1) (uM : kˣ)
    (s : ℕ) (hs : s < p - 1) (uA : (@WittMod p ⟨hp.out⟩ k _ 1)ˣ)
    (j_hi : Fin d) (hj_hi : s < r j_hi)
    {E : FLModule (@WittMod p ⟨hp.out⟩ k _ 1) (@WittMod.frob p ⟨hp.out⟩ k _ _ 1) p}
    (S : FLModule.StrictShortExact
      (FLModule.rankOneUnit (WittMod p k 1) (WittMod.frob p k 1) p s hs uA) E
      (FLModule.cyclicSimpleWittModOne (p := p) k hperf d hd r hr uM)) :
    letI : Fact p.Prime := ⟨hp.out⟩
    let eW := WittMod.equivModOne p hperf
    let uk : Fin d → kˣ := fun j => if (finNext hd j).val = 0 then uM else 1
    ∃ (eL : Fin d → E.Carrier) (heL_fil : ∀ j, eL j ∈ E.fil (r j))
      (cW : Fin d → WittMod p k 1),
      (∀ j, S.π.toLinearMap (eL j) = Pi.single j (1 : k)) ∧
      (∀ j, S.ι.toLinearMap (cW j) =
        E.divFrob (r j) ⟨eL j, heL_fil j⟩ - eW.symm (uk j).val • eL (finNext hd j)) ∧
      (∀ j, r (finNext hd j) ≤ s → cW j = 0) := by
  classical
  have : Fact p.Prime := ⟨hp.out⟩
  let eW := WittMod.equivModOne p hperf
  let M := FLModule.cyclicSimpleWittModOne (p := p) k hperf d hd r hr uM
  let A := FLModule.rankOneUnit (WittMod p k 1) (WittMod.frob p k 1) p s hs uA
  let uk : Fin d → kˣ := fun j => if (finNext hd j).val = 0 then uM else 1
  have hex_eL0 : ∀ j : Fin d, ∃ x ∈ E.fil (r j), S.π.toLinearMap x = Pi.single j (1 : k) := fun j => by
    have he_fil : (Pi.single j (1 : k) : Fin d → k) ∈ M.fil (r j) :=
      fun m hm => Pi.single_eq_of_ne (fun h => by subst h; omega) 1
    have hmem : (Pi.single j (1 : k) : Fin d → k) ∈ Submodule.map S.π.toLinearMap (E.fil (r j)) := by
      rw [S.strict_π (r j)]; exact he_fil
    rcases hmem with ⟨x, hx, hπ⟩; exact ⟨x, hx, hπ⟩
  let eL0 : Fin d → E.Carrier := fun j => (hex_eL0 j).choose
  have heL0_fil : ∀ j : Fin d, eL0 j ∈ E.fil (r j) := fun j => (hex_eL0 j).choose_spec.1
  have heL0_π : ∀ j : Fin d, S.π.toLinearMap (eL0 j) = Pi.single j (1 : k) := fun j => (hex_eL0 j).choose_spec.2
  have hex_c0 : ∀ j : Fin d, ∃ c : WittMod p k 1,
      S.ι.toLinearMap c = E.divFrob (r j) ⟨eL0 j, heL0_fil j⟩ - eW.symm (uk j).val • eL0 (finNext hd j) := fun j => by
    have hker : E.divFrob (r j) ⟨eL0 j, heL0_fil j⟩ - eW.symm (uk j).val • eL0 (finNext hd j) ∈
        LinearMap.ker S.π.toLinearMap := by
      rw [LinearMap.mem_ker, map_sub, map_smul, heL0_π (finNext hd j)]
      have hcomm := S.π.comm_divFrob (r j) ⟨eL0 j, heL0_fil j⟩
      change S.π.toLinearMap (E.divFrob (r j) ⟨eL0 j, heL0_fil j⟩) = M.divFrob (r j) ⟨S.π.toLinearMap (eL0 j), _⟩ at hcomm
      rw [hcomm]
      have he_fil : (Pi.single j (1 : k) : Fin d → k) ∈ M.fil (r j) :=
        fun m hm => Pi.single_eq_of_ne (fun h => by subst h; omega) 1
      have hsub : (⟨S.π.toLinearMap (eL0 j), S.π.map_fil (r j) ⟨eL0 j, heL0_fil j, rfl⟩⟩ : M.fil (r j)) =
          ⟨Pi.single j (1 : k), he_fil⟩ := Subtype.ext (heL0_π j)
      rw [hsub]
      let eNext : M.Carrier := Pi.single (finNext hd j) (1 : k)
      have hdivM : M.divFrob (r j) ⟨Pi.single j (1 : k), he_fil⟩ = eW.symm (uk j).val • eNext := by
        have h1 := FLModule.cyclicSimple_divFrob_single (p := p) k d hd r hr uM j
        change (FLModule.cyclicSimple (p := p) k d hd r hr uM).divFrob (r j) ⟨Pi.single j (1 : k), he_fil⟩ =
          eW (eW.symm (uk j).val) • (Pi.single (finNext hd j) (1 : k) : Fin d → k)
        rw [eW.apply_symm_apply]; simpa [uk, apply_ite Units.val] using h1
      rw [hdivM, sub_self]
    rw [← S.exact] at hker; exact hker
  let c0 : Fin d → WittMod p k 1 := fun j => (hex_c0 j).choose
  have hc0 : ∀ j : Fin d, S.ι.toLinearMap (c0 j) =
      E.divFrob (r j) ⟨eL0 j, heL0_fil j⟩ - eW.symm (uk j).val • eL0 (finNext hd j) :=
    fun j => (hex_c0 j).choose_spec
  let idx : ℕ → Fin d := fun n => ⟨(j_hi.val + n) % d, Nat.mod_lt _ hd⟩
  let uAk : kˣ := Units.map eW.toMonoidHom uA
  let bSeq : ℕ → k := Nat.rec 0 fun t prev =>
    if r (idx (t + 1)) ≤ s then
      (uk (idx t)).inv * (eW (c0 (idx t)) + if r (idx t) = s then uAk.val * prev ^ p else 0)
    else 0
  let pos : Fin d → ℕ := fun j => if j = j_hi then d else (j.val + d - j_hi.val) % d
  have hpos_range : ∀ j : Fin d, 1 ≤ pos j ∧ pos j ≤ d := fun j => by
    dsimp only [pos]; split_ifs with hj
    · exact ⟨hd, le_rfl⟩
    · refine ⟨?_, le_of_lt (Nat.mod_lt _ hd)⟩
      by_contra h0
      have hmod0 : (j.val + d - j_hi.val) % d = 0 := by omega
      apply hj; apply Fin.ext
      by_cases hle' : j_hi.val ≤ j.val
      · have h1 : j.val + d - j_hi.val = d + (j.val - j_hi.val) := by omega
        rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : j.val - j_hi.val < d)] at hmod0; omega
      · rw [Nat.mod_eq_of_lt (by omega : j.val + d - j_hi.val < d)] at hmod0; omega
  have hidx_pos : ∀ j : Fin d, idx (pos j) = j := fun j => by
    apply Fin.ext; dsimp only [idx, pos]; split_ifs with hj
    · subst hj; rw [Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
    · rw [Nat.add_mod_mod]
      have h1 : j_hi.val + (j.val + d - j_hi.val) = j.val + d := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
  have hidx_prev : ∀ j : Fin d, idx (pos j - 1) = finPrev hd j := fun j => by
    have hnext : finNext hd (idx (pos j - 1)) = idx (pos j) := by
      apply Fin.ext; dsimp only [finNext, idx]; rw [Nat.mod_add_mod, add_assoc, Nat.sub_add_cancel (hpos_range j).1]
    rw [hidx_pos j] at hnext
    have h := congrArg (finPrev hd) hnext; rwa [finPrev_finNext] at h
  let b : Fin d → WittMod p k 1 := fun j => eW.symm (bSeq (pos j))
  have hb_fil : ∀ j : Fin d, b j ∈ A.fil (r j) := fun j => by
    by_cases hrs_j : r j ≤ s
    · simp [A, FLModule.rankOneUnit, hrs_j]
    · have hb0 : bSeq (pos j) = 0 := by
        have hp1 : pos j = (pos j - 1) + 1 := (Nat.sub_add_cancel (hpos_range j).1).symm
        rw [hp1]; simp only [bSeq]; rw [show (pos j - 1) + 1 = pos j from hp1.symm, hidx_pos j, if_neg hrs_j]
      dsimp only [b]; rw [hb0, map_zero]; exact Submodule.zero_mem _
  let eL : Fin d → E.Carrier := fun j => eL0 j + S.ι.toLinearMap (b j)
  have heL_fil : ∀ j : Fin d, eL j ∈ E.fil (r j) := fun j =>
    Submodule.add_mem _ (heL0_fil j) (S.ι.map_fil (r j) ⟨b j, hb_fil j, rfl⟩)
  have heL_π : ∀ j : Fin d, S.π.toLinearMap (eL j) = Pi.single j (1 : k) := fun j => by
    have hker : S.ι.toLinearMap (b j) ∈ LinearMap.ker S.π.toLinearMap := S.exact ▸ ⟨b j, rfl⟩
    dsimp only [eL]; rw [map_add, LinearMap.mem_ker.mp hker, add_zero, heL0_π j]
  let cW : Fin d → WittMod p k 1 := fun j =>
    c0 j + A.divFrob (r j) ⟨b j, hb_fil j⟩ - eW.symm (uk j).val * b (finNext hd j)
  have hcW : ∀ j : Fin d, S.ι.toLinearMap (cW j) =
      E.divFrob (r j) ⟨eL j, heL_fil j⟩ - eW.symm (uk j).val • eL (finNext hd j) := fun j => by
    have hsub : (⟨eL j, heL_fil j⟩ : E.fil (r j)) =
        ⟨eL0 j, heL0_fil j⟩ + ⟨S.ι.toLinearMap (b j), S.ι.map_fil (r j) ⟨b j, hb_fil j, rfl⟩⟩ := Subtype.ext rfl
    rw [hsub, map_add, ← S.ι.comm_divFrob (r j) ⟨b j, hb_fil j⟩]
    dsimp only [cW, eL]
    rw [map_sub, map_add, hc0 j,
      show eW.symm (uk j).val * b (finNext hd j) = eW.symm (uk j).val • b (finNext hd j) from rfl,
      map_smul, smul_add]; abel
  have hcW_norm : ∀ j : Fin d, r (finNext hd j) ≤ s → cW j = 0 := fun j hrn => by
    apply eW.injective
    dsimp only [cW]
    rw [map_zero, map_sub, map_add, map_mul, eW.apply_symm_apply]
    set j' := finNext hd j
    have hprev_j' : finPrev hd j' = j := finPrev_finNext hd j
    have hA_div : eW (A.divFrob (r j) ⟨b j, hb_fil j⟩) =
        if r j = s then uAk.val * (bSeq (pos j)) ^ p else 0 := by
      by_cases hEq : r j = s
      · simp only [A, FLModule.rankOneUnit, hEq, le_refl, dite_true, ↓reduceIte, LinearMap.coe_mk,
          AddHom.coe_mk, Nat.sub_self, pow_zero, one_smul, map_mul]
        rw [WittMod.equivModOne_frob p hperf, frobenius_def, eW.apply_symm_apply]; rfl
      · by_cases hlt : r j < s
        · have hle : r j ≤ s := le_of_lt hlt
          simp only [A, FLModule.rankOneUnit, hle, dite_true, hEq, ↓reduceIte, LinearMap.coe_mk, AddHom.coe_mk]
          have hp0 : (p : WittMod p k 1) = 0 := by
            apply eW.injective; rw [map_natCast, map_zero, CharP.cast_eq_zero]
          have hpow0 : (p : WittMod p k 1) ^ (s - r j) = 0 := by
            rw [show s - r j = (s - r j - 1) + 1 by omega, pow_succ, hp0, mul_zero]
          have hsm : (p ^ (s - r j) : ℕ) • (uA.val * WittMod.frob p k 1 (b j)) =
              ((p : WittMod p k 1) ^ (s - r j)) • (uA.val * WittMod.frob p k 1 (b j)) := by
            rw [← Nat.cast_smul_eq_nsmul (WittMod p k 1), Nat.cast_pow]
          rw [hsm, hpow0, zero_smul, map_zero]
        · have hnot : ¬ (r j ≤ s) := by omega
          simp only [A, FLModule.rankOneUnit, hnot, dite_false, hEq, ↓reduceIte, LinearMap.zero_apply, map_zero]
    rw [hA_div]
    have hb_j' : eW (b j') = bSeq (pos j') := eW.apply_symm_apply _
    rw [hb_j']
    have hp1 : pos j' = (pos j' - 1) + 1 := (Nat.sub_add_cancel (hpos_range j').1).symm
    conv_lhs => rw [hp1]
    simp only [bSeq]
    rw [show (pos j' - 1) + 1 = pos j' from hp1.symm, hidx_pos j', hidx_prev j', hprev_j', if_pos hrn]
    have hmul : (uk j).val * ((uk j).inv * (eW (c0 j) + if r j = s then uAk.val * bSeq (pos j' - 1) ^ p else 0)) =
        eW (c0 j) + if r j = s then uAk.val * bSeq (pos j' - 1) ^ p else 0 := by
      rw [← mul_assoc, (uk j).val_inv, one_mul]
    rw [hmul]
    by_cases hprev0 : pos j' - 1 = 0
    · have hj_eq : j = j_hi := by
        rw [← hprev_j', ← hidx_prev j', hprev0]; apply Fin.ext; simp [idx, Nat.mod_eq_of_lt j_hi.isLt]
      have hne_s : r j ≠ s := by rw [hj_eq]; omega
      rw [if_neg hne_s, if_neg hne_s, add_zero, sub_self]
    · have hpos_j : pos j = pos j' - 1 := by
        have hlt : pos j' - 1 < d := by have := (hpos_range j').2; omega
        have hne : j ≠ j_hi := by
          intro heq
          have h1 : idx (pos j' - 1) = idx 0 := by
            rw [hidx_prev j', hprev_j', heq]; apply Fin.ext; simp [idx, Nat.mod_eq_of_lt j_hi.isLt]
          have h2 : (j_hi.val + (pos j' - 1)) % d = j_hi.val := by
            simpa [idx, Nat.mod_eq_of_lt j_hi.isLt] using congrArg Fin.val h1
          have h3 : (pos j' - 1) % d = 0 := by
            have h4 : (j_hi.val + (pos j' - 1)) % d = (j_hi.val + 0) % d := by
              rw [h2, add_zero, Nat.mod_eq_of_lt j_hi.isLt]
            have h5 := Nat.ModEq.add_left_cancel' j_hi.val h4
            change (pos j' - 1) % d = 0 % d at h5
            rwa [Nat.zero_mod] at h5
          rw [Nat.mod_eq_of_lt hlt] at h3; exact hprev0 h3
        have hval : j.val = (j_hi.val + (pos j' - 1)) % d := by
          have := congrArg Fin.val (hidx_prev j'); rw [hprev_j'] at this; exact this.symm
        dsimp only [pos]; rw [if_neg hne]
        by_cases hsum : j_hi.val + (pos j' - 1) < d
        · rw [Nat.mod_eq_of_lt hsum] at hval
          have h1 : j.val + d - j_hi.val = d + (pos j' - 1) := by omega
          rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt hlt]
        · have h1 : (j_hi.val + (pos j' - 1)) % d = j_hi.val + (pos j' - 1) - d := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [h1] at hval
          have h2 : j.val + d - j_hi.val = pos j' - 1 := by omega
          rw [h2, Nat.mod_eq_of_lt hlt]
      rw [hpos_j, sub_self]
  exact ⟨eL, heL_fil, cW, heL_π, hcW, hcW_norm⟩

set_option maxHeartbeats 2400000 in
/-- Step 2 of straddling `CR`: given normalized lifts `(eL, cW)` and a Galois-equivariant
splitting `τ`, construct the twisted `AcrisMod 1` system `(vk, ck, y)` and derive `∀ j, cW j = 0`. -/
private lemma cr_straddling_cW_eq_zero.{u, w}
    (hp5 : 5 ≤ p)
    {k : Type u} [Field k] [CharP k p] [Fintype k]
    (hperf : Function.Surjective (frobenius k p))
    (ι : k →+* OFlat (p := p))
    {Γ : Type w} [Group Γ] (ψ : Γ →* Gp p)
    (hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x)
    (hψ_K0 : ∀ g : Gp p, (∀ x : k, g • ι x = ι x) → g ∈ Set.range ψ)
    {d : ℕ} (hd : 0 < d) (r : Fin d → ℕ) (hr : ∀ j, r j < p - 1) (uM : kˣ)
    (s : ℕ) (hs : s < p - 1) (uA : (@WittMod p ⟨hp.out⟩ k _ 1)ˣ)
    (hs2 : s + 2 < p) (j_lo : Fin d) (hj_lo : r j_lo < s)
    {E : FLModule.{u, u} (@WittMod p ⟨hp.out⟩ k _ 1) (@WittMod.frob p ⟨hp.out⟩ k _ _ 1) p}
    (S : FLModule.StrictShortExact
      (FLModule.rankOneUnit (WittMod p k 1) (WittMod.frob p k 1) p s hs uA) E
      (FLModule.cyclicSimpleWittModOne (p := p) k hperf d hd r hr uM))
    (τ : TcrisHom E (AcrisModUnramTarget (p := p) ι 1 ψ hfix) →+
      TcrisHom (FLModule.cyclicSimpleWittModOne (p := p) k hperf d hd r hr uM)
        (AcrisModUnramTarget (p := p) ι 1 ψ hfix))
    (hτ_gal : ∀ g t, τ (TcrisHom.galAction E (AcrisModUnramTarget (p := p) ι 1 ψ hfix) g t) =
      TcrisHom.galAction _ (AcrisModUnramTarget (p := p) ι 1 ψ hfix) g (τ t))
    (hτ_sec : ∀ g, τ (TcrisHom.map (AcrisModUnramTarget (p := p) ι 1 ψ hfix) S.π g) = g)
    (eL : Fin d → E.Carrier) (heL_fil : ∀ j, eL j ∈ E.fil (r j))
    (cW : Fin d → (@WittMod p ⟨hp.out⟩ k _ 1))
    (hcW : ∀ j, S.ι.toLinearMap (cW j) =
      E.divFrob (r j) ⟨eL j, heL_fil j⟩ -
        (WittMod.equivModOne p hperf).symm (if (finNext hd j).val = 0 then uM.val else 1) • eL (finNext hd j))
    (hcW_norm : ∀ j, r (finNext hd j) ≤ s → cW j = 0) :
    ∀ j : Fin d, cW j = 0 := by
  classical
  have : Fact p.Prime := ⟨hp.out⟩
  let eW := WittMod.equivModOne p hperf
  let P := AcrisModUnramTarget (p := p) ι 1 ψ hfix
  let M := FLModule.cyclicSimpleWittModOne (p := p) k hperf d hd r hr uM
  let A := FLModule.rankOneUnit (WittMod p k 1) (WittMod.frob p k 1) p s hs uA
  let uk : Fin d → kˣ := fun j => if (finNext hd j).val = 0 then uM else 1
  let uAk : kˣ := Units.map eW.toMonoidHom uA
  have hcW' : ∀ j, S.ι.toLinearMap (cW j) =
      E.divFrob (r j) ⟨eL j, heL_fil j⟩ - eW.symm (uk j).val • eL (finNext hd j) := fun j => by
    have huk : (uk j).val = if (finNext hd j).val = 0 then uM.val else 1 := by dsimp only [uk]; split_ifs <;> rfl
    rw [huk]; exact hcW j
  by_contra hnot; push Not at hnot
  have hM_dev : FLModule.HasCyclicSimpleDevissage (p := p) hperf M :=
    FLModule.HasCyclicSimpleDevissage.cyclicSimple M d hd r hr uM
      ⟨FLModule.Hom.id M, FLModule.Hom.id M, FLModule.Hom.ext (fun _ => rfl), FLModule.Hom.ext (fun _ => rfl)⟩
  obtain ⟨_, hSE_exact, hSE_surj⟩ :=
    TcrisHom.shortExact_unram_of_cyclicSimpleDevissage (p := p) hperf ι ψ hfix S hM_dev
  have hkill : ∀ h : TcrisHom E P, TcrisHom.map P S.ι h = 0 → τ h = 0 → h = 0 := by
    intro h hι hτ0
    obtain ⟨g, hg⟩ := (hSE_exact h).mp hι
    have hg0 : g = 0 := by rw [← hτ_sec g, hg, hτ0]
    rw [← hg, hg0, map_zero]
  obtain ⟨αA, hαA_pow, _, _⟩ :=
    TcrisHom.exists_linearEquiv_rankOneUnit_zpModOne hperf ι s hs uA ψ hfix
  let tαA : Acris (p := p) := Acris.ofAinf (WittVector.teichmuller p αA.val)
  let tαAInv : Acris (p := p) := Acris.ofAinf (WittVector.teichmuller p αA.inv)
  have htαA_inv : tαA * tαAInv = 1 := by
    dsimp only [tαA, tαAInv]
    rw [← map_mul, ← map_mul (WittVector.teichmuller p), αA.val_inv, map_one (WittVector.teichmuller p), map_one]
  have htαA_frob : Acris.frob tαA = Acris.ofWitt ι (WittVector.teichmuller p uAk.val) * tαA := by
    have hα_frob : αA.val ^ p = ι uAk.val * αA.val := by
      calc αA.val ^ p = αA.val ^ ((p - 1) + 1) := by rw [Nat.sub_add_cancel hp.out.pos]
        _ = αA.val ^ (p - 1) * αA.val := pow_succ _ _
        _ = ι uAk.val * αA.val := by rw [hαA_pow]; rfl
    rw [Acris.frob, Acris.act_ofAinf]
    change Acris.ofAinf (frobEnd (WittVector.teichmuller p αA.val)) =
      Acris.ofAinf (WittVector.map ι (WittVector.teichmuller p uAk.val)) * Acris.ofAinf (WittVector.teichmuller p αA.val)
    rw [← map_mul, WittVector.map_teichmuller, ← map_mul (WittVector.teichmuller p), ← hα_frob,
      frobEnd_teichmuller, ← map_pow (WittVector.teichmuller p)]
  have huA_mk : AcrisMod.ofWittMod (p := p) ι 1 uA.val =
      AcrisMod.mk 1 (Acris.ofWitt ι (WittVector.teichmuller p uAk.val)) := by
    have heq : uA.val = WittMod.mk p k 1 (WittVector.teichmuller p uAk.val) := by
      apply eW.injective; rw [WittMod.equivModOne_mk, WittVector.teichmuller_coeff_zero]; rfl
    rw [heq, AcrisMod.ofWittMod_mk]
  have htαAInv_frob : Acris.frob tαAInv * Acris.ofWitt ι (WittVector.teichmuller p uAk.val) = tαAInv := by
    have h1 : Acris.frob tαA * Acris.frob tαAInv = 1 := by rw [← map_mul, htαA_inv, map_one]
    calc Acris.frob tαAInv * Acris.ofWitt ι (WittVector.teichmuller p uAk.val)
        = (Acris.ofWitt ι (WittVector.teichmuller p uAk.val) * (tαA * tαAInv)) * Acris.frob tαAInv := by
            rw [htαA_inv, mul_one]; ring
      _ = (Acris.frob tαA * Acris.frob tαAInv) * tαAInv := by rw [htαA_frob]; ring
      _ = tαAInv := by rw [h1, one_mul]
  let xgen : AcrisMod (p := p) 1 := AcrisMod.mk 1 (tαA * Acris.tPrim (p := p) ^ s)
  have hgen_fil : xgen ∈ P.fil s :=
    Ideal.mem_map_of_mem (AcrisMod.mk (p := p) 1).toRingHom (Ideal.mul_mem_left _ _ (Acris.tPrim_pow_mem_pdFil s))
  have hgen_fix : P.divFrob s (Nat.le_of_lt hs) ⟨xgen, hgen_fil⟩ =
      @HSMul.hSMul (WittMod p k 1) P.Carrier P.Carrier instHSMul uA.val xgen := by
    change AcrisMod.divFrob 1 s (Nat.le_of_lt hs) ⟨xgen, hgen_fil⟩ = AcrisMod.ofWittMod (p := p) ι 1 uA.val * xgen
    have hsub : (⟨xgen, hgen_fil⟩ : (AcrisMod.fil (p := p) 1 s).restrictScalars ℤ_[p]) =
        ⟨AcrisMod.mk 1 (Acris.tPrim (p := p) ^ s * tαA),
          Ideal.mem_map_of_mem (AcrisMod.mk (p := p) 1).toRingHom (Ideal.mul_mem_right _ _ (Acris.tPrim_pow_mem_pdFil s))⟩ :=
      Subtype.ext (congrArg (AcrisMod.mk 1) (mul_comm _ _))
    rw [hsub, AcrisMod.divFrob_mk 1 s (Nat.le_of_lt hs) ⟨Acris.tPrim (p := p) ^ s * tαA, Ideal.mul_mem_right _ _ (Acris.tPrim_pow_mem_pdFil s)⟩,
      Acris.divFrob_mul_right s (Nat.le_of_lt hs) ⟨Acris.tPrim (p := p) ^ s, Acris.tPrim_pow_mem_pdFil s⟩ tαA,
      Acris.divFrob_tPrim_pow s (Nat.le_of_lt hs), htαA_frob, huA_mk]
    dsimp only [xgen]; rw [← map_mul]; congr 1; ring
  let genA : TcrisHom A P := (TcrisHom.equivRankOneUnit P s hs uA).symm ⟨⟨xgen, hgen_fil⟩, hgen_fix⟩
  have hgenA_one : (genA.toLinearMap 1 : AcrisMod (p := p) 1) = xgen := by
    change AcrisMod.ofWittMod (p := p) ι 1 (1 : WittMod p k 1) * xgen = xgen; rw [map_one, one_mul]
  obtain ⟨f₀, hf₀⟩ := hSE_surj genA
  let fMap : TcrisHom E P := f₀ - TcrisHom.map P S.π (τ f₀)
  have hf_ι : TcrisHom.map P S.ι fMap = genA := by
    change TcrisHom.map P S.ι (f₀ - TcrisHom.map P S.π (τ f₀)) = genA
    rw [map_sub, hf₀, (hSE_exact _).mpr ⟨τ f₀, rfl⟩, sub_zero]
  have hf_τ : τ fMap = 0 := by
    change τ (f₀ - TcrisHom.map P S.π (τ f₀)) = 0; rw [map_sub, hτ_sec, sub_self]
  let fL : Fin d → AcrisMod (p := p) 1 := fun j => fMap.toLinearMap (eL j)
  let y : Fin d → AcrisMod (p := p) 1 := fun j => AcrisMod.mk 1 tαAInv * fL j
  have hy_fil : ∀ j, y j ∈ AcrisMod.fil (p := p) 1 (r j) := fun j =>
    Ideal.mul_mem_left _ _ (fMap.map_fil (r j) (Nat.le_of_lt (hr j)) ⟨eL j, heL_fil j, rfl⟩)
  let vk : Fin d → kˣ := fun j => uAk⁻¹ * uk j
  let ck : Fin d → k := fun j => eW (uA.inv * cW j)
  have hdiv_y : ∀ j : Fin d,
      AcrisMod.divFrob 1 (r j) (Nat.le_of_lt (hr j)) ⟨y j, hy_fil j⟩ -
        AcrisMod.ofWittMod (p := p) ι 1 (eW.symm (vk j).val) * y (finNext hd j) =
      AcrisMod.ofWittMod (p := p) ι 1 (eW.symm (ck j)) * AcrisMod.mk 1 (Acris.tPrim (p := p) ^ s) := by
    intro j
    let fe : AcrisMod (p := p) 1 := fL j
    have hfe_fil : fe ∈ AcrisMod.fil (p := p) 1 (r j) :=
      fMap.map_fil (r j) (Nat.le_of_lt (hr j)) ⟨eL j, heL_fil j, rfl⟩
    have hdiv_fe : AcrisMod.divFrob 1 (r j) (Nat.le_of_lt (hr j)) ⟨fe, hfe_fil⟩ -
        AcrisMod.ofWittMod (p := p) ι 1 (eW.symm (uk j).val) * fL (finNext hd j) =
        AcrisMod.ofWittMod (p := p) ι 1 (cW j) * xgen := by
      have hcomm := fMap.comm_divFrob (r j) (Nat.le_of_lt (hr j)) ⟨eL j, heL_fil j⟩
      have hsub := congrArg fMap.toLinearMap (hcW' j).symm
      rw [map_sub, map_smul] at hsub
      have hfι_c : (fMap.toLinearMap (S.ι.toLinearMap (cW j)) : AcrisMod (p := p) 1) =
          AcrisMod.ofWittMod (p := p) ι 1 (cW j) * xgen := by
        have h1 := congrArg (fun t : TcrisHom A P => (t.toLinearMap (cW j) : AcrisMod (p := p) 1)) hf_ι
        change (fMap.toLinearMap (S.ι.toLinearMap (cW j)) : AcrisMod (p := p) 1) = genA.toLinearMap (cW j) at h1
        have hc1 : cW j = cW j • (1 : WittMod p k 1) := by rw [smul_eq_mul, mul_one]
        rw [h1, hc1, map_smul, hgenA_one, ← hc1]; rfl
      rw [hfι_c, hcomm] at hsub; exact hsub
    obtain ⟨fe_lift, hfe_pd, hfe_mk⟩ := (AcrisMod.mem_fil_iff (p := p) 1 (r j) fe).mp hfe_fil
    have hmul_pd : fe_lift * tαAInv ∈ Acris.pdFil (p := p) (r j) := Ideal.mul_mem_right _ _ hfe_pd
    have hy_sub : (⟨y j, hy_fil j⟩ : (AcrisMod.fil (p := p) 1 (r j)).restrictScalars ℤ_[p]) =
        ⟨AcrisMod.mk 1 (fe_lift * tαAInv), Ideal.mem_map_of_mem (AcrisMod.mk (p := p) 1).toRingHom hmul_pd⟩ :=
      Subtype.ext (by dsimp only [y, fe]; rw [map_mul, hfe_mk, mul_comm])
    have hfe_sub : (⟨fe, hfe_fil⟩ : (AcrisMod.fil (p := p) 1 (r j)).restrictScalars ℤ_[p]) =
        ⟨AcrisMod.mk 1 fe_lift, Ideal.mem_map_of_mem (AcrisMod.mk (p := p) 1).toRingHom hfe_pd⟩ :=
      Subtype.ext hfe_mk.symm
    rw [hy_sub, AcrisMod.divFrob_mk 1 (r j) (Nat.le_of_lt (hr j)) ⟨fe_lift * tαAInv, hmul_pd⟩,
      Acris.divFrob_mul_right (r j) (Nat.le_of_lt (hr j)) ⟨fe_lift, hfe_pd⟩ tαAInv, map_mul]
    have hdiv_fe_eq : AcrisMod.mk 1 (Acris.divFrob (r j) (Nat.le_of_lt (hr j)) ⟨fe_lift, hfe_pd⟩) =
        AcrisMod.ofWittMod (p := p) ι 1 (eW.symm (uk j).val) * fL (finNext hd j) +
          AcrisMod.ofWittMod (p := p) ι 1 (cW j) * xgen := by
      have h1 := AcrisMod.divFrob_mk 1 (r j) (Nat.le_of_lt (hr j)) ⟨fe_lift, hfe_pd⟩
      rw [← hfe_sub] at h1; rw [← h1]; linear_combination hdiv_fe
    rw [hdiv_fe_eq]
    have hinv_frob : AcrisMod.mk (p := p) 1 (Acris.frob tαAInv) =
        AcrisMod.ofWittMod (p := p) ι 1 uA.inv * AcrisMod.mk 1 tαAInv := by
      have h1 : AcrisMod.ofWittMod (p := p) ι 1 uA.val * AcrisMod.mk 1 (Acris.frob tαAInv) = AcrisMod.mk 1 tαAInv := by
        rw [huA_mk, ← map_mul, mul_comm, htαAInv_frob]
      calc AcrisMod.mk (p := p) 1 (Acris.frob tαAInv)
          = (AcrisMod.ofWittMod (p := p) ι 1 uA.inv * AcrisMod.ofWittMod (p := p) ι 1 uA.val) *
              AcrisMod.mk 1 (Acris.frob tαAInv) := by rw [← map_mul, uA.inv_val, map_one, one_mul]
        _ = AcrisMod.ofWittMod (p := p) ι 1 uA.inv *
              (AcrisMod.ofWittMod (p := p) ι 1 uA.val * AcrisMod.mk 1 (Acris.frob tαAInv)) := by ring
        _ = AcrisMod.ofWittMod (p := p) ι 1 uA.inv * AcrisMod.mk 1 tαAInv := by rw [h1]
    rw [hinv_frob]
    have hvk_eq : eW.symm (vk j).val = uA.inv * eW.symm (uk j).val := by
      apply eW.injective; rw [eW.apply_symm_apply, map_mul, eW.apply_symm_apply]; rfl
    have hck_eq : eW.symm (ck j) = uA.inv * cW j := eW.symm_apply_apply _
    have hprod_tα : AcrisMod.mk (p := p) 1 tαAInv * xgen = AcrisMod.mk 1 (Acris.tPrim (p := p) ^ s) := by
      dsimp only [xgen]; rw [← map_mul, ← mul_assoc, mul_comm tαAInv tαA, htαA_inv, one_mul]
    rw [hvk_eq, hck_eq, map_mul, map_mul]
    dsimp only [y]
    linear_combination (AcrisMod.ofWittMod (p := p) ι 1 uA.inv * AcrisMod.ofWittMod (p := p) ι 1 (cW j)) * hprod_tα
  have hgal_y : ∀ g : Gp p, (∀ a : k, g • ι a = ι a) → ∀ j : Fin d,
      AcrisMod.galAct (p := p) 1 g (y j) = ((cyclotomicGp (p := p) g : ℤ_[p]) ^ s) • y j := by
    intro g hg_fix j
    obtain ⟨γ, hγ⟩ := hψ_K0 g hg_fix
    have hpow_g : (g • αA.val * αA.inv) ^ p = g • αA.val * αA.inv := by
      have h1 : (g • αA.val) ^ (p - 1) = αA.val ^ (p - 1) := by
        have hsp : (g • αA.val) ^ (p - 1) = g • (αA.val ^ (p - 1)) :=
          (map_pow (MulSemiringAction.toRingHom (Gp p) (OFlat (p := p)) g) αA.val (p - 1)).symm
        rw [hsp, hαA_pow, hg_fix]
      have h2 : (g • αA.val * αA.inv) ^ (p - 1) = 1 := by
        rw [mul_pow, h1, ← mul_pow, αA.val_inv, one_pow]
      calc (g • αA.val * αA.inv) ^ p = (g • αA.val * αA.inv) ^ ((p - 1) + 1) := by rw [Nat.sub_add_cancel hp.out.pos]
        _ = (g • αA.val * αA.inv) ^ (p - 1) * (g • αA.val * αA.inv) := pow_succ _ _
        _ = g • αA.val * αA.inv := by rw [h2, one_mul]
    let K := FractionRing (OFlat (p := p))
    obtain ⟨m, hm⟩ := eq_natCast_of_pow_prime_eq_self (p := p) (algebraMap (OFlat (p := p)) K (g • αA.val * αA.inv))
      (by rw [← map_pow, hpow_g])
    have hm_mul : g • αA.val = (m.val : OFlat (p := p)) * αA.val := by
      have hmO : (m.val : OFlat (p := p)) = g • αA.val * αA.inv :=
        IsFractionRing.injective (OFlat (p := p)) K (by simpa using hm)
      calc g • αA.val = (g • αA.val * αA.inv) * αA.val := by rw [mul_assoc, αA.inv_val, mul_one]
        _ = (m.val : OFlat (p := p)) * αA.val := by rw [hmO]
    have htα_gal : AcrisMod.galAct 1 g (AcrisMod.mk 1 tαA) = m.val • AcrisMod.mk 1 tαA := by
      obtain ⟨qA, hqA⟩ := ainf_p_dvd_teichmuller_natCast_sub_local (p := p) m.val
      have hdiff : (p : Ainf (p := p)) ∣
          WittVector.teichmuller p ((m.val : OFlat (p := p)) * αA.val) -
            (m.val : Ainf (p := p)) * WittVector.teichmuller p αA.val := by
        refine ⟨qA * WittVector.teichmuller p αA.val, ?_⟩
        rw [map_mul (WittVector.teichmuller p), ← sub_mul, hqA, mul_assoc]
      rcases hdiff with ⟨q', hq'⟩
      have hg_tα : Acris.galAct g tαA = Acris.ofAinf (WittVector.teichmuller p ((m.val : OFlat (p := p)) * αA.val)) := by
        dsimp only [tαA]; rw [Acris.galAct, Acris.act_ofAinf]
        congr 1; change g • WittVector.teichmuller p αA.val = _
        rw [← hm_mul]
        exact WittVector.map_teichmuller p (MulSemiringAction.toRingHom (Gp p) (OFlat (p := p)) g) αA.val
      rw [AcrisMod.galAct_mk, hg_tα, nsmul_eq_mul, ← sub_eq_zero,
        show (m.val : AcrisMod (p := p) 1) * AcrisMod.mk 1 tαA =
          AcrisMod.mk 1 (Acris.ofAinf ((m.val : Ainf (p := p)) * WittVector.teichmuller p αA.val)) by
          rw [map_mul, map_natCast, map_mul, map_natCast],
        ← map_sub, ← map_sub, hq', map_mul, map_natCast]
      exact (Ideal.Quotient.eq_zero_iff_mem).mpr (by rw [pow_one, Ideal.mem_span_singleton]; exact ⟨_, rfl⟩)
    obtain ⟨kC, hkC⟩ : ∃ n : ℕ, (n : ZMod (p ^ 1)) = PadicInt.toZModPow (p := p) 1 ((cyclotomicGp g : ℤ_[p]) ^ s) :=
      ⟨_, ZMod.natCast_zmod_val _⟩
    have hkC_eq : AcrisMod.mk (p := p) 1 (((cyclotomicGp g : ℤ_[p]) ^ s) • Acris.tPrim (p := p) ^ s) =
        kC • AcrisMod.mk (p := p) 1 (Acris.tPrim (p := p) ^ s) := by
      rw [map_smul, ← Nat.cast_smul_eq_nsmul ℤ_[p], ← sub_eq_zero, ← sub_smul]
      have hdvd : (p : ℤ_[p]) ∣ ((cyclotomicGp g : ℤ_[p]) ^ s - (kC : ℤ_[p])) := by
        have hker : ((cyclotomicGp g : ℤ_[p]) ^ s - (kC : ℤ_[p])) ∈ RingHom.ker (PadicInt.toZModPow (p := p) 1) := by
          rw [RingHom.mem_ker, map_sub, map_natCast, hkC, sub_self]
        rw [PadicInt.ker_toZModPow (p := p) 1, Ideal.mem_span_singleton, pow_one] at hker; exact hker
      have hp0 : (p : AcrisMod (p := p) 1) = 0 := by simpa [pow_one] using AcrisMod.natCast_p_pow_eq_zero' (p := p) 1
      rcases hdvd with ⟨q, hq⟩
      rw [hq, mul_smul, Nat.cast_smul_eq_nsmul, nsmul_eq_mul, hp0, zero_mul]
    have hgenA_gal : TcrisHom.galAction A P γ genA = m.val • (kC • genA) := by
      apply (TcrisHom.equivRankOneUnit P s hs uA).injective; apply Subtype.ext; apply Subtype.ext
      have hns : ∀ (n : ℕ) (h : TcrisHom A P), (n • h).toLinearMap 1 = n • (h.toLinearMap 1) := by
        intro n h; induction n with | zero => simp; rfl | succ n ih => rw [succ_nsmul, succ_nsmul, ← ih]; rfl
      change AcrisMod.galAct 1 (ψ γ) (genA.toLinearMap 1) = (m.val • (kC • genA)).toLinearMap 1
      rw [hns, hns, hgenA_one, hγ]
      change AcrisMod.galAct 1 g (AcrisMod.mk 1 (tαA * Acris.tPrim (p := p) ^ s)) =
        m.val • (kC • AcrisMod.mk 1 (tαA * Acris.tPrim (p := p) ^ s))
      rw [map_mul (AcrisMod.mk (p := p) 1), map_mul (AcrisMod.galAct (p := p) 1 g),
        htα_gal, AcrisMod.galAct_mk, Acris.galAct_tPrim_pow s g, hkC_eq, smul_mul_assoc, mul_smul_comm]
    have hf_gal : TcrisHom.galAction E P γ fMap = m.val • (kC • fMap) := by
      apply sub_eq_zero.mp; apply hkill
      · rw [map_sub, TcrisHom.map_galAction, hf_ι, map_nsmul, map_nsmul, hf_ι, hgenA_gal, sub_self]
      · rw [map_sub, hτ_gal γ fMap, map_nsmul, map_nsmul, hf_τ, smul_zero, smul_zero, sub_zero, TcrisHom.galAction_zero]
    have hfe_gal : AcrisMod.galAct 1 g (fL j) = m.val • (kC • fL j) := by
      have h1 := congrArg (fun t : TcrisHom E P => (t.toLinearMap (eL j) : AcrisMod (p := p) 1)) hf_gal
      have hns : ∀ (n : ℕ) (h : TcrisHom E P), (n • h).toLinearMap (eL j) = n • (h.toLinearMap (eL j)) := by
        intro n h; induction n with | zero => simp; rfl | succ n ih => rw [succ_nsmul, succ_nsmul, ← ih]; rfl
      rw [hns, hns] at h1; change AcrisMod.galAct 1 (ψ γ) (fL j) = _ at h1; rwa [hγ] at h1
    have htαInv_gal : (m.val : AcrisMod (p := p) 1) * AcrisMod.galAct 1 g (AcrisMod.mk 1 tαAInv) =
        AcrisMod.mk 1 tαAInv := by
      have hprod1 : AcrisMod.mk (p := p) 1 tαA * AcrisMod.mk 1 tαAInv = 1 := by rw [← map_mul, htαA_inv, map_one]
      have hprod2 : AcrisMod.mk (p := p) 1 tαAInv * AcrisMod.mk 1 tαA = 1 := by
        rw [← map_mul, mul_comm tαAInv tαA, htαA_inv, map_one]
      have h1 : AcrisMod.galAct 1 g (AcrisMod.mk 1 tαA) * AcrisMod.galAct 1 g (AcrisMod.mk 1 tαAInv) = 1 := by
        rw [← map_mul (AcrisMod.galAct (p := p) 1 g), hprod1, map_one]
      rw [htα_gal, nsmul_eq_mul] at h1
      calc (m.val : AcrisMod (p := p) 1) * AcrisMod.galAct 1 g (AcrisMod.mk 1 tαAInv)
          = (AcrisMod.mk 1 tαAInv * AcrisMod.mk 1 tαA) *
              ((m.val : AcrisMod (p := p) 1) * AcrisMod.galAct 1 g (AcrisMod.mk 1 tαAInv)) := by rw [hprod2, one_mul]
        _ = AcrisMod.mk 1 tαAInv * (((m.val : AcrisMod (p := p) 1) * AcrisMod.mk 1 tαA) *
              AcrisMod.galAct 1 g (AcrisMod.mk 1 tαAInv)) := by ring
        _ = AcrisMod.mk 1 tαAInv := by rw [h1, mul_one]
    have hy_gal' : AcrisMod.galAct 1 g (y j) = kC • y j := by
      have hm1 : AcrisMod.galAct 1 g (y j) =
          AcrisMod.galAct 1 g (AcrisMod.mk 1 tαAInv) * AcrisMod.galAct 1 g (fL j) := by
        change AcrisMod.galAct (p := p) 1 g (AcrisMod.mk 1 tαAInv * fL j) = _
        exact map_mul (AcrisMod.galAct (p := p) 1 g) _ _
      rw [hm1, hfe_gal, nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul]
      calc AcrisMod.galAct 1 g (AcrisMod.mk 1 tαAInv) *
            ((m.val : AcrisMod (p := p) 1) * ((kC : AcrisMod (p := p) 1) * fL j))
          = (kC : AcrisMod (p := p) 1) * (((m.val : AcrisMod (p := p) 1) *
              AcrisMod.galAct 1 g (AcrisMod.mk 1 tαAInv)) * fL j) := by ring
        _ = (kC : AcrisMod (p := p) 1) * y j := by rw [htαInv_gal]
    have hkC_smul : kC • y j = ((cyclotomicGp g : ℤ_[p]) ^ s) • y j := by
      rw [← Nat.cast_smul_eq_nsmul ℤ_[p], ← sub_eq_zero, ← sub_smul]
      have hdvd : (p : ℤ_[p]) ∣ ((kC : ℤ_[p]) - (cyclotomicGp g : ℤ_[p]) ^ s) := by
        have hker : ((kC : ℤ_[p]) - (cyclotomicGp g : ℤ_[p]) ^ s) ∈ RingHom.ker (PadicInt.toZModPow (p := p) 1) := by
          rw [RingHom.mem_ker, map_sub, map_natCast, hkC, sub_self]
        rw [PadicInt.ker_toZModPow (p := p) 1, Ideal.mem_span_singleton, pow_one] at hker; exact hker
      have hp0 : (p : AcrisMod (p := p) 1) = 0 := by simpa [pow_one] using AcrisMod.natCast_p_pow_eq_zero' (p := p) 1
      rcases hdvd with ⟨q, hq⟩
      rw [hq, mul_smul, Nat.cast_smul_eq_nsmul, nsmul_eq_mul, hp0, zero_mul]
    rw [hy_gal', hkC_smul]
  have hck_ex : ∃ j : Fin d, ck j ≠ 0 := by
    rcases hnot with ⟨j, hj⟩
    refine ⟨j, fun h0 => hj ?_⟩
    have h1 : uA.inv * cW j = 0 := eW.injective (h0.trans (map_zero eW).symm)
    calc cW j = uA.val * (uA.inv * cW j) := by rw [← mul_assoc, uA.val_inv, one_mul]
      _ = 0 := by rw [h1, mul_zero]
  have hck_norm : ∀ j : Fin d, r (finNext hd j) ≤ s → ck j = 0 := fun j hrn => by
    dsimp only [ck]; rw [hcW_norm j hrn, mul_zero, map_zero]
  exact acris_not_exists_twisted_cyclic_divFrob_system_finite hp5 hperf ι hd r hr s
    hs2 j_lo hj_lo vk ck hck_ex hck_norm y hy_fil hdiv_y hgal_y

/-- **`hExt1_CR` for all Weights (`s < p - 1`, Including Straddling):** -/
theorem TcrisHom.unram_ext1Injective_CR_finite.{u, w}
    (hp5 : 5 ≤ p)
    {k : Type u} [Field k] [CharP k p] [Fintype k]
    (hperf : Function.Surjective (frobenius k p))
    (ι : k →+* OFlat (p := p))
    {Γ : Type w} [Group Γ] (ψ : Γ →* Gp p)
    (hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x)
    (hψ_K0 : ∀ g : Gp p, (∀ x : k, g • ι x = ι x) → g ∈ Set.range ψ)
    {d : ℕ} (hd : 0 < d) (r : Fin d → ℕ) (hr : ∀ j, r j < p - 1)
    (hprim : IsPrimitivePeriod hd r) (uM : kˣ)
    (s : ℕ) (hs : s < p - 1) (uA : (@WittMod p ⟨hp.out⟩ k _ 1)ˣ) :
    letI : Fact p.Prime := ⟨hp.out⟩
    TcrisHom.UnramExt1Injective.{u, u, w, 0} (AcrisModUnramTarget (p := p) ι 1 ψ hfix)
      (FLModule.cyclicSimpleWittModOne (p := p) k hperf d hd r hr uM)
      (FLModule.rankOneUnit (WittMod p k 1) (WittMod.frob p k 1) p s hs uA) := by
  classical
  have : Fact p.Prime := ⟨hp.out⟩
  let eW := WittMod.equivModOne p hperf
  let P := AcrisModUnramTarget (p := p) ι 1 ψ hfix
  by_cases hd1 : d = 1
  · subst hd1
    let uMW : (WittMod p k 1)ˣ := Units.map eW.symm.toMonoidHom uM
    have huM_eq : Units.map eW.toMonoidHom uMW = uM := by
      ext; exact eW.apply_symm_apply uM.val
    let r0 : ℕ := r 0
    have hr0 : r0 < p - 1 := hr 0
    have hr_eq : (fun _ : Fin 1 => r0) = r := funext fun j => by
      have : j = 0 := Subsingleton.elim j 0; subst this; rfl
    let eIso := FLModule.rankOneUnit_iso_cyclicSimpleWittModOne (p := p) hperf r0 hr0 uMW
    have hRR := (TcrisHom.unram_base_RR_finite (p := p) hp5 ι ψ hfix hψ_K0 r0 s hr0 hs uMW uA).2
    have hIso_eq : ∀ (r' : Fin 1 → ℕ) (hr' : ∀ j, r' j < p - 1) (u' : kˣ),
        r' = r → u' = uM →
        FLModule.Iso
          (FLModule.cyclicSimpleWittModOne (p := p) k hperf 1 hd r hr uM)
          (FLModule.cyclicSimpleWittModOne (p := p) k hperf 1 (by omega) r' hr' u') := by
      rintro _ _ _ rfl rfl
      exact ⟨FLModule.Hom.id _, FLModule.Hom.id _, FLModule.Hom.ext (fun _ => rfl), FLModule.Hom.ext (fun _ => rfl)⟩
    let eEq := hIso_eq (fun _ => r0) (fun _ => hr0) (Units.map eW.toMonoidHom uMW) hr_eq huM_eq
    let eIsoSymm : FLModule.Iso
        (FLModule.cyclicSimpleWittModOne (p := p) k hperf 1 (by omega) (fun _ => r0) (fun _ => hr0)
          (Units.map eW.toMonoidHom uMW))
        (FLModule.rankOneUnit (WittMod p k 1) (WittMod.frob p k 1) p r0 hr0 uMW) :=
      ⟨eIso.inv, eIso.hom, eIso.inv_hom, eIso.hom_inv⟩
    let hIso' : FLModule.Iso
        (FLModule.cyclicSimpleWittModOne (p := p) k hperf 1 hd r hr uM)
        (FLModule.rankOneUnit (WittMod p k 1) (WittMod.frob p k 1) p r0 hr0 uMW) :=
      eEq.trans eIsoSymm
    let idA : FLModule.Iso
        (FLModule.rankOneUnit (WittMod p k 1) (WittMod.frob p k 1) p s hs uA)
        (FLModule.rankOneUnit (WittMod p k 1) (WittMod.frob p k 1) p s hs uA) :=
      ⟨FLModule.Hom.id _, FLModule.Hom.id _, FLModule.Hom.ext (fun _ => rfl), FLModule.Hom.ext (fun _ => rfl)⟩
    exact TcrisHom.unram_ext1Injective_of_iso P hIso' idA hRR
  have hd2 : 2 ≤ d := by omega
  by_cases hall_le : ∀ j : Fin d, r j ≤ s
  · exact TcrisHom.unram_ext1Injective_CR_of_all_le (p := p) hperf P hd2 r hr hprim uM s hs uA hall_le
  by_cases hle_all : ∀ j : Fin d, s ≤ r j
  · push Not at hall_le
    exact TcrisHom.unram_ext1Injective_CR_of_le_all_finite (p := p) hp5 hperf ι ψ hfix hψ_K0
      hd r hr hprim uM s hs uA hle_all hall_le
  push Not at hall_le hle_all
  obtain ⟨j_hi, hj_hi⟩ := hall_le
  obtain ⟨j_lo, hj_lo⟩ := hle_all
  intro E S ⟨τ, hτ_gal, hτ_sec⟩
  obtain ⟨eL, heL_fil, cW, heL_π, hcW, hcW_norm⟩ :=
    cr_straddling_normalize hperf hd r hr uM s hs uA j_hi hj_hi S
  have hcW' : ∀ j, S.ι.toLinearMap (cW j) =
      E.divFrob (r j) ⟨eL j, heL_fil j⟩ -
        eW.symm (if (finNext hd j).val = 0 then uM.val else 1) • eL (finNext hd j) := fun j => by
    have huk : (if (finNext hd j).val = 0 then uM else 1 : kˣ).val =
        if (finNext hd j).val = 0 then uM.val else 1 := by split_ifs <;> rfl
    rw [← huk]; exact hcW j
  have hcW_all_zero := cr_straddling_cW_eq_zero hp5 hperf ι ψ hfix hψ_K0 hd r hr uM s hs uA
    (by have := hr j_hi; omega) j_lo hj_lo S τ hτ_gal hτ_sec eL heL_fil cW hcW' hcW_norm
  refine FLModule.StrictShortExact.splits_of_cyclic_lifts (p := p) hperf hd r hr uM S eL heL_fil heL_π fun j => ?_
  have h1 := hcW' j
  rw [hcW_all_zero j, map_zero] at h1
  exact sub_eq_zero.mp h1.symm

end UnconditionalCR

end New.Congruences.FontaineLaffaille
