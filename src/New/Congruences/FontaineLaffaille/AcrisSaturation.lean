/-
Copyright (c) 2026 Park Junhu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Park Junhu
-/
import New.Congruences.FontaineLaffaille.AcrisDivFrob
import New.Congruences.FontaineLaffaille.TorsionRealization

/-!
# Filtration Comparison, `p`-Saturation, and Torsion Divided Frobenius on `A_cris / p^n`

Builds on `Acris.lean`, `AcrisDivFrob.lean`, and `TorsionRealization.lean` to prove:
1. `Acris.pdFil_le_fil`: `Acris.pdFil r ≤ Acris.fil r` for all `r : ℕ`, using `p`-adic closedness
   of `(xiDivP ^ r) · Amax` via `Amax.p_pow_dvd_of_dvd_aeval_mul`.
2. `Acris.fil_p_saturated`: `(p : Acris) * x ∈ Acris.fil r → x ∈ Acris.fil r`.
3. `Acris.exists_ofAinf_add_mem_pdFil`: every element of `A_cris` decomposes as
   `ofAinf a + y` with `a ∈ A_inf` and `y ∈ Acris.pdFil p`.
4. `Acris.pdFil_eq_fil`: for `r ≤ p`, `Acris.pdFil r = Acris.fil r`.
5. `Acris.pdFil_p_saturated` and `Acris.pdFil_p_pow_saturated`: `p`-saturation of `Acris.pdFil r`
   for `r ≤ p`.
6. `AcrisMod.divFrob`: well-defined divided Frobenius `φ_r : Fil^r (A_cris / p^n) →ₗ[ℤ_[p]] A_cris / p^n`
   for `r ≤ p - 1`, satisfying `divFrob_succ` and `galAct_divFrob`.
7. `AcrisModPeriodTarget n`: concrete instantiation of `FLPeriodTarget ℤ_[p] (RingHom.id ℤ_[p]) p (Gp p)`
   on the torsion period ring `A_cris / p^n`.
-/

noncomputable section

namespace New.Congruences.FontaineLaffaille

open New New.Period New.Variety Ideal Submodule Nat
open scoped TensorProduct

variable {p : ℕ} [hp : ThePrime p]

/-! ### Compatibility of `Acris.toAmax`, `Acris.toBPlus`, and `Acris.toBdRPlus` with `Acris.ofAinf` -/

lemma Acris.toAmax_ofAinf (a : Ainf (p := p)) :
    Acris.toAmax (Acris.ofAinf a) = algebraMap Ainf Amax a := by
  let h : Ainf →ₐ[ℤ_[p]] (AmaxObj (p := p)).obj :=
    IsScalarTower.toAlgHom ℤ_[p] Ainf (Amax (p := p))
  have hJ : ∀ x ∈ ({xi (p := p)} : Set Ainf), h x ∈ pdIdeal (AmaxObj (p := p)).obj := by
    rintro _ rfl
    have hp_pd : (p : Amax (p := p)) ∈ pdIdeal (Amax (p := p)) :=
      (AmaxObj (p := p)).property.p_mem_pdIdeal
    have hxi : h (xi (p := p)) = (p : Amax (p := p)) * Amax.xiDivP :=
      (p_mul_X (p := p)).symm
    rw [hxi]
    exact Ideal.mul_mem_right _ _ hp_pd
  have hspec := (Envelope.existsUnique_lift ℤ_[p] ({xi (p := p)} : Set Ainf) h hJ).choose_spec.1
  exact AlgHom.congr_fun hspec a

lemma Acris.toBPlus_ofAinf (a : Ainf (p := p)) :
    Acris.toBPlus (Acris.ofAinf a) = algebraMap Ainf BPlus a := by
  change algebraMap Amax BPlus (Acris.toAmax (Acris.ofAinf a)) = algebraMap Ainf BPlus a
  rw [Acris.toAmax_ofAinf, ← IsScalarTower.algebraMap_apply Ainf Amax BPlus]

lemma Acris.toBdRPlus_ofAinf (a : Ainf (p := p)) :
    Acris.toBdRPlus (Acris.ofAinf a) = algebraMap Ainf BdRPlus a := by
  change algebraMap BPlus BdRPlus (Acris.toBPlus (Acris.ofAinf a)) = algebraMap Ainf BdRPlus a
  rw [Acris.toBPlus_ofAinf, ← IsScalarTower.algebraMap_apply Ainf BPlus BdRPlus]

/-! ### Divisibility by `xiDivP ^ r` in `Amax` and `p`-adic closedness -/

lemma Amax.xiDivP_pow_dvd_iff (r : ℕ) (y : Amax (p := p)) :
    (algebraMap Ainf BdRPlus (xi (p := p))) ^ r ∣ algebraMap Amax BdRPlus y ↔
      Amax.xiDivP ^ r ∣ y := by
  have hxi_amax : algebraMap Ainf Amax (xi (p := p)) = (p : Amax) * Amax.xiDivP :=
    (p_mul_X (p := p)).symm
  have hxi_bplus : algebraMap Ainf BPlus (xi (p := p)) =
      (p : BPlus) * algebraMap Amax BPlus Amax.xiDivP := by
    rw [IsScalarTower.algebraMap_apply Ainf Amax BPlus, hxi_amax, map_mul, map_natCast]
  constructor
  · intro hdvd
    have hdvd_bplus : (algebraMap Ainf BPlus (xi (p := p))) ^ r ∣ algebraMap Amax BPlus y := by
      rw [IsScalarTower.algebraMap_apply Amax BPlus BdRPlus] at hdvd
      exact BdRPlus.xi_pow_dvd_iff.mp hdvd
    rcases hdvd_bplus with ⟨w, hw⟩
    obtain ⟨l, d, hd⟩ := BPlus.exists_p_pow_mul_eq_amax (y := (p : BPlus) ^ r * w)
    have hd' : algebraMap Amax BPlus d = (p : BPlus) ^ l * ((p : BPlus) ^ r * w) := hd.symm
    have hmul_bplus : algebraMap Amax BPlus (Amax.xiDivP ^ r * d) =
        algebraMap Amax BPlus ((p : Amax) ^ l * y) := by
      rw [map_mul, map_pow, hd', map_mul, map_pow, map_natCast, hw, hxi_bplus, mul_pow]
      ring
    have hmul_amax : Amax.xiDivP ^ r * d = (p : Amax) ^ l * y :=
      injective_Amax_BPlus hmul_bplus
    have hd_dvd : (p : Amax) ^ l ∣
        Polynomial.aeval Amax.xiDivP (Polynomial.X ^ r : Polynomial (Ainf (p := p))) * d := by
      refine ⟨y, ?_⟩
      simpa [map_pow, Polynomial.aeval_X] using hmul_amax
    obtain ⟨e, he⟩ := Amax.p_pow_dvd_of_dvd_aeval_mul (Polynomial.monic_X_pow r) d l hd_dvd
    refine ⟨e, ?_⟩
    have hcancel : (p : Amax) ^ l * (y - Amax.xiDivP ^ r * e) = 0 := by
      calc (p : Amax) ^ l * (y - Amax.xiDivP ^ r * e)
          = (p : Amax) ^ l * y - Amax.xiDivP ^ r * ((p : Amax) ^ l * e) := by ring
        _ = (p : Amax) ^ l * y - Amax.xiDivP ^ r * d := by rw [← he]
        _ = 0 := by rw [hmul_amax, sub_self]
    have hzero : y - Amax.xiDivP ^ r * e = 0 :=
      (mem_nonZeroDivisors_iff_left.mp
        (Submonoid.pow_mem _ (Amax.p_mem_nonZeroDivisors (p := p)) l))
        (y - Amax.xiDivP ^ r * e) hcancel
    exact sub_eq_zero.mp hzero
  · rintro ⟨z, rfl⟩
    rw [IsScalarTower.algebraMap_apply Amax BPlus BdRPlus]
    refine BdRPlus.xi_pow_dvd_iff.mpr ?_
    have hp_unit : IsUnit ((p : BPlus (p := p)) ^ r) := (BPlus.isUnit_p (p := p)).pow r
    rcases hp_unit.exists_left_inv with ⟨pinv, hpinv⟩
    refine ⟨pinv * algebraMap Amax BPlus z, ?_⟩
    rw [map_mul, map_pow]
    change (algebraMap Amax BPlus Amax.xiDivP) ^ r * algebraMap Amax BPlus z =
      (algebraMap Ainf BPlus (xi (p := p))) ^ r * (pinv * algebraMap Amax BPlus z)
    rw [hxi_bplus, mul_pow]
    calc (algebraMap Amax BPlus Amax.xiDivP) ^ r * algebraMap Amax BPlus z
        = (pinv * (p : BPlus) ^ r) *
            ((algebraMap Amax BPlus Amax.xiDivP) ^ r * algebraMap Amax BPlus z) := by
            rw [hpinv, one_mul]
      _ = (p : BPlus) ^ r * (algebraMap Amax BPlus Amax.xiDivP) ^ r *
            (pinv * algebraMap Amax BPlus z) := by ring

lemma Amax.xiDivP_pow_dvd_of_forall_approx (r : ℕ) (y : Amax (p := p))
    (h : ∀ m : ℕ, ∃ c d : Amax (p := p), y = Amax.xiDivP ^ r * c + (p : Amax) ^ m * d) :
    Amax.xiDivP ^ r ∣ y := by
  choose c d hcd using h
  have hcauchy : ∀ {m n : ℕ}, m ≤ n →
      c m ≡ c n [SMOD (Ideal.span {(p : Amax (p := p))} ^ m • (⊤ : Submodule Amax Amax))] := by
    intro m n hmn
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton]
    have hmul : Amax.xiDivP ^ r * (c m - c n) =
        (p : Amax) ^ m * ((p : Amax) ^ (n - m) * d n - d m) := by
      have hpow : (p : Amax) ^ n = (p : Amax) ^ m * (p : Amax) ^ (n - m) := by
        rw [← pow_add, Nat.add_sub_of_le hmn]
      linear_combination (hcd m).symm - (hcd n).symm + hpow * d n
    have hdvd : (p : Amax) ^ m ∣
        Polynomial.aeval Amax.xiDivP (Polynomial.X ^ r : Polynomial (Ainf (p := p))) *
          (c m - c n) := by
      refine ⟨(p : Amax) ^ (n - m) * d n - d m, ?_⟩
      simpa [map_pow, Polynomial.aeval_X] using hmul
    exact Amax.p_pow_dvd_of_dvd_aeval_mul (Polynomial.monic_X_pow r) (c m - c n) m hdvd
  obtain ⟨c₀, hc₀⟩ := IsPrecomplete.prec' c hcauchy
  refine ⟨c₀, ?_⟩
  have hsub : y - Amax.xiDivP ^ r * c₀ = 0 := by
    refine IsHausdorff.haus' (I := Ideal.span {(p : Amax (p := p))})
      (y - Amax.xiDivP ^ r * c₀) fun m => ?_
    rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    have hcm : (p : Amax) ^ m ∣ c m - c₀ := by
      have hm := hc₀ m
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
        Ideal.mem_span_singleton] at hm
      exact hm
    rcases hcm with ⟨e, he⟩
    refine ⟨Amax.xiDivP ^ r * e + d m, ?_⟩
    linear_combination hcd m + Amax.xiDivP ^ r * he
  exact sub_eq_zero.mp hsub

/-! ### `Acris.pdFil_le_fil` and `Acris.fil_p_saturated` -/

lemma Acris.pdFil_le_fil (r : ℕ) : Acris.pdFil (p := p) r ≤ Acris.fil (p := p) r := by
  have hgen : ∀ k : ℕ, r ≤ k →
      Amax.xiDivP ^ r ∣
        Acris.toAmax (Acris.pd k (Acris.ofAinf (xi (p := p))) Acris.ofAinf_xi_mem_pdIdeal) := by
    intro k hk
    rw [← Amax.xiDivP_pow_dvd_iff]
    have hfac : (k ! : BdRPlus (p := p)) *
        Acris.toBdRPlus (Acris.pd k (Acris.ofAinf (xi (p := p))) Acris.ofAinf_xi_mem_pdIdeal) =
        (algebraMap Ainf BdRPlus (xi (p := p))) ^ k := by
      have h1 := congrArg (Acris.toBdRPlus (p := p))
        (Acris.factorial_mul_pd k (Acris.ofAinf (xi (p := p))) Acris.ofAinf_xi_mem_pdIdeal)
      simpa [map_mul, map_natCast, map_pow, Acris.toBdRPlus_ofAinf] using h1
    have hunit : IsUnit (k ! : BdRPlus (p := p)) := by
      have hq : IsUnit (k ! : ℚ_[p]) :=
        IsUnit.mk0 _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
      simpa using hq.map (algebraMap ℚ_[p] (BdRPlus (p := p)))
    rcases hunit.exists_left_inv with ⟨u, hu⟩
    have hdvd_k : (algebraMap Ainf BdRPlus (xi (p := p))) ^ k ∣
        Acris.toBdRPlus (Acris.pd k (Acris.ofAinf (xi (p := p))) Acris.ofAinf_xi_mem_pdIdeal) := by
      refine ⟨u, ?_⟩
      have := congrArg (u * ·) hfac
      simpa [← mul_assoc, hu, mul_comm] using this
    exact (pow_dvd_pow _ hk).trans hdvd_k
  have halg : Ideal.map (Acris.toAmax (p := p)).toRingHom (Acris.pdFilAlg r) ≤
      Ideal.span {Amax.xiDivP ^ r} := by
    rw [Acris.pdFilAlg, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨k, hk, rfl⟩, rfl⟩
    exact Ideal.mem_span_singleton.mpr (hgen k hk)
  intro x hx
  simp only [Acris.fil, Ideal.mem_comap, Ideal.mem_span_singleton]
  change (algebraMap Ainf BdRPlus (xi (p := p))) ^ r ∣
    algebraMap Amax BdRPlus (Acris.toAmax x)
  rw [Amax.xiDivP_pow_dvd_iff]
  refine Amax.xiDivP_pow_dvd_of_forall_approx r (Acris.toAmax x) fun m => ?_
  rw [Acris.pdFil, Ideal.mem_iInf] at hx
  rcases Submodule.mem_sup.mp (hx m) with ⟨a, ha, b, hb, rfl⟩
  rcases Ideal.mem_span_singleton.mp (halg (Ideal.mem_map_of_mem _ ha)) with ⟨c, hc⟩
  rcases Ideal.mem_span_singleton.mp hb with ⟨d, rfl⟩
  refine ⟨c, Acris.toAmax d, ?_⟩
  rw [show Acris.toAmax (a + (p : Acris (p := p)) ^ m * d) =
      Acris.toAmax a + Acris.toAmax ((p : Acris (p := p)) ^ m * d) from
    (Acris.toAmax (p := p)).map_add' _ _]
  rw [show Acris.toAmax a = Amax.xiDivP ^ r * c from hc, map_mul, map_pow, map_natCast]

lemma Acris.fil_p_saturated (r : ℕ) {x : Acris (p := p)}
    (hx : (p : Acris (p := p)) * x ∈ Acris.fil r) : x ∈ Acris.fil r := by
  simp only [Acris.fil, Ideal.mem_comap, Ideal.mem_span_singleton] at hx ⊢
  rw [map_mul, map_natCast] at hx
  have hp_unit : IsUnit (p : BdRPlus (p := p)) := by
    simpa using (BPlus.isUnit_p (p := p)).map (algebraMap BPlus (BdRPlus (p := p)))
  exact hp_unit.dvd_mul_left.mp hx

/-! ### Decomposition `A_cris = ofAinf(A_inf) + pdFil p` and `pdFil r = fil r` for `r ≤ p` -/

private def Acris.preEnvToAcris :
    preEnvelope ({xi (p := p)} : Set Ainf) →+* Acris (p := p) where
  toFun := AdicCompletion.of (Ideal.span {(p : preEnvelope ({xi (p := p)} : Set Ainf))})
    (preEnvelope ({xi (p := p)} : Set Ainf))
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

lemma Acris.exists_ofAinf_add_mem_pdFilAlg_preEnvelope
    (z : preEnvelope ({xi (p := p)} : Set Ainf)) :
    ∃ (a : Ainf (p := p)) (y : Acris (p := p)),
      y ∈ Acris.pdFilAlg p ∧
      Acris.preEnvToAcris z = Acris.ofAinf a + y := by
  let P := preEnvelope ({xi (p := p)} : Set Ainf)
  let toAcris : P →+* Acris (p := p) := Acris.preEnvToAcris
  have hcomp : ∀ r : Ainf (p := p),
      toAcris (algebraMap Ainf P r) = Acris.ofAinf r :=
    fun r => rfl
  refine Algebra.adjoin_induction (p := fun x hx =>
    ∃ (a : Ainf (p := p)) (y : Acris (p := p)),
      y ∈ Acris.pdFilAlg p ∧ toAcris ⟨x, hx⟩ = Acris.ofAinf a + y) ?_ ?_ ?_ ?_ z.2
  · rintro _ ⟨_, rfl, k, rfl⟩
    have hfac : (k ! : Acris (p := p)) *
        toAcris ⟨(xi (p := p) ^ k) ⊗ₜ[ℤ] (k ! : ℚ)⁻¹,
          Algebra.subset_adjoin ⟨xi (p := p), rfl, k, rfl⟩⟩ =
        (Acris.ofAinf (xi (p := p))) ^ k := by
      have hpre : (k ! : preEnvelope ({xi (p := p)} : Set Ainf)) *
          ⟨(xi (p := p) ^ k) ⊗ₜ[ℤ] (k ! : ℚ)⁻¹,
            Algebra.subset_adjoin ⟨xi (p := p), rfl, k, rfl⟩⟩ =
          algebraMap Ainf (preEnvelope ({xi (p := p)} : Set Ainf)) (xi (p := p) ^ k) := by
        ext
        simp [Algebra.TensorProduct.natCast_def', Nat.factorial_ne_zero]
      have hmap := congrArg toAcris hpre
      rw [← hcomp (xi (p := p))]
      simpa [RingHom.map_mul, map_natCast, RingHom.map_pow] using hmap
    have hpd_eq : toAcris ⟨(xi (p := p) ^ k) ⊗ₜ[ℤ] (k ! : ℚ)⁻¹,
        Algebra.subset_adjoin ⟨xi (p := p), rfl, k, rfl⟩⟩ =
        Acris.pd k (Acris.ofAinf (xi (p := p))) Acris.ofAinf_xi_mem_pdIdeal :=
      Acris.pd_unique Acris.ofAinf_xi_mem_pdIdeal hfac
    by_cases hkp : p ≤ k
    · refine ⟨0, Acris.pd k (Acris.ofAinf (xi (p := p))) Acris.ofAinf_xi_mem_pdIdeal,
        Ideal.subset_span ⟨k, hkp, rfl⟩, ?_⟩
      rw [hpd_eq, map_zero, zero_add]
    · have hnotdvd : ¬(p : ℕ) ∣ k ! := fun hd => hkp ((hp.out.dvd_factorial).mp hd)
      have hcop : Nat.Coprime p k ! := hp.out.coprime_iff_not_dvd.mpr hnotdvd
      have hunit : IsUnit (k ! : Ainf (p := p)) := by
        obtain ⟨u, v, huv⟩ := hcop.cast (R := Ainf (p := p))
        have h_u : IsUnit ((p : Ainf (p := p)) * (-u) + 1) :=
          Ideal.mem_jacobson_bot.mp
            ((Ainf.isAdicComplete_span_singleton Ainf.prime_p.not_isUnit).le_jacobson_bot _
              (Ideal.subset_span rfl)) (-u)
        refine isUnit_of_dvd_unit ⟨v, ?_⟩ h_u
        have : (u : Ainf (p := p)) * p + v * (k ! : Ainf (p := p)) = 1 := by
          simpa [mul_comm] using huv
        linear_combination -this
      rcases hunit.exists_left_inv with ⟨kinv, hkinv⟩
      refine ⟨kinv * xi (p := p) ^ k, 0, Submodule.zero_mem _, ?_⟩
      rw [hpd_eq, add_zero]
      symm
      refine Acris.pd_unique Acris.ofAinf_xi_mem_pdIdeal ?_
      calc (k ! : Acris (p := p)) * Acris.ofAinf (kinv * xi (p := p) ^ k)
          = Acris.ofAinf ((k ! : Ainf (p := p)) * (kinv * xi (p := p) ^ k)) := by
              simp [map_mul, map_natCast]
        _ = Acris.ofAinf ((kinv * (k ! : Ainf (p := p))) * xi (p := p) ^ k) := by ring_nf
        _ = Acris.ofAinf (xi (p := p) ^ k) := by rw [hkinv, one_mul]
        _ = (Acris.ofAinf (xi (p := p))) ^ k := map_pow _ _ _
  · intro r
    refine ⟨r, 0, Submodule.zero_mem _, ?_⟩
    rw [add_zero]
    exact hcomp r
  · rintro x y hx hy ⟨a₁, y₁, hy₁, h₁⟩ ⟨a₂, y₂, hy₂, h₂⟩
    refine ⟨a₁ + a₂, y₁ + y₂, Submodule.add_mem _ hy₁ hy₂, ?_⟩
    change toAcris (⟨x, hx⟩ + ⟨y, hy⟩) = Acris.ofAinf (a₁ + a₂) + (y₁ + y₂)
    rw [RingHom.map_add, h₁, h₂, map_add]
    ring
  · rintro x y hx hy ⟨a₁, y₁, hy₁, h₁⟩ ⟨a₂, y₂, hy₂, h₂⟩
    refine ⟨a₁ * a₂, Acris.ofAinf a₁ * y₂ + y₁ * Acris.ofAinf a₂ + y₁ * y₂,
      Submodule.add_mem _
        (Submodule.add_mem _ (Ideal.mul_mem_left _ _ hy₂) (Ideal.mul_mem_right _ _ hy₁))
        (Ideal.mul_mem_right _ _ hy₁), ?_⟩
    change toAcris (⟨x, hx⟩ * ⟨y, hy⟩) = _
    rw [RingHom.map_mul, h₁, h₂, map_mul]
    ring

lemma Acris.exists_ofAinf_add_mem_pdFil (x : Acris (p := p)) :
    ∃ (a : Ainf (p := p)) (y : Acris (p := p)),
      y ∈ Acris.pdFil p ∧ x = Acris.ofAinf a + y := by
  have hstep : ∀ w : Acris (p := p),
      ∃ (a : Ainf (p := p)) (y w' : Acris (p := p)),
        y ∈ Acris.pdFilAlg p ∧ w = Acris.ofAinf a + y + (p : Acris (p := p)) * w' := by
    intro w
    obtain ⟨z, w', hw'⟩ := Adic.exists_approx
      (R := preEnvelope ({xi (p := p)} : Set Ainf))
      (π := (p : preEnvelope ({xi (p := p)} : Set Ainf))) w 1
    obtain ⟨a, y, hy, hz⟩ := Acris.exists_ofAinf_add_mem_pdFilAlg_preEnvelope z
    refine ⟨a, y, w', hy, ?_⟩
    have hw1 : w - Acris.preEnvToAcris z = (p : Acris (p := p)) * w' := by
      have h1 : w - AdicCompletion.of (Ideal.span {(p : preEnvelope ({xi (p := p)} : Set Ainf))})
          (preEnvelope ({xi (p := p)} : Set Ainf)) z =
          (p : Acris (p := p)) ^ 1 * w' := hw'
      rw [pow_one] at h1
      exact h1
    linear_combination hw1 + hz
  choose aStep yStep wStep hyStep hwStep using hstep
  let seq : ℕ → Acris (p := p) := Nat.rec x (fun _ cur => wStep cur)
  have hseq_zero : seq 0 = x := rfl
  have hseq_succ : ∀ n : ℕ, seq (n + 1) = wStep (seq n) := fun _ => rfl
  let A : ℕ → Ainf (p := p) := fun m => ∑ n ∈ Finset.range m, (p : Ainf (p := p)) ^ n * aStep (seq n)
  let Y : ℕ → Acris (p := p) := fun m => ∑ n ∈ Finset.range m, (p : Acris (p := p)) ^ n * yStep (seq n)
  have hY_mem : ∀ m : ℕ, Y m ∈ Acris.pdFilAlg p := by
    intro m
    refine Submodule.sum_mem _ fun n _ => ?_
    exact Ideal.mul_mem_left _ _ (hyStep (seq n))
  have hdecomp : ∀ m : ℕ,
      x = Acris.ofAinf (A m) + Y m + (p : Acris (p := p)) ^ m * seq m := by
    intro m
    induction m with
    | zero =>
      simp [A, Y, hseq_zero]
    | succ m ih =>
      have hAm : A (m + 1) = A m + (p : Ainf (p := p)) ^ m * aStep (seq m) :=
        Finset.sum_range_succ _ m
      have hYm : Y (m + 1) = Y m + (p : Acris (p := p)) ^ m * yStep (seq m) :=
        Finset.sum_range_succ _ m
      have hsm := hwStep (seq m)
      rw [hAm, hYm, map_add, map_mul, map_pow, map_natCast, hseq_succ]
      calc x = Acris.ofAinf (A m) + Y m + (p : Acris (p := p)) ^ m * seq m := ih
        _ = Acris.ofAinf (A m) + Y m +
              (p : Acris (p := p)) ^ m *
                (Acris.ofAinf (aStep (seq m)) + yStep (seq m) +
                  (p : Acris (p := p)) * wStep (seq m)) := by rw [← hsm]
        _ = Acris.ofAinf (A m) + (p : Acris (p := p)) ^ m * Acris.ofAinf (aStep (seq m)) +
              (Y m + (p : Acris (p := p)) ^ m * yStep (seq m)) +
              (p : Acris (p := p)) ^ (m + 1) * wStep (seq m) := by
              rw [pow_succ]; ring
  have hA_cauchy : ∀ {m n : ℕ}, m ≤ n →
      A m ≡ A n [SMOD (Ideal.span {(p : Ainf (p := p))} ^ m • (⊤ : Submodule Ainf Ainf))] := by
    intro m n hmn
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton]
    have hdiff : A m - A n =
        -(∑ i ∈ Finset.Ico m n, (p : Ainf (p := p)) ^ i * aStep (seq i)) := by
      have hsplit := Finset.sum_range_add_sum_Ico
        (fun i => (p : Ainf (p := p)) ^ i * aStep (seq i)) hmn
      have : A n = A m + ∑ i ∈ Finset.Ico m n, (p : Ainf (p := p)) ^ i * aStep (seq i) := hsplit.symm
      linear_combination -this
    rw [hdiff]
    refine dvd_neg.mpr (Finset.dvd_sum fun i hi => ?_)
    have hmi : m ≤ i := (Finset.mem_Ico.mp hi).1
    exact (pow_dvd_pow _ hmi).trans (dvd_mul_right _ _)
  have : IsAdicComplete (Ideal.span {(p : Ainf (p := p))}) Ainf :=
    Ainf.isAdicComplete_span_singleton Ainf.prime_p.not_isUnit
  obtain ⟨a, ha⟩ := IsPrecomplete.prec' A hA_cauchy
  refine ⟨a, x - Acris.ofAinf a, ?_, by ring⟩
  rw [Acris.pdFil, Ideal.mem_iInf]
  intro m
  have ham : (p : Ainf (p := p)) ^ m ∣ A m - a := by
    have hm := ha m
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton] at hm
    exact hm
  rcases ham with ⟨c, hc⟩
  have heq : x - Acris.ofAinf a =
      Y m + (p : Acris (p := p)) ^ m * (Acris.ofAinf c + seq m) := by
    have hmap : Acris.ofAinf (A m) - Acris.ofAinf a = (p : Acris (p := p)) ^ m * Acris.ofAinf c := by
      rw [← map_sub, hc, map_mul, map_pow, map_natCast]
    linear_combination hdecomp m + hmap
  rw [heq]
  exact Submodule.add_mem_sup (hY_mem m) (Ideal.mem_span_singleton.mpr ⟨_, rfl⟩)

/-- For `r ≤ p`, the `p`-adically closed PD filtration `Acris.pdFil r` coincides with
the Hodge filtration `Acris.fil r = A_cris ∩ ξ^r B_dR^+`. -/
theorem Acris.pdFil_eq_fil {r : ℕ} (hr : r ≤ p) :
    Acris.pdFil (p := p) r = Acris.fil (p := p) r := by
  refine le_antisymm (Acris.pdFil_le_fil r) ?_
  intro x hx
  obtain ⟨a, y, hy, rfl⟩ := Acris.exists_ofAinf_add_mem_pdFil x
  have hy_r : y ∈ Acris.pdFil r := Acris.pdFil_antitone hr hy
  have hy_fil : y ∈ Acris.fil r := Acris.pdFil_le_fil r hy_r
  have ha_fil : Acris.ofAinf a ∈ Acris.fil r := by
    have hsub : Acris.ofAinf a + y - y ∈ Acris.fil r := Submodule.sub_mem _ hx hy_fil
    simpa using hsub
  have hdvd_bdr : (algebraMap Ainf BdRPlus (xi (p := p))) ^ r ∣ algebraMap Ainf BdRPlus a := by
    simpa [Acris.fil, Ideal.mem_comap, Ideal.mem_span_singleton, Acris.toBdRPlus_ofAinf] using ha_fil
  have hdvd_bplus : (algebraMap Ainf BPlus (xi (p := p))) ^ r ∣ algebraMap Ainf BPlus a := by
    rw [IsScalarTower.algebraMap_apply Ainf BPlus BdRPlus] at hdvd_bdr
    exact BdRPlus.xi_pow_dvd_iff.mp hdvd_bdr
  have hdvd_ainf : xi (p := p) ^ r ∣ a := xi_pow_dvd_of_algebraMap_BPlus_dvd hdvd_bplus
  rcases hdvd_ainf with ⟨b, rfl⟩
  have ha_pd : Acris.ofAinf (xi (p := p) ^ r * b) ∈ Acris.pdFil r := by
    rw [Acris.pdFil, Ideal.mem_iInf]
    intro m
    refine Ideal.mem_sup_left ?_
    have heq : Acris.ofAinf (xi (p := p) ^ r * b) =
        ((r ! : Acris (p := p)) * Acris.ofAinf b) *
          Acris.pd r (Acris.ofAinf (xi (p := p))) Acris.ofAinf_xi_mem_pdIdeal := by
      rw [map_mul, map_pow, ← Acris.factorial_mul_pd r (Acris.ofAinf (xi (p := p)))
        Acris.ofAinf_xi_mem_pdIdeal]
      ring
    rw [heq]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨r, le_rfl, rfl⟩)
  exact Submodule.add_mem _ ha_pd hy_r

/-- `p`-saturation of `Acris.pdFil r` for `r ≤ p`. -/
theorem Acris.pdFil_p_saturated {r : ℕ} (hr : r ≤ p) {x : Acris (p := p)}
    (hx : (p : Acris (p := p)) * x ∈ Acris.pdFil r) : x ∈ Acris.pdFil r := by
  rw [Acris.pdFil_eq_fil hr] at hx ⊢
  exact Acris.fil_p_saturated r hx

lemma Acris.pdFil_p_pow_saturated {r : ℕ} (hr : r ≤ p) (n : ℕ) {x : Acris (p := p)}
    (hx : (p : Acris (p := p)) ^ n * x ∈ Acris.pdFil r) : x ∈ Acris.pdFil r := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    apply ih
    apply Acris.pdFil_p_saturated hr
    simpa [_root_.pow_succ', mul_assoc] using hx

/-! ### Divided Frobenius and `FLPeriodTarget` on `A_cris / p^n` -/

lemma AcrisMod.mem_fil_iff (n r : ℕ) (y : AcrisMod (p := p) n) :
    y ∈ AcrisMod.fil (p := p) n r ↔
      ∃ x : Acris (p := p), x ∈ Acris.pdFil r ∧ AcrisMod.mk n x = y := by
  rw [AcrisMod.fil, Ideal.mem_map_iff_of_surjective (AcrisMod.mk (p := p) n).toRingHom
    Ideal.Quotient.mk_surjective]
  rfl

private lemma AcrisMod.divFrob_wellDefined (n r : ℕ) (hr : r ≤ p - 1)
    {x₁ x₂ : Acris (p := p)} (hx₁ : x₁ ∈ Acris.pdFil r) (hx₂ : x₂ ∈ Acris.pdFil r)
    (heq : AcrisMod.mk n x₁ = AcrisMod.mk n x₂) :
    AcrisMod.mk n (Acris.divFrob r hr ⟨x₁, hx₁⟩) =
      AcrisMod.mk n (Acris.divFrob r hr ⟨x₂, hx₂⟩) := by
  have hrp : r ≤ p := hr.trans (Nat.sub_le p 1)
  have hsub_zero : AcrisMod.mk n (x₁ - x₂) = 0 := by
    rw [show AcrisMod.mk n (x₁ - x₂) = AcrisMod.mk n x₁ - AcrisMod.mk n x₂ from
      RingHom.map_sub (AcrisMod.mk (p := p) n).toRingHom x₁ x₂, heq, sub_self]
  have hmem_span : x₁ - x₂ ∈ Ideal.span {(p : Acris (p := p)) ^ n} :=
    Ideal.Quotient.eq_zero_iff_mem.mp hsub_zero
  rcases Ideal.mem_span_singleton.mp hmem_span with ⟨y, hy⟩
  have hy_pd : y ∈ Acris.pdFil r :=
    Acris.pdFil_p_pow_saturated hrp n (hy ▸ Submodule.sub_mem _ hx₁ hx₂)
  have hdiff : Acris.divFrob r hr ⟨x₁, hx₁⟩ - Acris.divFrob r hr ⟨x₂, hx₂⟩ =
      (p : Acris (p := p)) ^ n * Acris.divFrob r hr ⟨y, hy_pd⟩ := by
    have hsub_eq : (⟨x₁, hx₁⟩ : Acris.pdFil r) - ⟨x₂, hx₂⟩ =
        ((p : ℤ_[p]) ^ n) • (⟨y, hy_pd⟩ : Acris.pdFil r) := by
      apply Subtype.ext
      change x₁ - x₂ = ((p : ℤ_[p]) ^ n) • y
      rw [hy, Algebra.smul_def, map_pow, map_natCast]
    calc Acris.divFrob r hr ⟨x₁, hx₁⟩ - Acris.divFrob r hr ⟨x₂, hx₂⟩
        = Acris.divFrob r hr (⟨x₁, hx₁⟩ - ⟨x₂, hx₂⟩) := (map_sub _ _ _).symm
      _ = Acris.divFrob r hr (((p : ℤ_[p]) ^ n) • ⟨y, hy_pd⟩) := by rw [hsub_eq]
      _ = ((p : ℤ_[p]) ^ n) • Acris.divFrob r hr ⟨y, hy_pd⟩ := map_smul _ _ _
      _ = (p : Acris (p := p)) ^ n * Acris.divFrob r hr ⟨y, hy_pd⟩ := by
          rw [Algebra.smul_def, map_pow, map_natCast]
  have hzero : AcrisMod.mk n (Acris.divFrob r hr ⟨x₁, hx₁⟩ - Acris.divFrob r hr ⟨x₂, hx₂⟩) = 0 := by
    rw [hdiff]
    have hmul : AcrisMod.mk n ((p : Acris (p := p)) ^ n * Acris.divFrob r hr ⟨y, hy_pd⟩) =
        AcrisMod.mk n ((p : Acris (p := p)) ^ n) *
          AcrisMod.mk n (Acris.divFrob r hr ⟨y, hy_pd⟩) :=
      RingHom.map_mul (AcrisMod.mk (p := p) n).toRingHom _ _
    rw [hmul]
    have hp0 : AcrisMod.mk n ((p : Acris (p := p)) ^ n) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    rw [hp0, zero_mul]
  have hsub_mk : AcrisMod.mk n (Acris.divFrob r hr ⟨x₁, hx₁⟩) -
      AcrisMod.mk n (Acris.divFrob r hr ⟨x₂, hx₂⟩) = 0 := by
    rwa [show AcrisMod.mk n (Acris.divFrob r hr ⟨x₁, hx₁⟩ - Acris.divFrob r hr ⟨x₂, hx₂⟩) =
      AcrisMod.mk n (Acris.divFrob r hr ⟨x₁, hx₁⟩) -
        AcrisMod.mk n (Acris.divFrob r hr ⟨x₂, hx₂⟩) from
      RingHom.map_sub (AcrisMod.mk (p := p) n).toRingHom _ _] at hzero
  exact sub_eq_zero.mp hsub_mk

private def AcrisMod.divFrobVal (n r : ℕ) (hr : r ≤ p - 1)
    (y : AcrisMod (p := p) n) (hy : y ∈ AcrisMod.fil (p := p) n r) : AcrisMod (p := p) n :=
  let h := (AcrisMod.mem_fil_iff n r y).mp hy
  AcrisMod.mk n (Acris.divFrob r hr ⟨h.choose, h.choose_spec.1⟩)

private lemma AcrisMod.divFrobVal_mk (n r : ℕ) (hr : r ≤ p - 1)
    {x : Acris (p := p)} (hx : x ∈ Acris.pdFil r)
    (hy : AcrisMod.mk n x ∈ AcrisMod.fil (p := p) n r) :
    AcrisMod.divFrobVal n r hr (AcrisMod.mk n x) hy =
      AcrisMod.mk n (Acris.divFrob r hr ⟨x, hx⟩) := by
  dsimp only [AcrisMod.divFrobVal]
  exact AcrisMod.divFrob_wellDefined n r hr
    ((AcrisMod.mem_fil_iff n r (AcrisMod.mk n x)).mp hy).choose_spec.1
    hx
    ((AcrisMod.mem_fil_iff n r (AcrisMod.mk n x)).mp hy).choose_spec.2

private lemma AcrisMod.divFrobVal_add (n r : ℕ) (hr : r ≤ p - 1)
    {y₁ y₂ : AcrisMod (p := p) n}
    (hy₁ : y₁ ∈ AcrisMod.fil (p := p) n r) (hy₂ : y₂ ∈ AcrisMod.fil (p := p) n r)
    (hy₁₂ : y₁ + y₂ ∈ AcrisMod.fil (p := p) n r) :
    AcrisMod.divFrobVal n r hr (y₁ + y₂) hy₁₂ =
      AcrisMod.divFrobVal n r hr y₁ hy₁ + AcrisMod.divFrobVal n r hr y₂ hy₂ := by
  obtain ⟨x₁, hx₁, rfl⟩ := (AcrisMod.mem_fil_iff n r y₁).mp hy₁
  obtain ⟨x₂, hx₂, rfl⟩ := (AcrisMod.mem_fil_iff n r y₂).mp hy₂
  have hadd : AcrisMod.mk n x₁ + AcrisMod.mk n x₂ = AcrisMod.mk n (x₁ + x₂) :=
    (RingHom.map_add (AcrisMod.mk (p := p) n).toRingHom x₁ x₂).symm
  rw [AcrisMod.divFrobVal_mk n r hr hx₁ hy₁, AcrisMod.divFrobVal_mk n r hr hx₂ hy₂]
  have hy₁₂' : AcrisMod.mk n (x₁ + x₂) ∈ AcrisMod.fil (p := p) n r := hadd ▸ hy₁₂
  have heq : AcrisMod.divFrobVal n r hr (AcrisMod.mk n x₁ + AcrisMod.mk n x₂) hy₁₂ =
      AcrisMod.divFrobVal n r hr (AcrisMod.mk n (x₁ + x₂)) hy₁₂' := by
    congr 1
  rw [heq, AcrisMod.divFrobVal_mk n r hr (Submodule.add_mem _ hx₁ hx₂) hy₁₂']
  change AcrisMod.mk n (Acris.divFrob r hr (⟨x₁, hx₁⟩ + ⟨x₂, hx₂⟩)) = _
  rw [LinearMap.map_add (Acris.divFrob r hr)]
  exact RingHom.map_add (AcrisMod.mk (p := p) n).toRingHom _ _

private lemma AcrisMod.divFrobVal_smul (n r : ℕ) (hr : r ≤ p - 1) (c : ℤ_[p])
    {y : AcrisMod (p := p) n} (hy : y ∈ AcrisMod.fil (p := p) n r)
    (hcy : c • y ∈ AcrisMod.fil (p := p) n r) :
    AcrisMod.divFrobVal n r hr (c • y) hcy = c • AcrisMod.divFrobVal n r hr y hy := by
  obtain ⟨x, hx, rfl⟩ := (AcrisMod.mem_fil_iff n r y).mp hy
  have hsmul : c • AcrisMod.mk n x = AcrisMod.mk n (c • x) :=
    (LinearMap.map_smul (AcrisMod.mk (p := p) n).toLinearMap c x).symm
  rw [AcrisMod.divFrobVal_mk n r hr hx hy]
  have hcx : c • x ∈ Acris.pdFil r := by
    rw [Algebra.smul_def]
    exact Ideal.mul_mem_left _ _ hx
  have hcy' : AcrisMod.mk n (c • x) ∈ AcrisMod.fil (p := p) n r := hsmul ▸ hcy
  have heq : AcrisMod.divFrobVal n r hr (c • AcrisMod.mk n x) hcy =
      AcrisMod.divFrobVal n r hr (AcrisMod.mk n (c • x)) hcy' := by
    congr 1
  rw [heq, AcrisMod.divFrobVal_mk n r hr hcx hcy']
  change AcrisMod.mk n (Acris.divFrob r hr (c • ⟨x, hx⟩)) = _
  rw [LinearMap.map_smul (Acris.divFrob r hr)]
  exact LinearMap.map_smul (AcrisMod.mk (p := p) n).toLinearMap c _

/-- Well-defined divided Frobenius `φ_r : Fil^r (A_cris / p^n) →ₗ[ℤ_[p]] A_cris / p^n`
for `r ≤ p - 1`, descending from `Acris.divFrob` via `p`-saturation of `Acris.pdFil r`. -/
def AcrisMod.divFrob (n r : ℕ) (hr : r ≤ p - 1) :
    (AcrisMod.fil (p := p) n r).restrictScalars ℤ_[p] →ₗ[ℤ_[p]] AcrisMod (p := p) n where
  toFun y := AcrisMod.divFrobVal n r hr y.1 y.2
  map_add' y₁ y₂ := AcrisMod.divFrobVal_add n r hr y₁.2 y₂.2 (y₁ + y₂).2
  map_smul' c y := AcrisMod.divFrobVal_smul n r hr c y.2 (c • y).2

lemma AcrisMod.divFrob_mk (n r : ℕ) (hr : r ≤ p - 1) (x : Acris.pdFil (p := p) r) :
    AcrisMod.divFrob n r hr ⟨AcrisMod.mk n x.1, Ideal.mem_map_of_mem _ x.2⟩ =
      AcrisMod.mk n (Acris.divFrob r hr x) :=
  AcrisMod.divFrobVal_mk n r hr x.2 (Ideal.mem_map_of_mem _ x.2)

private lemma AcrisMod.divFrobVal_succ (n : ℕ) {r : ℕ} (hr : r + 1 ≤ p - 1)
    (y : AcrisMod (p := p) n) (hy : y ∈ AcrisMod.fil (p := p) n (r + 1)) :
    AcrisMod.divFrobVal n r (Nat.le_of_succ_le hr) y
      (AcrisMod.fil_antitone n (Nat.le_succ r) hy) =
      p • AcrisMod.divFrobVal n (r + 1) hr y hy := by
  obtain ⟨x, hx, rfl⟩ := (AcrisMod.mem_fil_iff n (r + 1) y).mp hy
  rw [AcrisMod.divFrobVal_mk n r (Nat.le_of_succ_le hr)
      (Acris.pdFil_antitone (Nat.le_succ r) hx) (AcrisMod.fil_antitone n (Nat.le_succ r) hy),
    AcrisMod.divFrobVal_mk n (r + 1) hr hx hy,
    Acris.divFrob_succ hr ⟨x, hx⟩]
  rw [show AcrisMod.mk n ((p : Acris (p := p)) * Acris.divFrob (r + 1) hr ⟨x, hx⟩) =
      (p : AcrisMod (p := p) n) * AcrisMod.mk n (Acris.divFrob (r + 1) hr ⟨x, hx⟩) from by
    change (AcrisMod.mk (p := p) n).toRingHom ((p : Acris (p := p)) * _) =
      (p : AcrisMod (p := p) n) * (AcrisMod.mk (p := p) n).toRingHom _
    rw [RingHom.map_mul, map_natCast], nsmul_eq_mul]

lemma AcrisMod.divFrob_succ (n : ℕ) {r : ℕ} (hr : r + 1 ≤ p - 1)
    (y : (AcrisMod.fil (p := p) n (r + 1)).restrictScalars ℤ_[p]) :
    AcrisMod.divFrob n r (Nat.le_of_succ_le hr)
      ⟨y.1, AcrisMod.fil_antitone n (Nat.le_succ r) y.2⟩ =
      p • AcrisMod.divFrob n (r + 1) hr y :=
  AcrisMod.divFrobVal_succ n hr y.1 y.2

lemma AcrisMod.galAct_mem_fil (n : ℕ) (g : Gp p) (r : ℕ) {y : AcrisMod (p := p) n}
    (hy : y ∈ AcrisMod.fil (p := p) n r) : AcrisMod.galAct n g y ∈ AcrisMod.fil (p := p) n r := by
  obtain ⟨x, hx, rfl⟩ := (AcrisMod.mem_fil_iff n r y).mp hy
  rw [AcrisMod.galAct_mk]
  exact Ideal.mem_map_of_mem _ (Acris.galAct_mem_pdFil g r hx)

private lemma AcrisMod.galAct_divFrobVal (n : ℕ) (g : Gp p) (r : ℕ) (hr : r ≤ p - 1)
    (y : AcrisMod (p := p) n) (hy : y ∈ AcrisMod.fil (p := p) n r) :
    AcrisMod.galAct n g (AcrisMod.divFrobVal n r hr y hy) =
      AcrisMod.divFrobVal n r hr (AcrisMod.galAct n g y) (AcrisMod.galAct_mem_fil n g r hy) := by
  obtain ⟨x, hx, rfl⟩ := (AcrisMod.mem_fil_iff n r y).mp hy
  rw [AcrisMod.divFrobVal_mk n r hr hx hy, AcrisMod.galAct_mk, Acris.galAct_divFrob g r hr ⟨x, hx⟩]
  have hgal : AcrisMod.galAct n g (AcrisMod.mk n x) = AcrisMod.mk n (Acris.galAct g x) :=
    AcrisMod.galAct_mk n g x
  have heq : AcrisMod.divFrobVal n r hr (AcrisMod.galAct n g (AcrisMod.mk n x))
      (AcrisMod.galAct_mem_fil n g r hy) =
      AcrisMod.divFrobVal n r hr (AcrisMod.mk n (Acris.galAct g x))
      (hgal ▸ AcrisMod.galAct_mem_fil n g r hy) := by
    congr 1
  rw [heq, AcrisMod.divFrobVal_mk n r hr (Acris.galAct_mem_pdFil g r hx)]

lemma AcrisMod.galAct_divFrob (n : ℕ) (g : Gp p) (r : ℕ) (hr : r ≤ p - 1)
    (y : (AcrisMod.fil (p := p) n r).restrictScalars ℤ_[p]) :
    AcrisMod.galAct n g (AcrisMod.divFrob n r hr y) =
      AcrisMod.divFrob n r hr ⟨AcrisMod.galAct n g y.1, AcrisMod.galAct_mem_fil n g r y.2⟩ :=
  AcrisMod.galAct_divFrobVal n g r hr y.1 y.2

/-- Concrete instantiation of `FLPeriodTarget` on the torsion crystalline period ring
`A_cris / p^n` over `(ℤ_[p], id, p)` with the `Gp p`-action. -/
def AcrisModPeriodTarget (n : ℕ) :
    FLPeriodTarget ℤ_[p] (RingHom.id ℤ_[p]) p (Gp p) where
  Carrier := AcrisMod (p := p) n
  fil r := (AcrisMod.fil (p := p) n r).restrictScalars ℤ_[p]
  fil_zero := by
    ext x
    change x ∈ AcrisMod.fil (p := p) n 0 ↔ True
    rw [AcrisMod.fil_zero]
    simp
  fil_antitone := fun _ _ h _ hx => AcrisMod.fil_antitone n h hx
  divFrob r hr := AcrisMod.divFrob n r hr
  divFrob_succ r hr x := AcrisMod.divFrob_succ n hr x
  galAct :=
    { toFun := fun g => (AcrisMod.galAct (p := p) n g).toLinearMap
      map_one' := LinearMap.ext fun a => by
        change AcrisMod.galAct n 1 a = a
        rw [AcrisMod.galAct_one]
        rfl
      map_mul' := fun g₁ g₂ => LinearMap.ext fun a => by
        change AcrisMod.galAct n (g₁ * g₂) a = AcrisMod.galAct n g₁ (AcrisMod.galAct n g₂ a)
        rw [AcrisMod.galAct_mul]
        rfl }
  galAct_fil g r _ hx := AcrisMod.galAct_mem_fil n g r hx
  galAct_divFrob g r hr x := AcrisMod.galAct_divFrob n g r hr x

end New.Congruences.FontaineLaffaille
