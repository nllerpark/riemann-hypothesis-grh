/-
Copyright (c) 2026 Park Junhu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Park Junhu
-/
import New.Congruences.FontaineLaffaille.AcrisDivFrob
import Lib.PadicHodge.PeriodRings.DeRhamPeriods

/-!
# Fontaine's Period `t` in `A_cris` and the Fundamental Exact Sequence

Builds on `Acris.lean`, `AcrisDivFrob.lean`, and `DeRhamPeriods.lean` to construct:
1. `Acris.associated_p_frob_ofAinf_xi`: `φ(ξ) = p · u` with `u ∈ Acrisˣ`.
2. `Acris.tPeriod : Acris`: Fontaine's period element (up to the factor `p`, matching
   `New.Period.tPeriodAmax`) constructed directly in `A_cris`, satisfying:
   - `Acris.associated_mu_mul_p_tPeriod`: `Associated (ofAinf mu * p) Acris.tPeriod`
   - `Acris.tPeriod_mem_pdFil_one`: `Acris.tPeriod ∈ Acris.pdFil 1`
   - `Acris.frob_tPeriod`: `Acris.frob Acris.tPeriod = p * Acris.tPeriod`
   - `Acris.divFrob_tPeriod`: `Acris.divFrob 1 _ ⟨Acris.tPeriod, _⟩ = Acris.tPeriod`
   - `Acris.galAct_tPeriod`: `Acris.galAct g Acris.tPeriod = (cyclotomicGp g : ℤ_[p]) • Acris.tPeriod`
   - `Acris.tPeriod_pow_mem_pdFil`, `Acris.divFrob_tPeriod_pow`, `Acris.galAct_tPeriod_pow`,
     `Acris.tPeriod_ne_zero`.
3. `Acris.exists_frob_sub_self_eq`: surjectivity of `φ - 1 : A_cris → A_cris` via
   `Witt.artin_schreier_witt`.
4. `Acris.exists_algebraMap_eq_of_frob_eq`: `ker(φ - 1 : A_cris → A_cris) = ℤ_[p]`.
5. `AcrisMod.frob`, `AcrisMod.frob_sub_id_surjective`, `AcrisMod.ker_frob_sub_id`, and
   `AcrisMod.algebraMap_eq_zero_iff`: the exact sequence
   `0 → ℤ_[p] / p^n → A_cris / p^n —(φ - 1)→ A_cris / p^n → 0`.
-/

noncomputable section

namespace New.Congruences.FontaineLaffaille

open New New.Period New.Variety Ideal Submodule Nat
open scoped TensorProduct

variable {p : ℕ} [hp : ThePrime p]

/-! ### Helper hom-preservation lemmas on `Acris` and `AcrisMod` -/

private lemma Acris.frob_add (a b : Acris (p := p)) :
    Acris.frob (a + b) = Acris.frob a + Acris.frob b :=
  (Acris.frob (p := p)).map_add' a b

private lemma Acris.frob_sub (a b : Acris (p := p)) :
    Acris.frob (a - b) = Acris.frob a - Acris.frob b :=
  RingHom.map_sub (Acris.frob (p := p)).toRingHom a b

private lemma Acris.frob_mul (a b : Acris (p := p)) :
    Acris.frob (a * b) = Acris.frob a * Acris.frob b :=
  (Acris.frob (p := p)).map_mul' a b

private lemma Acris.frob_pow (a : Acris (p := p)) (k : ℕ) :
    Acris.frob (a ^ k) = (Acris.frob a) ^ k :=
  RingHom.map_pow (Acris.frob (p := p)).toRingHom a k

private lemma Acris.galAct_add (g : Gp p) (a b : Acris (p := p)) :
    Acris.galAct g (a + b) = Acris.galAct g a + Acris.galAct g b :=
  (Acris.galAct (p := p) g).map_add' a b

private lemma Acris.galAct_mul (g : Gp p) (a b : Acris (p := p)) :
    Acris.galAct g (a * b) = Acris.galAct g a * Acris.galAct g b :=
  (Acris.galAct (p := p) g).map_mul' a b

private lemma Acris.toAmax_add (a b : Acris (p := p)) :
    Acris.toAmax (a + b) = Acris.toAmax a + Acris.toAmax b :=
  (Acris.toAmax (p := p)).map_add' a b

private lemma Acris.toAmax_sub (a b : Acris (p := p)) :
    Acris.toAmax (a - b) = Acris.toAmax a - Acris.toAmax b :=
  RingHom.map_sub (Acris.toAmax (p := p)).toRingHom a b

private lemma Acris.toAmax_mul (a b : Acris (p := p)) :
    Acris.toAmax (a * b) = Acris.toAmax a * Acris.toAmax b :=
  (Acris.toAmax (p := p)).map_mul' a b

private lemma AcrisMod.mk_sub (n : ℕ) (a b : Acris (p := p)) :
    AcrisMod.mk n (a - b) = AcrisMod.mk n a - AcrisMod.mk n b :=
  RingHom.map_sub (AcrisMod.mk (p := p) n).toRingHom a b

private lemma AcrisMod.mk_mul (n : ℕ) (a b : Acris (p := p)) :
    AcrisMod.mk n (a * b) = AcrisMod.mk n a * AcrisMod.mk n b :=
  RingHom.map_mul (AcrisMod.mk (p := p) n).toRingHom a b

lemma Acris.toAmax_ofAinf' (a : Ainf (p := p)) :
    Acris.toAmax (Acris.ofAinf a) = algebraMap Ainf Amax a := by
  let h : Ainf →ₐ[ℤ_[p]] (AmaxObj (p := p)).obj :=
    IsScalarTower.toAlgHom ℤ_[p] Ainf (Amax (p := p))
  have hJ : ∀ x ∈ ({xi (p := p)} : Set Ainf), h x ∈ pdIdeal (AmaxObj (p := p)).obj := by
    rintro _ rfl
    have hp_pd : (p : Amax (p := p)) ∈ pdIdeal (Amax (p := p)) :=
      (AmaxObj (p := p)).property.p_mem_pdIdeal
    have hxi : h (xi (p := p)) = (p : Amax (p := p)) * Amax.xiDivP := (p_mul_X (p := p)).symm
    rw [hxi]
    exact Ideal.mul_mem_right _ _ hp_pd
  have hspec := (Envelope.existsUnique_lift ℤ_[p] ({xi (p := p)} : Set Ainf) h hJ).choose_spec.1
  exact AlgHom.congr_fun hspec a

/-! ### `φ(ξ) = p · u` with `u ∈ Acrisˣ` -/

lemma Acris.associated_p_frob_ofAinf_xi :
    Associated (p : Acris (p := p)) (Acris.frob (Acris.ofAinf (xi (p := p)))) := by
  have : Fact p.Prime := ⟨hp.out⟩
  set t : Ainf (p := p) := WittVector.teichmuller p (WittVector.constantCoeff (xi (p := p)))
  obtain ⟨u, hu⟩ : ∃ u : (Ainf (p := p))ˣ, (p : Ainf (p := p)) * u.val = xi (p := p) - t :=
    associated_p_xi_sub_teichmuller
  have hxi_eq : xi (p := p) = t + (p : Ainf (p := p)) * u.val := by
    linear_combination hu.symm
  have ht_ainf : t = xi (p := p) - (p : Ainf (p := p)) * u.val := by
    linear_combination hu
  have ht_mem : Acris.ofAinf t ∈ pdIdeal (Acris (p := p)) := by
    have ht_eq : Acris.ofAinf t =
        Acris.ofAinf (xi (p := p)) - (p : Acris (p := p)) * Acris.ofAinf u.val := by
      have := congrArg (Acris.ofAinf (p := p)) ht_ainf
      simpa [map_sub, map_mul, map_natCast] using this
    rw [ht_eq]
    exact Submodule.sub_mem _ Acris.ofAinf_xi_mem_pdIdeal
      (Ideal.mul_mem_right _ _ Acris.p_mem_pdIdeal)
  have hfrob_t : Acris.frob (Acris.ofAinf t) = (Acris.ofAinf t) ^ p := by
    rw [Acris.frob, Acris.act_ofAinf]
    change Acris.ofAinf (frobEnd t) = (Acris.ofAinf t) ^ p
    rw [frobEnd_teichmuller, map_pow]
  have htp_eq : (Acris.ofAinf t) ^ p =
      (p : Acris (p := p)) *
        (((p - 1)! : Acris (p := p)) * Acris.pd p (Acris.ofAinf t) ht_mem) := by
    have hfac := Acris.factorial_mul_pd p (Acris.ofAinf t) ht_mem
    have hp_fac : ((p * (p - 1)! : ℕ) : Acris (p := p)) = (p ! : Acris (p := p)) :=
      congrArg (Nat.cast : ℕ → Acris (p := p)) (Nat.mul_factorial_pred hp.out.ne_zero)
    rw [← hfac, ← hp_fac]
    push_cast
    ring
  set z : Acris (p := p) := ((p - 1)! : Acris (p := p)) * Acris.pd p (Acris.ofAinf t) ht_mem
  set v : Acris (p := p) := Acris.frob (Acris.ofAinf u.val)
  have hfrob_xi : Acris.frob (Acris.ofAinf (xi (p := p))) = (p : Acris (p := p)) * (v + z) := by
    have h1 : Acris.ofAinf (xi (p := p)) =
        Acris.ofAinf t + (p : Acris (p := p)) * Acris.ofAinf u.val := by
      have := congrArg (Acris.ofAinf (p := p)) hxi_eq
      simpa [map_add, map_mul, map_natCast] using this
    calc Acris.frob (Acris.ofAinf (xi (p := p)))
        = Acris.frob (Acris.ofAinf t + (p : Acris (p := p)) * Acris.ofAinf u.val) :=
            congrArg (Acris.frob (p := p)) h1
      _ = Acris.frob (Acris.ofAinf t) + Acris.frob ((p : Acris (p := p)) * Acris.ofAinf u.val) :=
            Acris.frob_add _ _
      _ = (Acris.ofAinf t) ^ p + (p : Acris (p := p)) * v := by
            rw [hfrob_t, Acris.frob_mul, map_natCast]
      _ = (p : Acris (p := p)) * z + (p : Acris (p := p)) * v := by rw [htp_eq]
      _ = (p : Acris (p := p)) * (v + z) := by ring
  have hp_dvd_pd_pow : (p : Acris (p := p)) ∣ (Acris.pd p (Acris.ofAinf t) ht_mem) ^ p := by
    have hpow_eq : (p ! : Acris (p := p)) ^ p * (Acris.pd p (Acris.ofAinf t) ht_mem) ^ p =
        ((p * p)! : Acris (p := p)) * Acris.pd (p * p) (Acris.ofAinf t) ht_mem := by
      calc (p ! : Acris (p := p)) ^ p * (Acris.pd p (Acris.ofAinf t) ht_mem) ^ p
          = ((p ! : Acris (p := p)) * Acris.pd p (Acris.ofAinf t) ht_mem) ^ p := (mul_pow _ _ _).symm
        _ = ((Acris.ofAinf t) ^ p) ^ p := by rw [Acris.factorial_mul_pd]
        _ = (Acris.ofAinf t) ^ (p * p) := (pow_mul _ _ _).symm
        _ = ((p * p)! : Acris (p := p)) * Acris.pd (p * p) (Acris.ofAinf t) ht_mem :=
            (Acris.factorial_mul_pd (p * p) (Acris.ofAinf t) ht_mem).symm
    have hval_ge : p + 1 ≤ padicValNat p (p * p)! := by
      have hlog : Nat.log p (p * p) < 3 := by
        rw [← sq, Nat.log_pow hp.out.one_lt]
        omega
      rw [padicValNat_factorial hlog]
      have hsum : ∑ i ∈ Finset.Ico 1 3, p * p / p ^ i = p + 1 := by
        have h13 : Finset.Ico 1 3 = {1, 2} := by decide
        rw [h13, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
        simp [pow_one, sq, Nat.mul_div_cancel _ hp.out.pos, Nat.div_self (Nat.mul_pos hp.out.pos hp.out.pos)]
      rw [hsum]
    have hp_dvd_nat : p ^ (p + 1) ∣ (p * p)! := by
      have h1 : p ^ padicValNat p (p * p)! ∣ (p * p)! := pow_padicValNat_dvd
      exact (Nat.pow_dvd_pow p hval_ge).trans h1
    rcases hp_dvd_nat with ⟨q, hq⟩
    have hcop_m : Nat.Coprime p ((p - 1)! ^ p) := by
      refine Nat.Coprime.pow_right p ?_
      rw [hp.out.coprime_iff_not_dvd]
      intro hd
      have := (hp.out.dvd_factorial).mp hd
      have := hp.out.two_le
      omega
    have hm_unit : IsUnit (((p - 1)! ^ p : ℕ) : Acris (p := p)) := by
      obtain ⟨a, b, hab⟩ := hcop_m.cast (R := Acris (p := p))
      have h_u : IsUnit ((p : Acris (p := p)) * (-a) + 1) :=
        Ideal.mem_jacobson_bot.mp
          ((AcrisObj (p := p)).property.complete.le_jacobson_bot _ (Ideal.subset_span rfl)) (-a)
      refine isUnit_of_dvd_unit ⟨b, ?_⟩ h_u
      have : (a : Acris (p := p)) * p + b * (((p - 1)! ^ p : ℕ) : Acris (p := p)) = 1 := by
        simpa [mul_comm] using hab
      linear_combination -this
    have hp_fac : ((p * (p - 1)! : ℕ) : Acris (p := p)) = (p ! : Acris (p := p)) :=
      congrArg (Nat.cast : ℕ → Acris (p := p)) (Nat.mul_factorial_pred hp.out.ne_zero)
    have hcancel : (p : Acris (p := p)) ^ p *
        ((((p - 1)! ^ p : ℕ) : Acris (p := p)) * (Acris.pd p (Acris.ofAinf t) ht_mem) ^ p) =
        (p : Acris (p := p)) ^ p *
          ((p : Acris (p := p)) * ((q : Acris (p := p)) * Acris.pd (p * p) (Acris.ofAinf t) ht_mem)) := by
      calc (p : Acris (p := p)) ^ p *
            ((((p - 1)! ^ p : ℕ) : Acris (p := p)) * (Acris.pd p (Acris.ofAinf t) ht_mem) ^ p)
          = (p ! : Acris (p := p)) ^ p * (Acris.pd p (Acris.ofAinf t) ht_mem) ^ p := by
              rw [← hp_fac]; push_cast; ring
        _ = ((p * p)! : Acris (p := p)) * Acris.pd (p * p) (Acris.ofAinf t) ht_mem := hpow_eq
        _ = ((p ^ (p + 1) * q : ℕ) : Acris (p := p)) * Acris.pd (p * p) (Acris.ofAinf t) ht_mem := by
              rw [hq]
        _ = _ := by push_cast; rw [pow_succ]; ring
    have hreg := Acris.p_pow_regular (p := p) p hcancel
    rcases hm_unit.exists_left_inv with ⟨minv, hminv⟩
    refine ⟨minv * ((q : Acris (p := p)) * Acris.pd (p * p) (Acris.ofAinf t) ht_mem), ?_⟩
    have h1 := congrArg (minv * ·) hreg
    rw [← mul_assoc, hminv, one_mul] at h1
    rw [h1]
    ring
  have hp_dvd_z_pow : (p : Acris (p := p)) ∣ z ^ p := by
    rw [show z ^ p = ((p - 1)! : Acris (p := p)) ^ p * (Acris.pd p (Acris.ofAinf t) ht_mem) ^ p from
      mul_pow _ _ _]
    exact dvd_mul_of_dvd_right hp_dvd_pd_pow _
  have hz_jac : z ∈ Ideal.jacobson (⊥ : Ideal (Acris (p := p))) := by
    refine Ideal.isRadical_jacobson (⊥ : Ideal (Acris (p := p))) ⟨p, ?_⟩
    exact (AcrisObj (p := p)).property.complete.le_jacobson_bot _
      (Ideal.mem_span_singleton.mpr hp_dvd_z_pow)
  have hv_unit : IsUnit v := (u.isUnit.map (Acris.ofAinf (p := p))).map (Acris.frob (p := p))
  rcases hv_unit.exists_left_inv with ⟨vinv, hvinv⟩
  have h1_unit : IsUnit (1 + vinv * z) := by
    have hmul : vinv * z ∈ Ideal.jacobson (⊥ : Ideal (Acris (p := p))) :=
      Ideal.mul_mem_left _ vinv hz_jac
    have hjac := Ideal.mem_jacobson_bot.mp hmul (1 : Acris (p := p))
    rwa [mul_one, add_comm] at hjac
  have hvz_unit : IsUnit (v + z) := by
    have heq : v + z = v * (1 + vinv * z) := by
      symm
      calc v * (1 + vinv * z) = v + (v * vinv) * z := by ring
        _ = v + (vinv * v) * z := by rw [mul_comm v vinv]
        _ = v + z := by rw [hvinv, one_mul]
    rw [heq]
    exact hv_unit.mul h1_unit
  exact ⟨hvz_unit.unit, hfrob_xi.symm⟩

/-! ### Construction of `Acris.tPeriod : Acris` -/

lemma Acris.exists_sub_mul_frob_eq {u : Acris (p := p)} (hp_dvd : (p : Acris (p := p)) ∣ u)
    (w : Acris (p := p)) :
    ∃ c : Acris (p := p), c - u * Acris.frob c = w := by
  have hcomp : IsAdicComplete (Ideal.span {(p : Acris (p := p))}) (Acris (p := p)) :=
    (AcrisObj (p := p)).property.complete
  have hcompZ : IsAdicComplete (Ideal.span {(p : ℤ)}) (Acris (p := p)) :=
    isAdicComplete_over_base (S := ℤ) hcomp
  let f : Acris (p := p) →+ Acris (p := p) :=
    AddMonoidHom.id (Acris (p := p)) -
      (AddMonoidHom.mulLeft u).comp (Acris.frob (p := p)).toRingHom.toAddMonoidHom
  have h_step : ∀ v : Acris (p := p), ∃ n y : Acris (p := p), v = f n + (p : ℤ) • y := by
    intro v
    obtain ⟨y, hy⟩ : (p : Acris (p := p)) ∣ u * Acris.frob v := hp_dvd.mul_right _
    refine ⟨v, y, ?_⟩
    change v = (v - u * Acris.frob v) + (p : ℤ) • y
    rw [zsmul_eq_mul, Int.cast_natCast, ← hy]
    ring
  simpa [f] using mem_range_of_approx f (map_zsmul f p) id h_step w

private lemma Acris.galAct_tPeriod_aux (u : (Acris (p := p))ˣ) (c : Acris (p := p))
    (phi_μ : Acris.frob (Acris.ofAinf (mu (p := p))) =
      (p : Acris (p := p)) * (u : Acris (p := p)) * Acris.ofAinf (mu (p := p)))
    (phi_t : Acris.frob (Acris.ofAinf (mu (p := p)) * ((p : Acris (p := p)) + Acris.ofAinf (mu (p := p)) * c)) =
      (p : Acris (p := p)) * (Acris.ofAinf (mu (p := p)) * ((p : Acris (p := p)) + Acris.ofAinf (mu (p := p)) * c)))
    (g : Gp p) :
    Acris.galAct g (Acris.ofAinf (mu (p := p)) * ((p : Acris (p := p)) + Acris.ofAinf (mu (p := p)) * c)) =
      (cyclotomicGp g : ℤ_[p]) •
        (Acris.ofAinf (mu (p := p)) * ((p : Acris (p := p)) + Acris.ofAinf (mu (p := p)) * c)) := by
  set μ : Acris (p := p) := Acris.ofAinf (mu (p := p))
  set t : Acris (p := p) := μ * ((p : Acris (p := p)) + μ * c)
  set χ : ℤ_[p] := (cyclotomicGp g : ℤ_[p])
  set δ : Acris (p := p) := Acris.galAct g t - χ • t with hδ
  have phi_δ : Acris.frob δ = (p : Acris (p := p)) * δ := by
    have h2 : Acris.frob (χ • t) = χ • Acris.frob t :=
      LinearMap.map_smul (Acris.frob (p := p)).toLinearMap χ t
    rw [hδ, Acris.frob_sub, ← Acris.galAct_frob g t, h2, phi_t]
    have h3 : Acris.galAct g ((p : Acris (p := p)) * t) =
        (p : Acris (p := p)) * Acris.galAct g t := by
      rw [Acris.galAct_mul, map_natCast]
    rw [h3, mul_sub, mul_smul_comm]
  have h_dvd : ∀ n : ℕ, (p : Acris (p := p)) ^ n * μ ^ 2 ∣ δ := by
    intro n
    induction n with
    | zero =>
      obtain ⟨d, hd⟩ : mu (p := p) ^ 2 ∣ g • mu (p := p) - χ • mu (p := p) :=
        Lift.mu_sq_dvd_smul_mu_sub g
      have h_gμ : Acris.galAct g μ =
          μ ^ 2 * Acris.ofAinf d + algebraMap ℤ_[p] (Acris (p := p)) χ * μ := by
        have h1 : g • mu (p := p) = mu (p := p) ^ 2 * d + χ • mu (p := p) :=
          eq_add_of_sub_eq hd
        calc Acris.galAct g μ
            = Acris.ofAinf (g • mu (p := p)) := Acris.act_ofAinf (1, g) (mu (p := p))
          _ = Acris.ofAinf (mu (p := p) ^ 2 * d + χ • mu (p := p)) := by rw [h1]
          _ = μ ^ 2 * Acris.ofAinf d + algebraMap ℤ_[p] (Acris (p := p)) χ * μ := by
                rw [map_add, map_mul, map_pow, map_smul, Algebra.smul_def]
      have h_gt : Acris.galAct g t =
          Acris.galAct g μ * ((p : Acris (p := p)) + Acris.galAct g μ * Acris.galAct g c) := by
        change Acris.galAct g (μ * ((p : Acris (p := p)) + μ * c)) = _
        rw [Acris.galAct_mul, Acris.galAct_add, map_natCast, Acris.galAct_mul]
      refine ⟨(p : Acris (p := p)) * Acris.ofAinf d +
          (algebraMap ℤ_[p] (Acris (p := p)) χ + μ * Acris.ofAinf d) ^ 2 * Acris.galAct g c -
          χ • c, ?_⟩
      have hχc : χ • c = algebraMap ℤ_[p] (Acris (p := p)) χ * c := Algebra.smul_def χ c
      have hχt : χ • t = algebraMap ℤ_[p] (Acris (p := p)) χ * t := Algebra.smul_def χ t
      rw [pow_zero, one_mul, hδ, h_gt, h_gμ, hχc, hχt]
      dsimp only [t]
      ring
    | succ n ih =>
      obtain ⟨z, hz⟩ := ih
      refine ⟨(u : Acris (p := p)) ^ 2 * Acris.frob z, ?_⟩
      apply Acris.p_regular (p := p)
      change (p : Acris (p := p)) * δ =
        (p : Acris (p := p)) *
          ((p : Acris (p := p)) ^ (n + 1) * μ ^ 2 * ((u : Acris (p := p)) ^ 2 * Acris.frob z))
      have hfp : Acris.frob ((p : Acris (p := p)) ^ n) = (p : Acris (p := p)) ^ n := by
        rw [Acris.frob_pow, map_natCast]
      have hfμ : Acris.frob (μ ^ 2) = (Acris.frob μ) ^ 2 := Acris.frob_pow μ 2
      calc (p : Acris (p := p)) * δ
          = Acris.frob δ := phi_δ.symm
        _ = Acris.frob ((p : Acris (p := p)) ^ n * μ ^ 2 * z) := congrArg (Acris.frob (p := p)) hz
        _ = Acris.frob ((p : Acris (p := p)) ^ n) * Acris.frob (μ ^ 2) * Acris.frob z := by
              rw [Acris.frob_mul, Acris.frob_mul]
        _ = (p : Acris (p := p)) ^ n * ((p : Acris (p := p)) * (u : Acris (p := p)) * μ) ^ 2 *
              Acris.frob z := by rw [hfp, hfμ, phi_μ]
        _ = (p : Acris (p := p)) *
              ((p : Acris (p := p)) ^ (n + 1) * μ ^ 2 *
                ((u : Acris (p := p)) ^ 2 * Acris.frob z)) := by rw [pow_succ]; ring
  have hδ0 : δ = 0 := by
    refine IsHausdorff.haus' (I := Ideal.span {(p : Acris (p := p))})
      (self := (AcrisObj (p := p)).property.complete.toIsHausdorff) δ fun n => ?_
    rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton]
    exact dvd_of_mul_right_dvd (h_dvd n)
  exact sub_eq_zero.mp hδ0

/-- Existence of Fontaine's period `t` in `A_cris` (up to the factor `p`, matching
`New.Period.tPeriodAmax`): a unit multiple of `μ * p` satisfying `φ(t) = p * t` and
`g • t = χ_cyc(g) • t` for all `g ∈ G_p`. -/
theorem Acris.exists_tPeriod :
    ∃ t : Acris (p := p),
      Associated (Acris.ofAinf (mu (p := p)) * (p : Acris (p := p))) t ∧
      Acris.frob t = (p : Acris (p := p)) * t ∧
      ∀ g : Gp p, Acris.galAct g t = (cyclotomicGp g : ℤ_[p]) • t := by
  set μ : Acris (p := p) := Acris.ofAinf (mu (p := p)) with hμ
  obtain ⟨u, hu⟩ : ∃ u : (Acris (p := p))ˣ,
      (p : Acris (p := p)) * (u : Acris (p := p)) = Acris.frob (Acris.ofAinf (xi (p := p))) :=
    Acris.associated_p_frob_ofAinf_xi
  have hfrob_tau : Acris.frob (Acris.ofAinf (tau (p := p))) = μ := by
    rw [Acris.frob, Acris.act_ofAinf]
    change Acris.ofAinf (frobEnd (tau (p := p))) = μ
    rw [frobEnd_tau]
  obtain ⟨w, hw⟩ : μ ∣ (p : Acris (p := p)) * (u : Acris (p := p)) - (p : Acris (p := p)) := by
    have h1 : Acris.ofAinf (frobEnd (tau (p := p))) ∣
        Acris.ofAinf (frobEnd (xi (p := p) - (p : Ainf (p := p)))) :=
      map_dvd (Acris.ofAinf (p := p)) (map_dvd frobEnd tau_dvd_xi_sub_p)
    have h2 : Acris.ofAinf (frobEnd (xi (p := p) - (p : Ainf (p := p)))) =
        (p : Acris (p := p)) * (u : Acris (p := p)) - (p : Acris (p := p)) := by
      rw [map_sub, map_natCast, map_sub, map_natCast]
      have h3 : Acris.ofAinf (frobEnd (xi (p := p))) = Acris.frob (Acris.ofAinf (xi (p := p))) :=
        (Acris.act_ofAinf (Multiplicative.ofAdd 1, 1) (xi (p := p))).symm
      rw [h3, ← hu]
    rw [frobEnd_tau, h2] at h1
    exact h1
  obtain ⟨c, hc⟩ : ∃ c : Acris (p := p),
      c - (p : Acris (p := p)) * (u : Acris (p := p)) ^ 2 * Acris.frob c = w :=
    Acris.exists_sub_mul_frob_eq (dvd_mul_right _ _) w
  have phi_μ : Acris.frob μ = (p : Acris (p := p)) * (u : Acris (p := p)) * μ := by
    have hmul : μ = Acris.ofAinf (xi (p := p)) * Acris.ofAinf (tau (p := p)) := by
      rw [hμ, ← xi_mul_tau, map_mul]
    calc Acris.frob μ
        = Acris.frob (Acris.ofAinf (xi (p := p)) * Acris.ofAinf (tau (p := p))) :=
            congrArg (Acris.frob (p := p)) hmul
      _ = Acris.frob (Acris.ofAinf (xi (p := p))) * Acris.frob (Acris.ofAinf (tau (p := p))) :=
            Acris.frob_mul _ _
      _ = (p : Acris (p := p)) * (u : Acris (p := p)) * μ := by rw [← hu, hfrob_tau]
  let t : Acris (p := p) := μ * ((p : Acris (p := p)) + μ * c)
  have t_eq : μ * (p : Acris (p := p)) *
      ((u : Acris (p := p)) + μ * (u : Acris (p := p)) ^ 2 * Acris.frob c) = t := by
    linear_combination μ * hw - μ ^ 2 * hc
  have phi_t : Acris.frob t = (p : Acris (p := p)) * t := by
    have h1 : Acris.frob t =
        Acris.frob μ * ((p : Acris (p := p)) + Acris.frob μ * Acris.frob c) := by
      change Acris.frob (μ * ((p : Acris (p := p)) + μ * c)) = _
      rw [Acris.frob_mul, Acris.frob_add, map_natCast, Acris.frob_mul]
    rw [h1, phi_μ, ← t_eq]
    ring
  have hμ_jac : μ ∈ Ideal.jacobson (⊥ : Ideal (Acris (p := p))) := by
    have hμ_pd : μ ∈ pdIdeal (Acris (p := p)) := by
      rw [hμ, ← xi_mul_tau, map_mul]
      exact Ideal.mul_mem_right _ _ Acris.ofAinf_xi_mem_pdIdeal
    have hp_dvd_μp : (p : Acris (p := p)) ∣ μ ^ p :=
      (Nat.cast_dvd_cast (Nat.dvd_factorial hp.out.pos le_rfl)).trans (hμ_pd p)
    refine Ideal.isRadical_jacobson (⊥ : Ideal (Acris (p := p))) ⟨p, ?_⟩
    exact (AcrisObj (p := p)).property.complete.le_jacobson_bot _
      (Ideal.mem_span_singleton.mpr hp_dvd_μp)
  have h_unit : IsUnit ((u : Acris (p := p)) + μ * (u : Acris (p := p)) ^ 2 * Acris.frob c) := by
    set uinv : Acris (p := p) := ((u⁻¹ : (Acris (p := p))ˣ) : Acris (p := p))
    have h1 : IsUnit (1 + uinv * (μ * (u : Acris (p := p)) ^ 2 * Acris.frob c)) := by
      have hmem : uinv * (μ * (u : Acris (p := p)) ^ 2 * Acris.frob c) ∈
          Ideal.jacobson (⊥ : Ideal (Acris (p := p))) := by
        rw [show uinv * (μ * (u : Acris (p := p)) ^ 2 * Acris.frob c) =
            (uinv * (u : Acris (p := p)) ^ 2 * Acris.frob c) * μ by ring]
        exact Ideal.mul_mem_left _ _ hμ_jac
      have hjac := Ideal.mem_jacobson_bot.mp hmem (1 : Acris (p := p))
      rwa [mul_one, add_comm] at hjac
    have heq : (u : Acris (p := p)) + μ * (u : Acris (p := p)) ^ 2 * Acris.frob c =
        (u : Acris (p := p)) *
          (1 + uinv * (μ * (u : Acris (p := p)) ^ 2 * Acris.frob c)) := by
      have huu : (u : Acris (p := p)) * uinv = 1 := Units.mul_inv u
      symm
      calc (u : Acris (p := p)) *
            (1 + uinv * (μ * (u : Acris (p := p)) ^ 2 * Acris.frob c))
          = (u : Acris (p := p)) +
              ((u : Acris (p := p)) * uinv) *
                (μ * (u : Acris (p := p)) ^ 2 * Acris.frob c) := by ring
        _ = (u : Acris (p := p)) + μ * (u : Acris (p := p)) ^ 2 * Acris.frob c := by
              rw [huu, one_mul]
    rw [heq]
    exact u.isUnit.mul h1
  exact ⟨t, ⟨h_unit.unit, t_eq⟩, phi_t, fun g => Acris.galAct_tPeriod_aux u c phi_μ phi_t g⟩

/-- Chosen Fontaine period `t ∈ A_cris` (matching `New.Period.tPeriodAmax`). -/
def Acris.tPeriod : Acris (p := p) :=
  (Acris.exists_tPeriod (p := p)).choose

lemma Acris.associated_mu_mul_p_tPeriod :
    Associated (Acris.ofAinf (mu (p := p)) * (p : Acris (p := p))) (Acris.tPeriod (p := p)) :=
  (Acris.exists_tPeriod (p := p)).choose_spec.1

lemma Acris.frob_tPeriod :
    Acris.frob (Acris.tPeriod (p := p)) = (p : Acris (p := p)) * Acris.tPeriod (p := p) :=
  (Acris.exists_tPeriod (p := p)).choose_spec.2.1

lemma Acris.galAct_tPeriod (g : Gp p) :
    Acris.galAct g (Acris.tPeriod (p := p)) =
      (cyclotomicGp g : ℤ_[p]) • Acris.tPeriod (p := p) :=
  (Acris.exists_tPeriod (p := p)).choose_spec.2.2 g

lemma Acris.tPeriod_mem_pdFil_one : Acris.tPeriod (p := p) ∈ Acris.pdFil (p := p) 1 := by
  obtain ⟨u, hu⟩ := Acris.associated_mu_mul_p_tPeriod (p := p)
  rw [Acris.pdFil, Ideal.mem_iInf]
  intro m
  refine Ideal.mem_sup_left ?_
  have ht_eq : Acris.tPeriod (p := p) =
      (Acris.ofAinf (tau (p := p)) * (p : Acris (p := p)) * (u : Acris (p := p))) *
        Acris.pd 1 (Acris.ofAinf (xi (p := p))) Acris.ofAinf_xi_mem_pdIdeal := by
    have hpd1 : Acris.pd 1 (Acris.ofAinf (xi (p := p))) Acris.ofAinf_xi_mem_pdIdeal =
        Acris.ofAinf (xi (p := p)) := by
      have := Acris.factorial_mul_pd 1 (Acris.ofAinf (xi (p := p))) Acris.ofAinf_xi_mem_pdIdeal
      simpa using this
    rw [hpd1, ← hu, ← xi_mul_tau, map_mul]
    ring
  rw [ht_eq]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨1, le_rfl, rfl⟩)

lemma Acris.divFrob_tPeriod :
    Acris.divFrob (p := p) 1 (by have := hp.out.two_le; omega)
      ⟨Acris.tPeriod (p := p), Acris.tPeriod_mem_pdFil_one⟩ =
      Acris.tPeriod (p := p) := by
  apply Acris.p_regular (p := p)
  change (p : Acris (p := p)) *
      Acris.divFrob 1 (by have := hp.out.two_le; omega)
        ⟨Acris.tPeriod (p := p), Acris.tPeriod_mem_pdFil_one⟩ =
      (p : Acris (p := p)) * Acris.tPeriod (p := p)
  have h := Acris.p_pow_mul_divFrob (p := p) 1 (by have := hp.out.two_le; omega)
    ⟨Acris.tPeriod (p := p), Acris.tPeriod_mem_pdFil_one⟩
  rw [pow_one] at h
  rw [h, Acris.frob_tPeriod]

lemma Acris.tPeriod_pow_mem_pdFil (r : ℕ) :
    Acris.tPeriod (p := p) ^ r ∈ Acris.pdFil (p := p) r := by
  obtain ⟨u, hu⟩ := Acris.associated_mu_mul_p_tPeriod (p := p)
  rw [Acris.pdFil, Ideal.mem_iInf]
  intro m
  refine Ideal.mem_sup_left ?_
  have htr_eq : Acris.tPeriod (p := p) ^ r =
      ((r ! : Acris (p := p)) *
        (Acris.ofAinf (tau (p := p)) * (p : Acris (p := p)) * (u : Acris (p := p))) ^ r) *
        Acris.pd r (Acris.ofAinf (xi (p := p))) Acris.ofAinf_xi_mem_pdIdeal := by
    have hfac := Acris.factorial_mul_pd r (Acris.ofAinf (xi (p := p))) Acris.ofAinf_xi_mem_pdIdeal
    have hbase : Acris.ofAinf (mu (p := p)) * (p : Acris (p := p)) * (u : Acris (p := p)) =
        Acris.ofAinf (xi (p := p)) *
          (Acris.ofAinf (tau (p := p)) * (p : Acris (p := p)) * (u : Acris (p := p))) := by
      rw [← xi_mul_tau, map_mul]
      ring
    calc Acris.tPeriod (p := p) ^ r
        = (Acris.ofAinf (mu (p := p)) * (p : Acris (p := p)) * (u : Acris (p := p))) ^ r := by
            rw [hu]
      _ = (Acris.ofAinf (xi (p := p)) *
            (Acris.ofAinf (tau (p := p)) * (p : Acris (p := p)) * (u : Acris (p := p)))) ^ r := by
            rw [hbase]
      _ = (Acris.ofAinf (xi (p := p))) ^ r *
            (Acris.ofAinf (tau (p := p)) * (p : Acris (p := p)) * (u : Acris (p := p))) ^ r :=
            mul_pow _ _ _
      _ = ((r ! : Acris (p := p)) *
            Acris.pd r (Acris.ofAinf (xi (p := p))) Acris.ofAinf_xi_mem_pdIdeal) *
            (Acris.ofAinf (tau (p := p)) * (p : Acris (p := p)) * (u : Acris (p := p))) ^ r := by
            rw [hfac]
      _ = _ := by ring
  rw [htr_eq]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨r, le_rfl, rfl⟩)

lemma Acris.divFrob_tPeriod_pow (r : ℕ) (hr : r ≤ p - 1) :
    Acris.divFrob (p := p) r hr
      ⟨Acris.tPeriod (p := p) ^ r, Acris.tPeriod_pow_mem_pdFil r⟩ =
      Acris.tPeriod (p := p) ^ r := by
  apply Acris.p_pow_regular (p := p) r
  change (p : Acris (p := p)) ^ r *
      Acris.divFrob r hr ⟨Acris.tPeriod (p := p) ^ r, Acris.tPeriod_pow_mem_pdFil r⟩ =
    (p : Acris (p := p)) ^ r * Acris.tPeriod (p := p) ^ r
  rw [Acris.p_pow_mul_divFrob, map_pow, Acris.frob_tPeriod, mul_pow]

lemma Acris.galAct_tPeriod_pow (r : ℕ) (g : Gp p) :
    Acris.galAct g (Acris.tPeriod (p := p) ^ r) =
      ((cyclotomicGp g : ℤ_[p]) ^ r) • Acris.tPeriod (p := p) ^ r := by
  rw [map_pow, Acris.galAct_tPeriod, smul_pow]

lemma Acris.tPeriod_ne_zero : Acris.tPeriod (p := p) ≠ 0 := by
  intro h0
  obtain ⟨u, hu⟩ := Acris.associated_mu_mul_p_tPeriod (p := p)
  have h1 : Acris.ofAinf (mu (p := p)) * (p : Acris (p := p)) = 0 := by
    have := congrArg (· * ((u⁻¹ : (Acris (p := p))ˣ) : Acris (p := p))) hu
    rw [h0, zero_mul, mul_assoc, Units.mul_inv, mul_one] at this
    exact this
  have h2 := congrArg (Acris.toBPlus (p := p)) h1
  have hof : Acris.toBPlus (Acris.ofAinf (mu (p := p))) = algebraMap Ainf BPlus (mu (p := p)) := by
    change algebraMap Amax BPlus (Acris.toAmax (Acris.ofAinf (mu (p := p)))) = _
    rw [Acris.toAmax_ofAinf', ← IsScalarTower.algebraMap_apply Ainf Amax BPlus]
  have hmul_b : Acris.toBPlus (Acris.ofAinf (mu (p := p)) * (p : Acris (p := p))) =
      Acris.toBPlus (Acris.ofAinf (mu (p := p))) * (p : BPlus (p := p)) := by
    rw [show Acris.toBPlus (Acris.ofAinf (mu (p := p)) * (p : Acris (p := p))) =
        Acris.toBPlus (Acris.ofAinf (mu (p := p))) * Acris.toBPlus (p : Acris (p := p)) from
      (Acris.toBPlus (p := p)).map_mul' _ _, map_natCast]
  have hzero_b : Acris.toBPlus (0 : Acris (p := p)) = 0 :=
    RingHom.map_zero (Acris.toBPlus (p := p)).toRingHom
  rw [hmul_b, hzero_b, hof] at h2
  have hp_ne : (p : BPlus (p := p)) ≠ 0 := (BPlus.isUnit_p (p := p)).ne_zero
  exact BPlus.mu_ne_zero ((mul_eq_zero.mp h2).resolve_right hp_ne)

/-! ### Compatibility of `Acris.toAmax` with `frob` and `Amax^{φ=1} = ℤ_[p]` -/

lemma Acris.toAmax_frob (x : Acris (p := p)) :
    Acris.toAmax (Acris.frob x) = frobEnd (Acris.toAmax x) := by
  let frobAmax : Amax (p := p) →ₐ[ℤ_[p]] Amax (p := p) :=
    MulSemiringAction.toAlgHom ℤ_[p] (Amax (p := p)) ((Multiplicative.ofAdd 1, 1) : FrobGal (p := p))
  let h : Ainf →ₐ[ℤ_[p]] (AmaxObj (p := p)).obj :=
    frobAmax.comp (IsScalarTower.toAlgHom ℤ_[p] Ainf (Amax (p := p)))
  have hJ : ∀ y ∈ ({xi (p := p)} : Set Ainf), h y ∈ pdIdeal (AmaxObj (p := p)).obj := by
    rintro _ rfl
    have hp_pd : (p : Amax (p := p)) ∈ pdIdeal (Amax (p := p)) :=
      (AmaxObj (p := p)).property.p_mem_pdIdeal
    obtain ⟨u, hu⟩ := associated_p_frobEnd_xi (p := p)
    have hval : h (xi (p := p)) = (p : Amax (p := p)) * (u : Amax (p := p)) := by
      change frobEnd (algebraMap Ainf Amax (xi (p := p))) = _
      rw [frobEnd_algebraMap, hu]
    rw [hval]
    exact Ideal.mul_mem_right _ _ hp_pd
  have huniq :
      (⟨CommAlgCat.ofHom (Acris.toAmax.comp (Acris.frob (p := p)))⟩ : AcrisObj ⟶ AmaxObj) =
        ⟨CommAlgCat.ofHom (frobAmax.comp (Acris.toAmax (p := p)))⟩ := by
    refine (Envelope.existsUnique_lift ℤ_[p] ({xi (p := p)} : Set Ainf) h hJ).unique ?_ ?_
    · exact AlgHom.ext fun a => by
        change Acris.toAmax (Acris.frob (Acris.ofAinf a)) = frobEnd (algebraMap Ainf Amax a)
        rw [Acris.frob, Acris.act_ofAinf, Acris.toAmax_ofAinf', frobEnd_algebraMap]
        rfl
    · exact AlgHom.ext fun a => by
        change frobEnd (Acris.toAmax (Acris.ofAinf a)) = frobEnd (algebraMap Ainf Amax a)
        rw [Acris.toAmax_ofAinf']
  exact AlgHom.congr_fun (congrArg (fun f => f.hom.hom) huniq) x

lemma Amax.exists_algebraMap_eq_of_frobEnd_eq (c : Amax (p := p)) (hc : frobEnd c = c) :
    ∃ b : ℤ_[p], algebraMap ℤ_[p] (Amax (p := p)) b = c := by
  have h_amax : ∀ v ∈ ({algebraMap Amax BPlus c} : Set (BPlus (p := p))), v ∈ amaxImage :=
    fun v hv => ⟨c, hv.symm⟩
  have h_frob : ∀ v ∈ ({algebraMap Amax BPlus c} : Set (BPlus (p := p))),
      ∃ w ∈ ({algebraMap Amax BPlus c} : Set (BPlus (p := p))),
        xi (p := p) ^ 0 • v = (1 : Ainf (p := p)) • frobEnd w := by
    rintro _ rfl
    refine ⟨algebraMap Amax BPlus c, rfl, ?_⟩
    rw [pow_zero, one_smul, one_smul, frobEnd_algebraMap, hc]
  obtain ⟨a, ha⟩ : ∃ a : Ainf (p := p),
      algebraMap Ainf BPlus a = (p : BPlus (p := p)) ^ 1 * algebraMap Amax BPlus c :=
    exists_Ainf_eq_of_contraction {algebraMap Amax BPlus c} 0 1 h_amax h_frob _ rfl
  have ha_amax : algebraMap Ainf Amax a = (p : Amax (p := p)) * c := by
    apply injective_Amax_BPlus
    change algebraMap Amax BPlus (algebraMap Ainf Amax a) =
      algebraMap Amax BPlus ((p : Amax (p := p)) * c)
    rw [← IsScalarTower.algebraMap_apply Ainf Amax BPlus, ha, pow_one, map_mul, map_natCast]
  have ha_fixed : frobEnd a = a := by
    have h1 : algebraMap Ainf BPlus (frobEnd a) = algebraMap Ainf BPlus a := by
      have hf : algebraMap Ainf BPlus (frobEnd a) = frobEnd (algebraMap Ainf BPlus a) :=
        (frobEnd_algebraMap a).symm
      rw [hf, ha, map_mul, map_pow, map_natCast, frobEnd_algebraMap, hc]
    exact FaithfulSMul.algebraMap_injective Ainf (BPlus (p := p)) h1
  obtain ⟨b, rfl⟩ : ∃ b : ℤ_[p], algebraMap ℤ_[p] (Ainf (p := p)) b = a :=
    exists_algebraMap_eq_of_frobenius_eq a (by rwa [← frobEnd_eq_frobenius])
  have hp_dvd_b : (p : ℤ_[p]) ∣ b := by
    have hmem : algebraMap ℤ_[p] (Ainf (p := p)) b ∈ Ideal.span {(p : Ainf (p := p)), xi (p := p)} := by
      simpa using Amax.mem_span_pow_of_p_pow_dvd (m := 1) ⟨c, by simpa [pow_one] using ha_amax⟩
    have htheta : (p : OC (p := p)) ∣ theta (algebraMap ℤ_[p] (Ainf (p := p)) b) := by
      rcases Ideal.mem_span_pair.mp hmem with ⟨r, s, hrs⟩
      have := congrArg theta hrs
      rw [map_add, map_mul, map_mul, map_natCast, theta_xi, mul_zero, add_zero] at this
      exact ⟨theta r, by rw [← this, mul_comm]⟩
    have hnorm : ‖(b : ℚ_[p])‖ ≤ ‖(p : ℚ_[p])‖ := by
      rcases htheta with ⟨z, hz⟩
      have hval : (algebraMap ℤ_[p] ℂ_[p] b : ℂ_[p]) = (p : ℂ_[p]) * (z : ℂ_[p]) := by
        have h1 : OC.toPadicIntAlgHom (theta (p := p)) (algebraMap ℤ_[p] (Ainf (p := p)) b) =
            algebraMap ℤ_[p] ℂ_[p] b := AlgHom.commutes _ b
        rw [← h1]
        change ((theta (algebraMap ℤ_[p] (Ainf (p := p)) b) : OC (p := p)) : ℂ_[p]) = _
        rw [hz]
        push_cast
        rfl
      have hnb : ‖(b : ℚ_[p])‖ = ‖algebraMap ℤ_[p] ℂ_[p] b‖ :=
        (norm_algebraMap' ℂ_[p] (b : ℚ_[p])).symm
      have hnp : ‖(p : ℚ_[p])‖ = ‖(p : ℂ_[p])‖ := by
        simpa using (norm_algebraMap' ℂ_[p] (p : ℚ_[p])).symm
      rw [hnb, hnp, hval, norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (mem_valRingCp.mp z.2)
    have : Fact p.Prime := ⟨hp.out⟩
    have hmem_span := (PadicInt.norm_le_pow_iff_mem_span_pow b 1).mp
      (by simpa [Padic.norm_p] using hnorm)
    simpa [pow_one, Ideal.mem_span_singleton] using hmem_span
  rcases hp_dvd_b with ⟨b', rfl⟩
  refine ⟨b', ?_⟩
  have hcancel : (p : Amax (p := p)) * (algebraMap ℤ_[p] Amax b' - c) = 0 := by
    have h1 : algebraMap Ainf Amax (algebraMap ℤ_[p] Ainf ((p : ℤ_[p]) * b')) =
        (p : Amax (p := p)) * algebraMap ℤ_[p] Amax b' := by
      rw [← IsScalarTower.algebraMap_apply ℤ_[p] Ainf Amax, map_mul, map_natCast]
    rw [h1] at ha_amax
    linear_combination ha_amax
  exact sub_eq_zero.mp ((mem_nonZeroDivisors_iff_left.mp (Amax.p_mem_nonZeroDivisors (p := p)))
    (algebraMap ℤ_[p] Amax b' - c) hcancel)

/-! ### 1-step `A_inf + pdFilAlg p` approximation and exactness of `φ - 1` -/

private def Acris.preEnvToAcris' :
    preEnvelope ({xi (p := p)} : Set Ainf) →+* Acris (p := p) where
  toFun := AdicCompletion.of (Ideal.span {(p : preEnvelope ({xi (p := p)} : Set Ainf))})
    (preEnvelope ({xi (p := p)} : Set Ainf))
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

private lemma Acris.exists_oneStep_approx (x : Acris (p := p)) :
    ∃ (a : Ainf (p := p)) (y w : Acris (p := p)),
      y ∈ Acris.pdFilAlg p ∧ x = Acris.ofAinf a + y + (p : Acris (p := p)) * w := by
  obtain ⟨z, w, hw⟩ := Adic.exists_approx
    (R := preEnvelope ({xi (p := p)} : Set Ainf))
    (π := (p : preEnvelope ({xi (p := p)} : Set Ainf))) x 1
  have hz_decomp : ∃ (a : Ainf (p := p)) (y : Acris (p := p)),
      y ∈ Acris.pdFilAlg p ∧ Acris.preEnvToAcris' z = Acris.ofAinf a + y := by
    let P := preEnvelope ({xi (p := p)} : Set Ainf)
    let toAcris : P →+* Acris (p := p) := Acris.preEnvToAcris'
    have hcomp : ∀ r : Ainf (p := p), toAcris (algebraMap Ainf P r) = Acris.ofAinf r := fun _ => rfl
    refine Algebra.adjoin_induction (p := fun u hu =>
      ∃ (a : Ainf (p := p)) (y : Acris (p := p)),
        y ∈ Acris.pdFilAlg p ∧ toAcris ⟨u, hu⟩ = Acris.ofAinf a + y) ?_ ?_ ?_ ?_ z.2
    · rintro _ ⟨_, rfl, k, rfl⟩
      have hfac : (k ! : Acris (p := p)) *
          toAcris ⟨(xi (p := p) ^ k) ⊗ₜ[ℤ] (k ! : ℚ)⁻¹,
            Algebra.subset_adjoin ⟨xi (p := p), rfl, k, rfl⟩⟩ =
          (Acris.ofAinf (xi (p := p))) ^ k := by
        have hpre : (k ! : P) *
            ⟨(xi (p := p) ^ k) ⊗ₜ[ℤ] (k ! : ℚ)⁻¹,
              Algebra.subset_adjoin ⟨xi (p := p), rfl, k, rfl⟩⟩ =
            algebraMap Ainf P (xi (p := p) ^ k) := by
          ext
          simp [Algebra.TensorProduct.natCast_def', Nat.factorial_ne_zero]
        have hmap := congrArg toAcris hpre
        rw [← hcomp (xi (p := p))]
        simpa [RingHom.map_mul, map_natCast, RingHom.map_pow] using hmap
      have hpd_eq := Acris.pd_unique Acris.ofAinf_xi_mem_pdIdeal hfac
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
      exact ⟨r, 0, Submodule.zero_mem _, by rw [add_zero]; exact hcomp r⟩
    · rintro u v hu hv ⟨a₁, y₁, hy₁, h₁⟩ ⟨a₂, y₂, hy₂, h₂⟩
      refine ⟨a₁ + a₂, y₁ + y₂, Submodule.add_mem _ hy₁ hy₂, ?_⟩
      change toAcris (⟨u, hu⟩ + ⟨v, hv⟩) = Acris.ofAinf (a₁ + a₂) + (y₁ + y₂)
      rw [RingHom.map_add, h₁, h₂, map_add]
      ring
    · rintro u v hu hv ⟨a₁, y₁, hy₁, h₁⟩ ⟨a₂, y₂, hy₂, h₂⟩
      refine ⟨a₁ * a₂, Acris.ofAinf a₁ * y₂ + y₁ * Acris.ofAinf a₂ + y₁ * y₂,
        Submodule.add_mem _
          (Submodule.add_mem _ (Ideal.mul_mem_left _ _ hy₂) (Ideal.mul_mem_right _ _ hy₁))
          (Ideal.mul_mem_right _ _ hy₁), ?_⟩
      change toAcris (⟨u, hu⟩ * ⟨v, hv⟩) = _
      rw [RingHom.map_mul, h₁, h₂, map_mul]
      ring
  obtain ⟨a, y, hy, hz⟩ := hz_decomp
  have hw1 : x - Acris.preEnvToAcris' z = (p : Acris (p := p)) * w := by
    have h1 : x - AdicCompletion.of (Ideal.span {(p : preEnvelope ({xi (p := p)} : Set Ainf))})
        (preEnvelope ({xi (p := p)} : Set Ainf)) z =
        (p : Acris (p := p)) ^ 1 * w := hw
    rw [pow_one] at h1
    exact h1
  exact ⟨a, y, w, hy, by linear_combination hw1 + hz⟩

/-- Surjectivity of `φ - 1 : A_cris → A_cris`, proved by lifting the Artin–Schreier–Witt
surjectivity on `A_inf` (`Witt.artin_schreier_witt`) via `p`-adic successive approximation. -/
theorem Acris.exists_frob_sub_self_eq (x : Acris (p := p)) :
    ∃ y : Acris (p := p), Acris.frob y - y = x := by
  have hcomp : IsAdicComplete (Ideal.span {(p : Acris (p := p))}) (Acris (p := p)) :=
    (AcrisObj (p := p)).property.complete
  have hcompZ : IsAdicComplete (Ideal.span {(p : ℤ)}) (Acris (p := p)) :=
    isAdicComplete_over_base (S := ℤ) hcomp
  let f : Acris (p := p) →+ Acris (p := p) :=
    (Acris.frob (p := p)).toRingHom.toAddMonoidHom - AddMonoidHom.id (Acris (p := p))
  have h_step : ∀ v : Acris (p := p), ∃ n y : Acris (p := p), v = f n + (p : ℤ) • y := by
    intro v
    obtain ⟨a, y, w, hy, hv⟩ := Acris.exists_oneStep_approx v
    have hy_pd1 : y ∈ Acris.pdFil (p := p) 1 := by
      have hy_pdp : y ∈ Acris.pdFil (p := p) p := by
        rw [Acris.pdFil, Ideal.mem_iInf]
        intro m
        exact Ideal.mem_sup_left hy
      exact Acris.pdFil_antitone hp.out.pos hy_pdp
    obtain ⟨z, hz⟩ : (p : Acris (p := p)) ∣ Acris.frob y := by
      simpa [pow_one] using Acris.p_pow_dvd_frob_of_mem_pdFil (r := 1)
        (by have := hp.out.two_le; omega) hy_pd1
    have : IsAbsIntegrallyClosed (OFlat (p := p)) := OFlat.isAbsIntegrallyClosed
    obtain ⟨b, hb⟩ : ∃ b : Ainf (p := p), frobEnd b - b = a := by
      simpa only [frobEnd_eq_frobenius, one_mul] using Witt.artin_schreier_witt (1 : Ainf (p := p)) a
    refine ⟨Acris.ofAinf b - y, z + w, ?_⟩
    change v = (Acris.frob (Acris.ofAinf b - y) - (Acris.ofAinf b - y)) + (p : ℤ) • (z + w)
    have hfb : Acris.frob (Acris.ofAinf b - y) =
        Acris.ofAinf (frobEnd b) - Acris.frob y := by
      rw [Acris.frob_sub, Acris.frob, Acris.act_ofAinf]
      rfl
    have hba : Acris.ofAinf (frobEnd b) - Acris.ofAinf b = Acris.ofAinf a := by
      rw [← map_sub, hb]
    rw [hfb, hz, zsmul_eq_mul, Int.cast_natCast]
    linear_combination hv - hba
  simpa [f] using mem_range_of_approx f (map_zsmul f p) id h_step x

/-- Kernel of `φ - 1` on `A_cris`: every `φ`-invariant element of `A_cris` lies in `ℤ_[p]`. -/
theorem Acris.exists_algebraMap_eq_of_frob_eq (x : Acris (p := p)) (hx : Acris.frob x = x) :
    ∃ b : ℤ_[p], algebraMap ℤ_[p] (Acris (p := p)) b = x := by
  have hmax : frobEnd (Acris.toAmax x) = Acris.toAmax x := by
    rw [← Acris.toAmax_frob, hx]
  obtain ⟨b, hb⟩ := Amax.exists_algebraMap_eq_of_frobEnd_eq (Acris.toAmax x) hmax
  refine ⟨b, ?_⟩
  set y : Acris (p := p) := x - algebraMap ℤ_[p] (Acris (p := p)) b
  have hy_frob : Acris.frob y = y := by
    change Acris.frob (x - algebraMap ℤ_[p] (Acris (p := p)) b) = _
    rw [Acris.frob_sub, hx, AlgHom.commutes]
  have hy_amax : Acris.toAmax y = 0 := by
    change Acris.toAmax (x - algebraMap ℤ_[p] (Acris (p := p)) b) = 0
    rw [Acris.toAmax_sub, AlgHom.commutes, hb, sub_self]
  have hp_dvd_of_toAmax_zero : ∀ z : Acris (p := p), Acris.toAmax z = 0 →
      (p : Acris (p := p)) ∣ Acris.frob z := by
    intro z hz
    obtain ⟨a, u, w, hu, hz_eq⟩ := Acris.exists_oneStep_approx z
    have hp_dvd_toAmax_u : (p : Amax (p := p)) ∣ Acris.toAmax u := by
      have hle : Acris.pdFilAlg (p := p) p ≤
          (Ideal.span {(p : Amax (p := p))}).comap (Acris.toAmax (p := p)).toRingHom := by
        rw [Acris.pdFilAlg, Ideal.span_le]
        rintro _ ⟨k, hk, rfl⟩
        rw [SetLike.mem_coe, Ideal.mem_comap, Ideal.mem_span_singleton]
        set g := Acris.toAmax (Acris.pd k (Acris.ofAinf (xi (p := p))) Acris.ofAinf_xi_mem_pdIdeal)
        have hfac : (k ! : Amax (p := p)) * g = (p : Amax (p := p)) ^ k * Amax.xiDivP ^ k := by
          have h1 := congrArg (Acris.toAmax (p := p))
            (Acris.factorial_mul_pd k (Acris.ofAinf (xi (p := p))) Acris.ofAinf_xi_mem_pdIdeal)
          have hxi : algebraMap Ainf Amax (xi (p := p)) = (p : Amax) * Amax.xiDivP :=
            (p_mul_X (p := p)).symm
          simpa [map_mul, map_natCast, map_pow, Acris.toAmax_ofAinf', hxi, mul_pow] using h1
        set v := padicValNat p k !
        set m := k ! / p ^ v
        have hv_eq : (k !).factorization p = v := Nat.factorization_def k ! hp.out
        have hsplit : p ^ v * m = k ! := by
          simpa [v, m, hv_eq] using Nat.ordProj_mul_ordCompl_eq_self k ! p
        have hcop : Nat.Coprime p m := by
          simpa [v, m, hv_eq] using Nat.coprime_ordCompl hp.out (Nat.factorial_ne_zero k)
        have hunit : IsUnit (m : Amax (p := p)) := by
          obtain ⟨r, s, hrs⟩ := hcop.cast (R := Amax (p := p))
          have h_u : IsUnit ((p : Amax (p := p)) * (-r) + 1) :=
            Ideal.mem_jacobson_bot.mp
              ((AmaxObj (p := p)).property.complete.le_jacobson_bot _ (Ideal.subset_span rfl)) (-r)
          refine isUnit_of_dvd_unit ⟨s, ?_⟩ h_u
          have : (r : Amax (p := p)) * p + s * (m : Amax (p := p)) = 1 := by
            simpa [mul_comm] using hrs
          linear_combination -this
        have hv_lt : v + 1 ≤ k :=
          padicValNat_factorial_add_le (r := 1) (by have := hp.out.two_le; omega)
            (le_trans hp.out.pos hk)
        have hpow : (p : Amax (p := p)) ^ k =
            (p : Amax (p := p)) ^ v * ((p : Amax (p := p)) * (p : Amax (p := p)) ^ (k - (v + 1))) := by
          rw [← _root_.pow_succ', ← pow_add]
          congr 1
          omega
        have h2 : (p : Amax (p := p)) ^ v *
            ((m : Amax (p := p)) * g -
              (p : Amax (p := p)) * ((p : Amax (p := p)) ^ (k - (v + 1)) * Amax.xiDivP ^ k)) = 0 := by
          calc (p : Amax (p := p)) ^ v *
                ((m : Amax (p := p)) * g -
                  (p : Amax (p := p)) * ((p : Amax (p := p)) ^ (k - (v + 1)) * Amax.xiDivP ^ k))
              = ((p ^ v * m : ℕ) : Amax (p := p)) * g -
                  (p : Amax (p := p)) ^ v *
                    ((p : Amax (p := p)) * (p : Amax (p := p)) ^ (k - (v + 1))) * Amax.xiDivP ^ k := by
                    push_cast; ring
            _ = (k ! : Amax (p := p)) * g - (p : Amax (p := p)) ^ k * Amax.xiDivP ^ k := by
                    rw [hsplit, ← hpow]
            _ = 0 := sub_eq_zero.mpr hfac
        have h3 : (m : Amax (p := p)) * g =
            (p : Amax (p := p)) * ((p : Amax (p := p)) ^ (k - (v + 1)) * Amax.xiDivP ^ k) :=
          sub_eq_zero.mp ((mem_nonZeroDivisors_iff_left.mp
            (Submonoid.pow_mem _ (Amax.p_mem_nonZeroDivisors (p := p)) v)) _ h2)
        rcases hunit.exists_left_inv with ⟨minv, hminv⟩
        refine ⟨minv * ((p : Amax (p := p)) ^ (k - (v + 1)) * Amax.xiDivP ^ k), ?_⟩
        have h4 := congrArg (minv * ·) h3
        rw [← mul_assoc, hminv, one_mul] at h4
        change g = _
        rw [h4]
        ring
      exact Ideal.mem_span_singleton.mp (hle hu)
    have hp_dvd_a : (p : Amax (p := p)) ∣ algebraMap Ainf Amax a := by
      have h1 : algebraMap Ainf Amax a + Acris.toAmax u + (p : Amax (p := p)) * Acris.toAmax w = 0 := by
        have := congrArg (Acris.toAmax (p := p)) hz_eq
        rw [hz, Acris.toAmax_add, Acris.toAmax_add, Acris.toAmax_ofAinf',
          Acris.toAmax_mul, map_natCast] at this
        exact this.symm
      rcases hp_dvd_toAmax_u with ⟨u', hu'⟩
      refine ⟨-(u' + Acris.toAmax w), ?_⟩
      linear_combination h1 - hu'
    have ha_mem : a ∈ Ideal.span {(p : Ainf (p := p)), xi (p := p)} := by
      simpa using Amax.mem_span_pow_of_p_pow_dvd (m := 1) (by simpa [pow_one] using hp_dvd_a)
    rcases Ideal.mem_span_pair.mp ha_mem with ⟨r, s, hrs⟩
    have hz_eq' : z = Acris.ofAinf s * Acris.ofAinf (xi (p := p)) + u +
        (p : Acris (p := p)) * (Acris.ofAinf r + w) := by
      have ha_eq : Acris.ofAinf a =
          Acris.ofAinf r * (p : Acris (p := p)) + Acris.ofAinf s * Acris.ofAinf (xi (p := p)) := by
        rw [← hrs, map_add, map_mul, map_mul, map_natCast]
      linear_combination hz_eq + ha_eq
    have hu_pd1 : u ∈ Acris.pdFil (p := p) 1 := by
      have hu_pdp : u ∈ Acris.pdFil (p := p) p := by
        rw [Acris.pdFil, Ideal.mem_iInf]
        intro m
        exact Ideal.mem_sup_left hu
      exact Acris.pdFil_antitone hp.out.pos hu_pdp
    have hp_dvd_u : (p : Acris (p := p)) ∣ Acris.frob u := by
      simpa [pow_one] using Acris.p_pow_dvd_frob_of_mem_pdFil (r := 1)
        (by have := hp.out.two_le; omega) hu_pd1
    rw [hz_eq', Acris.frob_add, Acris.frob_add, Acris.frob_mul, Acris.frob_mul, map_natCast]
    exact dvd_add
      (dvd_add (dvd_mul_of_dvd_right (Acris.p_dvd_frob_ofAinf_xi (p := p)) _) hp_dvd_u)
      (dvd_mul_right _ _)
  have hpow_dvd : ∀ m : ℕ, ∀ z : Acris (p := p),
      Acris.frob z = z → Acris.toAmax z = 0 → (p : Acris (p := p)) ^ m ∣ z := by
    intro m
    induction m with
    | zero => intro _ _ _; simp
    | succ m ih =>
      intro z hzf hza
      have hp_dvd : (p : Acris (p := p)) ∣ z := by
        rw [← hzf]
        exact hp_dvd_of_toAmax_zero z hza
      rcases hp_dvd with ⟨z', rfl⟩
      have hz'f : Acris.frob z' = z' := by
        apply Acris.p_regular (p := p)
        change (p : Acris (p := p)) * Acris.frob z' = (p : Acris (p := p)) * z'
        have h1 : (p : Acris (p := p)) * Acris.frob z' = Acris.frob ((p : Acris (p := p)) * z') := by
          rw [Acris.frob_mul, map_natCast]
        rw [h1, hzf]
      have hz'a : Acris.toAmax z' = 0 := by
        have h1 : (p : Amax (p := p)) * Acris.toAmax z' = 0 := by
          have h2 : (p : Amax (p := p)) * Acris.toAmax z' =
              Acris.toAmax ((p : Acris (p := p)) * z') := by
            rw [Acris.toAmax_mul, map_natCast]
          rw [h2, hza]
        exact (mem_nonZeroDivisors_iff_left.mp (Amax.p_mem_nonZeroDivisors (p := p))) _ h1
      rcases ih z' hz'f hz'a with ⟨w, hw⟩
      exact ⟨w, by rw [hw, _root_.pow_succ', mul_assoc]⟩
  have hy0 : y = 0 := by
    refine IsHausdorff.haus' (I := Ideal.span {(p : Acris (p := p))})
      (self := (AcrisObj (p := p)).property.complete.toIsHausdorff) y fun m => ?_
    rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton]
    exact hpow_dvd m y hy_frob hy_amax
  exact (sub_eq_zero.mp hy0).symm

/-! ### Fundamental exact sequence on `A_cris / p^n` (weight `r = 0`) -/

/-- Frobenius endomorphism on `A_cris / p^n`. -/
def AcrisMod.frob (n : ℕ) : AcrisMod (p := p) n →ₐ[ℤ_[p]] AcrisMod (p := p) n :=
  Ideal.Quotient.liftₐ (Ideal.span {(p : Acris (p := p)) ^ n})
    ((AcrisMod.mk n).comp (Acris.frob (p := p))) (by
      intro a ha
      rw [Ideal.mem_span_singleton] at ha
      rcases ha with ⟨c, rfl⟩
      rw [AlgHom.comp_apply, AcrisMod.mk, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
      rw [Acris.frob_mul, map_pow, map_natCast]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl))

lemma AcrisMod.frob_mk (n : ℕ) (a : Acris (p := p)) :
    AcrisMod.frob n (AcrisMod.mk n a) = AcrisMod.mk n (Acris.frob a) := rfl

/-- Surjectivity of `φ - 1 : A_cris / p^n → A_cris / p^n`. -/
theorem AcrisMod.frob_sub_id_surjective (n : ℕ) :
    Function.Surjective (fun y : AcrisMod (p := p) n => AcrisMod.frob n y - y) := by
  intro y
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨z, hz⟩ := Acris.exists_frob_sub_self_eq (p := p) x
  refine ⟨AcrisMod.mk n z, ?_⟩
  change AcrisMod.mk n (Acris.frob z) - AcrisMod.mk n z = AcrisMod.mk n x
  rw [← AcrisMod.mk_sub, hz]

/-- Kernel of `φ - 1 : A_cris / p^n → A_cris / p^n`: every `φ`-invariant element of
`A_cris / p^n` lies in the image of `ℤ_[p]`. -/
theorem AcrisMod.ker_frob_sub_id (n : ℕ) (y : AcrisMod (p := p) n) :
    AcrisMod.frob n y = y ↔ ∃ b : ℤ_[p], algebraMap ℤ_[p] (AcrisMod (p := p) n) b = y := by
  constructor
  · intro hy
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hzero : AcrisMod.mk n (Acris.frob x - x) = 0 := by
      rw [AcrisMod.mk_sub]
      exact sub_eq_zero.mpr hy
    rcases Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hzero) with ⟨z, hz⟩
    obtain ⟨w, hw⟩ := Acris.exists_frob_sub_self_eq (p := p) z
    have hfix : Acris.frob (x - (p : Acris (p := p)) ^ n * w) =
        x - (p : Acris (p := p)) ^ n * w := by
      have h1 : Acris.frob (x - (p : Acris (p := p)) ^ n * w) -
          (x - (p : Acris (p := p)) ^ n * w) = 0 := by
        rw [Acris.frob_sub, Acris.frob_mul, map_pow, map_natCast]
        linear_combination hz - (p : Acris (p := p)) ^ n * hw
      exact sub_eq_zero.mp h1
    obtain ⟨b, hb⟩ := Acris.exists_algebraMap_eq_of_frob_eq _ hfix
    refine ⟨b, ?_⟩
    have hmk_b : algebraMap ℤ_[p] (AcrisMod (p := p) n) b =
        AcrisMod.mk n (algebraMap ℤ_[p] (Acris (p := p)) b) :=
      (AlgHom.commutes (AcrisMod.mk (p := p) n) b).symm
    rw [hmk_b, hb, AcrisMod.mk_sub, AcrisMod.mk_mul]
    have hp0 : AcrisMod.mk n ((p : Acris (p := p)) ^ n) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    rw [hp0, zero_mul, sub_zero]
    rfl
  · rintro ⟨b, rfl⟩
    exact AlgHom.commutes (AcrisMod.frob (p := p) n) b

/-- Injectivity of `ℤ_[p] / p^n → A_cris / p^n`: an element `b ∈ ℤ_[p]` maps to `0` in
`A_cris / p^n` if and only if `p^n ∣ b` in `ℤ_[p]`. -/
theorem AcrisMod.algebraMap_eq_zero_iff (n : ℕ) (b : ℤ_[p]) :
    algebraMap ℤ_[p] (AcrisMod (p := p) n) b = 0 ↔ (p : ℤ_[p]) ^ n ∣ b := by
  constructor
  · intro hb
    have hmk : AcrisMod.mk n (algebraMap ℤ_[p] (Acris (p := p)) b) = 0 := by
      rwa [AlgHom.commutes]
    rcases Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hmk) with ⟨w, hw⟩
    have hamax : algebraMap ℤ_[p] (Amax (p := p)) b =
        (p : Amax (p := p)) ^ n * Acris.toAmax w := by
      have := congrArg (Acris.toAmax (p := p)) hw
      rw [AlgHom.commutes, Acris.toAmax_mul, map_pow, map_natCast] at this
      exact this
    have hval : (algebraMap ℤ_[p] ℂ_[p] b : ℂ_[p]) =
        (p : ℂ_[p]) ^ n * ((thetaAmax (Acris.toAmax w) : OC (p := p)) : ℂ_[p]) := by
      have h1 : OC.toPadicIntAlgHom (thetaAmax (p := p)) (algebraMap ℤ_[p] (Amax (p := p)) b) =
          algebraMap ℤ_[p] ℂ_[p] b := AlgHom.commutes _ b
      rw [← h1]
      change ((thetaAmax (algebraMap ℤ_[p] (Amax (p := p)) b) : OC (p := p)) : ℂ_[p]) = _
      rw [hamax, map_mul, map_pow, map_natCast]
      push_cast
      rfl
    have hnorm : ‖(b : ℚ_[p])‖ ≤ ‖(p : ℚ_[p])‖ ^ n := by
      have hnb : ‖(b : ℚ_[p])‖ = ‖algebraMap ℤ_[p] ℂ_[p] b‖ :=
        (norm_algebraMap' ℂ_[p] (b : ℚ_[p])).symm
      have hnp : ‖(p : ℚ_[p])‖ = ‖(p : ℂ_[p])‖ := by
        simpa using (norm_algebraMap' ℂ_[p] (p : ℚ_[p])).symm
      rw [hnb, hnp, hval, norm_mul, norm_pow]
      exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) n)
        (mem_valRingCp.mp (thetaAmax (Acris.toAmax w)).2)
    have : Fact p.Prime := ⟨hp.out⟩
    have hmem := (PadicInt.norm_le_pow_iff_mem_span_pow b n).mp
      (by simpa [Padic.norm_p] using hnorm)
    simpa [Ideal.span_singleton_pow, Ideal.mem_span_singleton] using hmem
  · rintro ⟨c, rfl⟩
    rw [map_mul, map_pow, map_natCast]
    have hp0 : (p : AcrisMod (p := p) n) ^ n = 0 := by
      change AcrisMod.mk n ((p : Acris (p := p)) ^ n) = 0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    rw [hp0, zero_mul]

end New.Congruences.FontaineLaffaille
