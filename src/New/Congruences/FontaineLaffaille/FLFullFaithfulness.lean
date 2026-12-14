/-
Copyright (c) 2026 Park Junhu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Park Junhu
-/
import New.Congruences.FontaineLaffaille.StrictnessPn
import New.Congruences.FontaineLaffaille.TcrisExactness
import New.Congruences.FontaineLaffaille.AcrisSaturation
import New.Congruences.FontaineLaffaille.AcrisFundamentalSeq
import New.Congruences.FontaineLaffaille.AcrisHigherFundSeq
import New.Congruences.FontaineLaffaille.FLPullback
import New.Congruences.FontaineLaffaille.O5ChartFreeFixedRatios
import Lib.ClassField.Places.TameInertia

/-!
# Full Faithfulness of the Fontaine–Laffaille Functor `T_cris^*(-, A_cris / p^n)` (Theorem 6.1)

Formalizes Fontaine–Laffaille (1982), Theorem 6.1 on the contravariant crystalline realization
functor `T_cris^*(-, A_cris / p^n)` on finite-length `p^n`-torsion Fontaine–Laffaille modules
in the weight range `[0, p - 2]`:

1. **Primitive Fontaine period `Acris.tPrim` & rank-1 nonvanishing/order:**
   Since `Acris.tPeriod` (matching `New.Period.tPeriodAmax`) satisfies `Associated (ofAinf mu * p) tPeriod`,
   we extract the primitive Fontaine period `Acris.tPrim = Acris.tPeriod / p ∈ Acris.pdFil 1`
   satisfying `Associated (ofAinf mu) tPrim`, `φ(tPrim) = p · tPrim`, `φ_r(tPrim^r) = tPrim^r`,
   `g • tPrim^r = χ_cyc(g)^r • tPrim^r`, and prove that `¬ (p ∣ tPrim^r)` in `A_cris` for
   `0 ≤ r < p - 1`, hence the `ℤ_[p]`-annihilator of `AcrisMod.mk n (tPrim^r)` in `A_cris / p^n`
   is `(p^n)`.
2. **Weight-`r` fundamental exact sequence kernel:**
   Proves `ker(φ_r - 1 : Fil^r (A_cris / p^n) → A_cris / p^n) = (ℤ_[p] / p^n) · tPrim^r`
   for every `0 ≤ r < p - 1` and `n : ℕ`.
3. **Torsion rank-1 FL modules & short-exactness on torsion dévissage:**
   Constructs `FLModule.rankOneMod m r hr` (carrier `ℤ_[p] / (p^m)`) and proves short-exactness
   of `T_cris^*(-, A_cris / p^n)` on strict short exact sequences of `p^n`-torsion FL modules
   admitting a torsion rank-1 dévissage.
4. **Faithfulness on morphisms (`TcrisHom.map_injective_of_pn_torsion`):**
   Using `FLModule.Hom.isStrict_of_pn_torsion`, short-exactness, and rank-1 nonvanishing,
   proves that `u ↦ TcrisHom.map (AcrisModPeriodTarget n) u` is injective.
5. **Cyclotomic character separation & rank-1 fullness:**
   Using `New.Selmer.exists_inertia_cyclotomicGp_eq`, proves that for `0 ≤ r, s < p - 1` with
   `r ≠ s`, every `Gp p`-equivariant `ℤ_[p]`-linear map `ℤ_[p]/p^{m₂}(s) → ℤ_[p]/p^{m₁}(r)` is `0`,
   and proves full faithfulness on all rank-1 torsion FL modules.
6. **Higher-rank fullness via pullback & dévissage:**
   Reduces fullness on general finite-length `p^n`-torsion FL modules with dévissage to `Ext^1`
   injectivity via `FLModule.pullback`, and proves `Ext^1` vanishing for `s < r`.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 80000

namespace New.Congruences.FontaineLaffaille

open New New.Period New.Variety Ideal Submodule Nat

variable {p : ℕ} [hp : ThePrime p]

/-! ### Section 1: Primitive Fontaine Period `Acris.tPrim` & Annihilator `(p^n)` -/

section PrimitivePeriod

/-- The primitive Fontaine period `t₀ = t / p ∈ A_cris` satisfying `p * tPrim = Acris.tPeriod`
and `Associated (Acris.ofAinf mu) Acris.tPrim`. -/
def Acris.tPrim : Acris (p := p) :=
  Acris.ofAinf (mu (p := p)) * (Acris.associated_mu_mul_p_tPeriod (p := p)).choose.val

lemma Acris.p_mul_tPrim :
    (p : Acris (p := p)) * Acris.tPrim (p := p) = Acris.tPeriod (p := p) := by
  have hu := (Acris.associated_mu_mul_p_tPeriod (p := p)).choose_spec
  exact (by ring : (p : Acris (p := p)) *
      (Acris.ofAinf (mu (p := p)) * (Acris.associated_mu_mul_p_tPeriod (p := p)).choose.val) =
      Acris.ofAinf (mu (p := p)) * (p : Acris (p := p)) *
        (Acris.associated_mu_mul_p_tPeriod (p := p)).choose.val).trans hu

lemma Acris.associated_mu_tPrim :
    Associated (Acris.ofAinf (mu (p := p))) (Acris.tPrim (p := p)) :=
  ⟨(Acris.associated_mu_mul_p_tPeriod (p := p)).choose, rfl⟩

lemma Acris.frob_tPrim :
    Acris.frob (Acris.tPrim (p := p)) = (p : Acris (p := p)) * Acris.tPrim (p := p) := by
  apply Acris.p_regular (p := p)
  change (p : Acris (p := p)) * Acris.frob (Acris.tPrim (p := p)) =
    (p : Acris (p := p)) * ((p : Acris (p := p)) * Acris.tPrim (p := p))
  have h1 : (p : Acris (p := p)) * Acris.frob (Acris.tPrim (p := p)) =
      Acris.frob ((p : Acris (p := p)) * Acris.tPrim (p := p)) := by
    rw [map_mul, map_natCast]
  rw [h1, Acris.p_mul_tPrim, Acris.frob_tPeriod]

lemma Acris.galAct_tPrim (g : Gp p) :
    Acris.galAct g (Acris.tPrim (p := p)) = (cyclotomicGp g : ℤ_[p]) • Acris.tPrim (p := p) := by
  apply Acris.p_regular (p := p)
  change (p : Acris (p := p)) * Acris.galAct g (Acris.tPrim (p := p)) =
    (p : Acris (p := p)) * ((cyclotomicGp g : ℤ_[p]) • Acris.tPrim (p := p))
  have h1 : (p : Acris (p := p)) * Acris.galAct g (Acris.tPrim (p := p)) =
      Acris.galAct g ((p : Acris (p := p)) * Acris.tPrim (p := p)) := by
    rw [map_mul, map_natCast]
  rw [h1, Acris.p_mul_tPrim, Acris.galAct_tPeriod, ← Acris.p_mul_tPrim, mul_smul_comm]

lemma Acris.ofAinf_mu_pow_mem_pdFil (r : ℕ) :
    Acris.ofAinf (mu (p := p)) ^ r ∈ Acris.pdFil (p := p) r := by
  rw [Acris.pdFil, Ideal.mem_iInf]
  intro m
  refine Ideal.mem_sup_left ?_
  have hfac := Acris.factorial_mul_pd r (Acris.ofAinf (xi (p := p))) Acris.ofAinf_xi_mem_pdIdeal
  have hpow : Acris.ofAinf (mu (p := p)) ^ r =
      ((r ! : Acris (p := p)) * Acris.ofAinf (tau (p := p)) ^ r) *
        Acris.pd r (Acris.ofAinf (xi (p := p))) Acris.ofAinf_xi_mem_pdIdeal := by
    calc Acris.ofAinf (mu (p := p)) ^ r
        = (Acris.ofAinf (xi (p := p)) * Acris.ofAinf (tau (p := p))) ^ r := by
            rw [← map_mul, xi_mul_tau]
      _ = Acris.ofAinf (xi (p := p)) ^ r * Acris.ofAinf (tau (p := p)) ^ r := mul_pow _ _ _
      _ = ((r ! : Acris (p := p)) *
            Acris.pd r (Acris.ofAinf (xi (p := p))) Acris.ofAinf_xi_mem_pdIdeal) *
            Acris.ofAinf (tau (p := p)) ^ r := by rw [hfac]
      _ = _ := by ring
  rw [hpow]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨r, le_rfl, rfl⟩)

lemma Acris.tPrim_pow_mem_pdFil (r : ℕ) :
    Acris.tPrim (p := p) ^ r ∈ Acris.pdFil (p := p) r := by
  obtain ⟨u, hu⟩ := Acris.associated_mu_tPrim (p := p)
  rw [← hu, mul_pow]
  exact Ideal.mul_mem_right _ _ (Acris.ofAinf_mu_pow_mem_pdFil r)

lemma Acris.divFrob_tPrim_pow (r : ℕ) (hr : r ≤ p - 1) :
    Acris.divFrob (p := p) r hr
      ⟨Acris.tPrim (p := p) ^ r, Acris.tPrim_pow_mem_pdFil r⟩ =
      Acris.tPrim (p := p) ^ r := by
  apply Acris.p_pow_regular (p := p) r
  change (p : Acris (p := p)) ^ r *
      Acris.divFrob r hr ⟨Acris.tPrim (p := p) ^ r, Acris.tPrim_pow_mem_pdFil r⟩ =
    (p : Acris (p := p)) ^ r * Acris.tPrim (p := p) ^ r
  rw [Acris.p_pow_mul_divFrob, map_pow, Acris.frob_tPrim, mul_pow]

lemma Acris.galAct_tPrim_pow (r : ℕ) (g : Gp p) :
    Acris.galAct g (Acris.tPrim (p := p) ^ r) =
      ((cyclotomicGp g : ℤ_[p]) ^ r) • Acris.tPrim (p := p) ^ r := by
  rw [map_pow, Acris.galAct_tPrim, smul_pow]

private lemma Acris.toAmax_add' (a b : Acris (p := p)) :
    Acris.toAmax (a + b) = Acris.toAmax a + Acris.toAmax b :=
  (Acris.toAmax (p := p)).map_add' a b

private lemma Acris.toAmax_sub' (a b : Acris (p := p)) :
    Acris.toAmax (a - b) = Acris.toAmax a - Acris.toAmax b :=
  RingHom.map_sub (Acris.toAmax (p := p)).toRingHom a b

private lemma Acris.toAmax_mul' (a b : Acris (p := p)) :
    Acris.toAmax (a * b) = Acris.toAmax a * Acris.toAmax b :=
  (Acris.toAmax (p := p)).map_mul' a b

private lemma Acris.toAmax_pow' (a : Acris (p := p)) (k : ℕ) :
    Acris.toAmax (a ^ k) = (Acris.toAmax a) ^ k :=
  RingHom.map_pow (Acris.toAmax (p := p)).toRingHom a k

/-- For `r ≤ p - 1`, every element `w ∈ Acris.pdFil r` maps under `Acris.toAmax` into the ideal
generated by `(p * Amax.xiDivP)^r = (algebraMap Ainf Amax xi)^r`. -/
lemma Acris.p_pow_mul_xiDivP_pow_dvd_toAmax_of_mem_pdFil {r : ℕ} (hr : r ≤ p - 1)
    {w : Acris (p := p)} (hw : w ∈ Acris.pdFil (p := p) r) :
    (p : Amax (p := p)) ^ r * Amax.xiDivP ^ r ∣ Acris.toAmax w := by
  -- Step 1: From `pdFil_le_fil`, `Amax.xiDivP ^ r ∣ toAmax w`.
  have hfil : (algebraMap Ainf BdRPlus (xi (p := p))) ^ r ∣
      algebraMap Amax BdRPlus (Acris.toAmax w) := by
    have h : (algebraMap Ainf BdRPlus (xi (p := p))) ^ r ∣ Acris.toBdRPlus w := by
      simpa [Acris.fil, Ideal.mem_comap, Ideal.mem_span_singleton] using Acris.pdFil_le_fil r hw
    exact h
  have hxi : Amax.xiDivP ^ r ∣ Acris.toAmax w :=
    (Amax.xiDivP_pow_dvd_iff r (Acris.toAmax w)).mp hfil
  rcases hxi with ⟨c, hc⟩
  -- Step 2: Every generator of `pdFilAlg r` maps into `((p : Amax)^r)` in `Amax`.
  have halg : Acris.pdFilAlg (p := p) r ≤
      (Ideal.span {(p : Amax (p := p)) ^ r}).comap (Acris.toAmax (p := p)).toRingHom := by
    rw [Acris.pdFilAlg, Ideal.span_le]
    rintro _ ⟨k, hk, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap, Ideal.mem_span_singleton]
    set g := Acris.toAmax (Acris.pd k (Acris.ofAinf (xi (p := p))) Acris.ofAinf_xi_mem_pdIdeal)
    have hfac : (k ! : Amax (p := p)) * g = (p : Amax (p := p)) ^ k * Amax.xiDivP ^ k := by
      have h1 := congrArg (Acris.toAmax (p := p))
        (Acris.factorial_mul_pd k (Acris.ofAinf (xi (p := p))) Acris.ofAinf_xi_mem_pdIdeal)
      have hxi_eq : algebraMap Ainf Amax (xi (p := p)) = (p : Amax) * Amax.xiDivP :=
        (p_mul_X (p := p)).symm
      simpa [map_mul, map_natCast, map_pow, Acris.toAmax_ofAinf, hxi_eq, mul_pow] using h1
    set v := padicValNat p k !
    set m := k ! / p ^ v
    have hv_eq : (k !).factorization p = v := Nat.factorization_def k ! hp.out
    have hsplit : p ^ v * m = k ! := by
      simpa [v, m, hv_eq] using Nat.ordProj_mul_ordCompl_eq_self k ! p
    have hcop : Nat.Coprime p m := by
      simpa [v, m, hv_eq] using Nat.coprime_ordCompl hp.out (Nat.factorial_ne_zero k)
    have hunit : IsUnit (m : Amax (p := p)) := by
      obtain ⟨a, b, hab⟩ := hcop.cast (R := Amax (p := p))
      have h_u : IsUnit ((p : Amax (p := p)) * (-a) + 1) :=
        Ideal.mem_jacobson_bot.mp
          ((AmaxObj (p := p)).property.complete.le_jacobson_bot _ (Ideal.subset_span rfl)) (-a)
      refine isUnit_of_dvd_unit ⟨b, ?_⟩ h_u
      have : (a : Amax (p := p)) * p + b * (m : Amax (p := p)) = 1 := by
        simpa [mul_comm] using hab
      linear_combination -this
    have hv_add : v + r ≤ k := padicValNat_factorial_add_le hr hk
    have hpow : (p : Amax (p := p)) ^ k =
        (p : Amax (p := p)) ^ v * ((p : Amax (p := p)) ^ r * (p : Amax (p := p)) ^ (k - (v + r))) := by
      rw [← pow_add, ← pow_add]
      congr 1
      omega
    have h2 : (p : Amax (p := p)) ^ v *
        ((m : Amax (p := p)) * g -
          (p : Amax (p := p)) ^ r * ((p : Amax (p := p)) ^ (k - (v + r)) * Amax.xiDivP ^ k)) = 0 := by
      calc (p : Amax (p := p)) ^ v *
            ((m : Amax (p := p)) * g -
              (p : Amax (p := p)) ^ r * ((p : Amax (p := p)) ^ (k - (v + r)) * Amax.xiDivP ^ k))
          = ((p ^ v * m : ℕ) : Amax (p := p)) * g -
              (p : Amax (p := p)) ^ v *
                ((p : Amax (p := p)) ^ r * (p : Amax (p := p)) ^ (k - (v + r))) * Amax.xiDivP ^ k := by
                push_cast; ring
        _ = (k ! : Amax (p := p)) * g - (p : Amax (p := p)) ^ k * Amax.xiDivP ^ k := by
                rw [hsplit, ← hpow]
        _ = 0 := sub_eq_zero.mpr hfac
    have h3 : (m : Amax (p := p)) * g =
        (p : Amax (p := p)) ^ r * ((p : Amax (p := p)) ^ (k - (v + r)) * Amax.xiDivP ^ k) :=
      sub_eq_zero.mp ((mem_nonZeroDivisors_iff_left.mp
        (Submonoid.pow_mem _ (Amax.p_mem_nonZeroDivisors (p := p)) v)) _ h2)
    rcases hunit.exists_left_inv with ⟨minv, hminv⟩
    refine ⟨minv * ((p : Amax (p := p)) ^ (k - (v + r)) * Amax.xiDivP ^ k), ?_⟩
    have h4 := congrArg (minv * ·) h3
    rw [← mul_assoc, hminv, one_mul] at h4
    change g = _
    rw [h4]
    ring
  -- Step 3: Decompose `w ∈ pdFilAlg r + p^r Acris` to get `p^r ∣ Amax.xiDivP^r * c`, hence `p^r ∣ c`.
  rw [Acris.pdFil, Ideal.mem_iInf] at hw
  rcases Submodule.mem_sup.mp (hw r) with ⟨a, ha, b, hb, rfl⟩
  rcases Ideal.mem_span_singleton.mp (halg ha) with ⟨u, hu⟩
  rcases Ideal.mem_span_singleton.mp hb with ⟨d, rfl⟩
  have hpr_dvd : (p : Amax (p := p)) ^ r ∣
      Polynomial.aeval Amax.xiDivP (Polynomial.X ^ r : Polynomial (Ainf (p := p))) * c := by
    have hsum : Acris.toAmax (a + (p : Acris (p := p)) ^ r * d) =
        (p : Amax (p := p)) ^ r * (u + Acris.toAmax d) := by
      have hu' : Acris.toAmax a = (p : Amax (p := p)) ^ r * u := hu
      rw [Acris.toAmax_add', Acris.toAmax_mul', Acris.toAmax_pow', map_natCast, hu']
      ring
    refine ⟨u + Acris.toAmax d, ?_⟩
    rw [map_pow, Polynomial.aeval_X, ← hc]
    exact hsum
  obtain ⟨c', hc'⟩ := Amax.p_pow_dvd_of_dvd_aeval_mul (Polynomial.monic_X_pow r) c r hpr_dvd
  refine ⟨c', ?_⟩
  rw [hc, hc']
  ring

/-- For `0 ≤ r < p - 1`, `p` does not divide `Acris.ofAinf (mu ^ r)` in `A_cris`. -/
lemma Acris.not_p_dvd_ofAinf_mu_pow {r : ℕ} (hr : r < p - 1) :
    ¬ ((p : Acris (p := p)) ∣ Acris.ofAinf (mu (p := p)) ^ r) := by
  rintro ⟨w, hw⟩
  have hw_pd : w ∈ Acris.pdFil (p := p) r :=
    Acris.pdFil_p_saturated (by omega) (hw ▸ Acris.ofAinf_mu_pow_mem_pdFil r)
  obtain ⟨c, hc⟩ := Acris.p_pow_mul_xiDivP_pow_dvd_toAmax_of_mem_pdFil (Nat.le_of_lt hr) hw_pd
  have htoAmax : (p : Amax (p := p)) ^ r * Amax.xiDivP ^ r *
      algebraMap Ainf Amax (tau (p := p) ^ r) =
      (p : Amax (p := p)) ^ r * Amax.xiDivP ^ r * ((p : Amax (p := p)) * c) := by
    have h1 := congrArg (Acris.toAmax (p := p)) hw
    have hxi_amax : algebraMap Ainf Amax (xi (p := p)) = (p : Amax (p := p)) * Amax.xiDivP :=
      (p_mul_X (p := p)).symm
    have hmu : Acris.toAmax (Acris.ofAinf (mu (p := p)) ^ r) =
        (p : Amax (p := p)) ^ r * Amax.xiDivP ^ r * algebraMap Ainf Amax (tau (p := p) ^ r) := by
      rw [Acris.toAmax_pow', Acris.toAmax_ofAinf, ← xi_mul_tau, map_mul, mul_pow, hxi_amax,
        mul_pow, map_pow]
    have hrhs : Acris.toAmax ((p : Acris (p := p)) * w) =
        (p : Amax (p := p)) * Acris.toAmax w := by
      rw [Acris.toAmax_mul', map_natCast]
    rw [hmu, hrhs, hc] at h1
    linear_combination h1
  -- Cancel `(p : Amax)^r * Amax.xiDivP^r` by embedding `Amax ↪ BPlus ↪ Bmax` (a domain).
  have htau_eq : algebraMap Ainf Amax (tau (p := p) ^ r) = (p : Amax (p := p)) * c := by
    apply injective_Amax_BPlus
    apply injective_BPlus_Bmax
    let fB : Amax (p := p) →+* Bmax (p := p) :=
      (algebraMap BPlus (Bmax (p := p))).comp (algebraMap Amax (BPlus (p := p)))
    have hbm : fB ((p : Amax (p := p)) ^ r * Amax.xiDivP ^ r) *
        fB (algebraMap Ainf Amax (tau (p := p) ^ r)) =
        fB ((p : Amax (p := p)) ^ r * Amax.xiDivP ^ r) * fB ((p : Amax (p := p)) * c) := by
      rw [← fB.map_mul, ← fB.map_mul, htoAmax]
    have hxi_ne : fB ((p : Amax (p := p)) ^ r * Amax.xiDivP ^ r) ≠ 0 := by
      have hxi_amax : algebraMap Ainf Amax (xi (p := p)) = (p : Amax (p := p)) * Amax.xiDivP :=
        (p_mul_X (p := p)).symm
      have hxi_eq : fB ((p : Amax (p := p)) ^ r * Amax.xiDivP ^ r) =
          (algebraMap Ainf (Bmax (p := p)) (xi (p := p))) ^ r := by
        rw [← mul_pow, ← hxi_amax, fB.map_pow]
        rfl
      rw [hxi_eq]
      have hxi_unit : IsUnit (algebraMap Ainf (Bmax (p := p)) (xi (p := p))) := by
        have := isUnit_smul_of_dvd_mu (m := (1 : FrobGal (p := p))) (Dvd.intro tau xi_mul_tau)
        simpa using this
      exact (hxi_unit.pow r).ne_zero
    exact mul_left_cancel₀ hxi_ne hbm
  -- Apply `thetaAmax : Amax → OC` and compare `p`-adic norms in `ℂ_[p]`.
  have htheta : (theta (tau (p := p))) ^ r = (p : OC (p := p)) * thetaAmax c := by
    have h1 := congrArg (thetaAmax (p := p)) htau_eq
    have hleft : thetaAmax (algebraMap Ainf Amax (tau (p := p) ^ r)) =
        (theta (tau (p := p))) ^ r := by
      rw [thetaAmax_algebraMap, map_pow]
    simpa [hleft, map_mul, map_natCast] using h1
  have hnorm_le : ‖((theta (tau (p := p)) : OC (p := p)) : ℂ_[p])‖ ^ r ≤ ‖(p : ℂ_[p])‖ := by
    have hval : (((theta (tau (p := p))) ^ r : OC (p := p)) : ℂ_[p]) =
        (p : ℂ_[p]) * ((thetaAmax c : OC (p := p)) : ℂ_[p]) := by
      rw [htheta]; push_cast; rfl
    have hpow : ‖((theta (tau (p := p)) : OC (p := p)) : ℂ_[p])‖ ^ r =
        ‖(((theta (tau (p := p))) ^ r : OC (p := p)) : ℂ_[p])‖ := by
      rw [← norm_pow]; push_cast; rfl
    rw [hpow, hval, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (mem_valRingCp.mp (thetaAmax c).2)
  have hprim : IsPrimitiveRoot ((epsRoot (p := p)).untilt : ℂ_[p]) (p ^ (0 + 1)) := by
    have h1 : IsPrimitiveRoot (epsRoot (p := p)).untilt p := by
      simpa [epsRoot, hp.out.ne_zero] using
        isPrimitiveRoot_untilt_epsPow (p := p) (Multiplicative.ofAdd (p : ℚ)⁻¹)
    simpa [pow_one] using h1.map_of_injective (f := algebraMap (OC (p := p)) ℂ_[p]) Subtype.val_injective
  have hnorm_pow : ‖((theta (tau (p := p)) : OC (p := p)) : ℂ_[p])‖ ^ (p - 1) = ‖(p : ℂ_[p])‖ := by
    have h1 := norm_zeta_sub_one_pow hprim
    have hphi : Nat.totient (p ^ (0 + 1)) = p - 1 := by
      rw [zero_add, pow_one, Nat.totient_prime hp.out]
    rw [hphi] at h1
    have htau_val : ((theta (tau (p := p)) : OC (p := p)) : ℂ_[p]) =
        ((epsRoot (p := p)).untilt : ℂ_[p]) - 1 := by
      simp [tau]
    rwa [htau_val]
  have hp_norm_lt : ‖(p : ℂ_[p])‖ < 1 := by
    have : Fact p.Prime := ⟨hp.out⟩
    have hnp : ‖(p : ℚ_[p])‖ = ‖(p : ℂ_[p])‖ := by
      simpa using (norm_algebraMap' ℂ_[p] (p : ℚ_[p])).symm
    rw [← hnp, Padic.norm_p]
    exact inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.mpr hp.out.one_lt)
  have htau_pos : 0 < ‖((theta (tau (p := p)) : OC (p := p)) : ℂ_[p])‖ := by
    rw [norm_pos_iff]
    exact fun h0 => theta_tau_ne_zero (Subtype.ext h0)
  have htau_lt : ‖((theta (tau (p := p)) : OC (p := p)) : ℂ_[p])‖ < 1 := by
    by_contra hge
    push Not at hge
    have h1 : 1 ≤ ‖((theta (tau (p := p)) : OC (p := p)) : ℂ_[p])‖ ^ (p - 1) := one_le_pow₀ hge
    linarith [hnorm_pow, hp_norm_lt]
  have hstrict : ‖((theta (tau (p := p)) : OC (p := p)) : ℂ_[p])‖ ^ (p - 1) <
      ‖((theta (tau (p := p)) : OC (p := p)) : ℂ_[p])‖ ^ r :=
    pow_lt_pow_right_of_lt_one₀ htau_pos htau_lt hr
  linarith [hnorm_le, hnorm_pow, hstrict]

/-- For `0 ≤ r < p - 1`, `p` does not divide `Acris.tPrim ^ r` in `A_cris`. -/
lemma Acris.not_p_dvd_tPrim_pow {r : ℕ} (hr : r < p - 1) :
    ¬ ((p : Acris (p := p)) ∣ Acris.tPrim (p := p) ^ r) := by
  intro hdvd
  obtain ⟨u, hu⟩ := Acris.associated_mu_tPrim (p := p)
  apply Acris.not_p_dvd_ofAinf_mu_pow hr
  have heq : Acris.ofAinf (mu (p := p)) ^ r =
      Acris.tPrim (p := p) ^ r * ((u⁻¹ : (Acris (p := p))ˣ) : Acris (p := p)) ^ r := by
    rw [← hu, mul_pow, mul_assoc, ← mul_pow, Units.mul_inv, one_pow, mul_one]
  rw [heq]
  exact dvd_mul_of_dvd_left hdvd _

/-- Exact `ℤ_[p]`-annihilator of `AcrisMod.mk n (Acris.tPrim ^ r)` in `A_cris / p^n`:
for `0 ≤ r < p - 1`, `b • AcrisMod.mk n (Acris.tPrim ^ r) = 0 ↔ p^n ∣ b` in `ℤ_[p]`. -/
theorem AcrisMod.smul_tPrim_pow_eq_zero_iff (n : ℕ) {r : ℕ} (hr : r < p - 1) (b : ℤ_[p]) :
    b • AcrisMod.mk (p := p) n (Acris.tPrim (p := p) ^ r) = 0 ↔ (p : ℤ_[p]) ^ n ∣ b := by
  have hiff_dvd : ∀ (m : ℕ) (c : ℤ_[p]),
      (p : Acris (p := p)) ^ m ∣ algebraMap ℤ_[p] (Acris (p := p)) c * Acris.tPrim (p := p) ^ r ↔
        (p : ℤ_[p]) ^ m ∣ c := by
    intro m
    induction m with
    | zero => intro c; simp
    | succ m ih =>
      intro c
      constructor
      · intro hdvd
        by_cases hpc : (p : ℤ_[p]) ∣ c
        · rcases hpc with ⟨c', rfl⟩
          have hsub : (p : Acris (p := p)) ^ m ∣
              algebraMap ℤ_[p] (Acris (p := p)) c' * Acris.tPrim (p := p) ^ r := by
            rcases hdvd with ⟨w, hw⟩
            refine ⟨w, Acris.p_regular (p := p) ?_⟩
            change (p : Acris (p := p)) *
                (algebraMap ℤ_[p] (Acris (p := p)) c' * Acris.tPrim (p := p) ^ r) =
              (p : Acris (p := p)) * ((p : Acris (p := p)) ^ m * w)
            rw [map_mul, map_natCast] at hw
            linear_combination hw
          rcases (ih c').mp hsub with ⟨d, rfl⟩
          exact ⟨d, by rw [_root_.pow_succ', mul_assoc]⟩
        · have : Fact p.Prime := ⟨hp.out⟩
          have hc_unit : IsUnit c := by
            by_contra hnu
            have hlt : ‖c‖ < 1 := lt_of_le_of_ne (PadicInt.norm_le_one c)
              (fun h1 => hnu (PadicInt.isUnit_iff.mpr h1))
            have hdvd_p : (p : ℤ_[p]) ∣ c := by
              by_cases hc0 : c = 0
              · subst hc0; exact dvd_zero _
              · have hnorm_le : ‖(c : ℚ_[p])‖ ≤ (p : ℝ) ^ (-(1 : ℤ)) := by
                  rw [PadicInt.norm_def] at hlt
                  have hval_pos : 1 ≤ PadicInt.valuation c := by
                    have hval_eq : ‖(c : ℚ_[p])‖ = (p : ℝ) ^ (-(PadicInt.valuation c : ℤ)) := by
                      rw [← PadicInt.norm_def, PadicInt.norm_eq_zpow_neg_valuation hc0]
                    rw [hval_eq] at hlt
                    by_contra hlt1
                    push Not at hlt1
                    have hv0 : PadicInt.valuation c = 0 := by omega
                    rw [hv0] at hlt
                    simp at hlt
                  rw [← PadicInt.norm_def, PadicInt.norm_eq_zpow_neg_valuation hc0]
                  exact zpow_le_zpow_right₀ (Nat.one_le_cast.mpr hp.out.one_lt.le) (by omega)
                have hmem := (PadicInt.norm_le_pow_iff_mem_span_pow c 1).mp (by simpa using hnorm_le)
                simpa [pow_one, Ideal.mem_span_singleton] using hmem
            exact hpc hdvd_p
          rcases hc_unit.exists_left_inv with ⟨cinv, hcinv⟩
          have hp_dvd : (p : Acris (p := p)) ∣ Acris.tPrim (p := p) ^ r := by
            have h1 : (p : Acris (p := p)) ∣
                algebraMap ℤ_[p] (Acris (p := p)) c * Acris.tPrim (p := p) ^ r :=
              (dvd_pow_self _ (Nat.succ_ne_zero m)).trans hdvd
            have h2 := dvd_mul_of_dvd_right h1 (algebraMap ℤ_[p] (Acris (p := p)) cinv)
            rwa [← mul_assoc, ← map_mul, hcinv, map_one, one_mul] at h2
          exact absurd hp_dvd (Acris.not_p_dvd_tPrim_pow hr)
      · rintro ⟨d, rfl⟩
        rw [map_mul, map_pow, map_natCast, mul_assoc]
        exact dvd_mul_right _ _
  have hsmul : b • AcrisMod.mk (p := p) n (Acris.tPrim (p := p) ^ r) =
      AcrisMod.mk n (algebraMap ℤ_[p] (Acris (p := p)) b * Acris.tPrim (p := p) ^ r) := by
    rw [← Algebra.smul_def, map_smul]
  rw [hsmul]
  change Ideal.Quotient.mk (Ideal.span {(p : Acris (p := p)) ^ n}) _ = 0 ↔ _
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  exact hiff_dvd n b

/-- The canonical generator of `TcrisHom (FLModule.rankOne ℤ_[p] id p r hr) (AcrisModPeriodTarget n)`
corresponding to `AcrisMod.mk n (Acris.tPrim ^ r) ∈ Fil^r (A_cris / p^n)^{φ_r = 1}`. -/
def TcrisHom.rankOneGen (n r : ℕ) (hr : r < p - 1) :
    TcrisHom (FLModule.rankOne ℤ_[p] (RingHom.id ℤ_[p]) p r hr)
      (AcrisModPeriodTarget (p := p) n) :=
  (TcrisHom.equivRankOne (AcrisModPeriodTarget (p := p) n) r hr).symm
    ⟨⟨AcrisMod.mk n (Acris.tPrim (p := p) ^ r),
      (Ideal.mem_map_of_mem (AcrisMod.mk (p := p) n).toRingHom (Acris.tPrim_pow_mem_pdFil r))⟩, by
      change AcrisMod.divFrob n r (Nat.le_of_lt hr)
          ⟨AcrisMod.mk n (Acris.tPrim (p := p) ^ r),
            Ideal.mem_map_of_mem _ (Acris.tPrim_pow_mem_pdFil r)⟩ =
        AcrisMod.mk n (Acris.tPrim (p := p) ^ r)
      rw [AcrisMod.divFrob_mk n r (Nat.le_of_lt hr)
        ⟨Acris.tPrim (p := p) ^ r, Acris.tPrim_pow_mem_pdFil r⟩,
        Acris.divFrob_tPrim_pow r (Nat.le_of_lt hr)]⟩

lemma TcrisHom.rankOneGen_apply_one (n r : ℕ) (hr : r < p - 1) :
    (TcrisHom.rankOneGen (p := p) n r hr).toLinearMap 1 =
      AcrisMod.mk n (Acris.tPrim (p := p) ^ r) := by
  change (1 : ℤ_[p]) • AcrisMod.mk n (Acris.tPrim (p := p) ^ r) = _
  exact one_smul ℤ_[p] _

lemma TcrisHom.galAction_rankOneGen (n r : ℕ) (hr : r < p - 1) (g : Gp p) :
    TcrisHom.galAction _ (AcrisModPeriodTarget (p := p) n) g (TcrisHom.rankOneGen n r hr) =
      ((cyclotomicGp g : ℤ_[p]) ^ r) • TcrisHom.rankOneGen n r hr := by
  apply (TcrisHom.equivRankOne (AcrisModPeriodTarget (p := p) n) r hr).injective
  apply Subtype.ext
  apply Subtype.ext
  rw [TcrisHom.equivRankOne_galAction]
  change AcrisMod.galAct n g ((TcrisHom.rankOneGen n r hr).toLinearMap 1) =
    ((cyclotomicGp g : ℤ_[p]) ^ r) • ((TcrisHom.rankOneGen n r hr).toLinearMap 1)
  rw [TcrisHom.rankOneGen_apply_one, AcrisMod.galAct_mk, Acris.galAct_tPrim_pow, map_smul]
  rfl

theorem TcrisHom.smul_rankOneGen_eq_zero_iff (n r : ℕ) (hr : r < p - 1) (b : ℤ_[p]) :
    b • TcrisHom.rankOneGen (p := p) n r hr = 0 ↔ (p : ℤ_[p]) ^ n ∣ b := by
  constructor
  · intro h0
    have h1 := congrArg (fun f : TcrisHom _ _ => f.toLinearMap 1) h0
    change b • (TcrisHom.rankOneGen n r hr).toLinearMap 1 = 0 at h1
    rw [TcrisHom.rankOneGen_apply_one] at h1
    exact (AcrisMod.smul_tPrim_pow_eq_zero_iff n hr b).mp h1
  · intro hdvd
    ext c
    change b • (c • AcrisMod.mk n (Acris.tPrim (p := p) ^ r)) = 0
    rw [smul_comm, (AcrisMod.smul_tPrim_pow_eq_zero_iff n hr b).mpr hdvd, smul_zero]

theorem TcrisHom.rankOneGen_ne_zero {n : ℕ} (hn : 1 ≤ n) (r : ℕ) (hr : r < p - 1) :
    TcrisHom.rankOneGen (p := p) n r hr ≠ 0 := by
  intro h0
  have h1 : (1 : ℤ_[p]) • TcrisHom.rankOneGen (p := p) n r hr = 0 := by
    rw [one_smul]; exact h0
  have hdvd : (p : ℤ_[p]) ^ n ∣ 1 := (TcrisHom.smul_rankOneGen_eq_zero_iff n r hr 1).mp h1
  have hp_dvd : (p : ℤ_[p]) ∣ 1 := (dvd_pow_self _ (by omega)).trans hdvd
  have : Fact p.Prime := ⟨hp.out⟩
  have hunit : IsUnit (p : ℤ_[p]) := isUnit_of_dvd_one hp_dvd
  have hnorm := PadicInt.isUnit_iff.mp hunit
  have hnp : ‖(p : ℤ_[p])‖ = (p : ℝ)⁻¹ := by
    change ‖((p : ℤ_[p]) : ℚ_[p])‖ = (p : ℝ)⁻¹
    simp [Padic.norm_p]
  rw [hnp] at hnorm
  have hlt : ((p : ℝ)⁻¹) < 1 := inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.mpr hp.out.one_lt)
  linarith

theorem TcrisHom.rankOne_nontrivial {n : ℕ} (hn : 1 ≤ n) (r : ℕ) (hr : r < p - 1) :
    Nontrivial (TcrisHom (FLModule.rankOne ℤ_[p] (RingHom.id ℤ_[p]) p r hr)
      (AcrisModPeriodTarget (p := p) n)) :=
  ⟨⟨TcrisHom.rankOneGen n r hr, 0, TcrisHom.rankOneGen_ne_zero hn r hr⟩⟩

end PrimitivePeriod

/-! ### Section 2: Weight-`r` Fundamental Exact Sequence Kernel on `A_cris` and `A_cris / p^n` -/

section WeightRFundSeqKernel

private lemma Acris.toBdRPlus_mul' (a b : Acris (p := p)) :
    Acris.toBdRPlus (a * b) = Acris.toBdRPlus a * Acris.toBdRPlus b :=
  (Acris.toBdRPlus (p := p)).map_mul' a b

private lemma Acris.toBdRPlus_pow' (a : Acris (p := p)) (k : ℕ) :
    Acris.toBdRPlus (a ^ k) = (Acris.toBdRPlus a) ^ k :=
  RingHom.map_pow (Acris.toBdRPlus (p := p)).toRingHom a k

private lemma Acris.divFrob_p_pow_mul (r : ℕ) (hr : r ≤ p - 1) (m : ℕ)
    (x : Acris.pdFil (p := p) r)
    (hpx : (p : Acris (p := p)) ^ m * x.1 ∈ Acris.pdFil (p := p) r) :
    Acris.divFrob r hr ⟨(p : Acris (p := p)) ^ m * x.1, hpx⟩ =
      (p : Acris (p := p)) ^ m * Acris.divFrob r hr x := by
  apply Acris.p_pow_regular (p := p) r
  change (p : Acris (p := p)) ^ r * Acris.divFrob r hr ⟨(p : Acris (p := p)) ^ m * x.1, hpx⟩ =
    (p : Acris (p := p)) ^ r * ((p : Acris (p := p)) ^ m * Acris.divFrob r hr x)
  rw [Acris.p_pow_mul_divFrob, map_mul, map_pow, map_natCast, ← mul_assoc,
    mul_comm ((p : Acris (p := p)) ^ r), mul_assoc, Acris.p_pow_mul_divFrob]

private lemma Acris.divFrob_sub' (r : ℕ) (hr : r ≤ p - 1)
    (x y : Acris.pdFil (p := p) r)
    (hxy : x.1 - y.1 ∈ Acris.pdFil (p := p) r) :
    Acris.divFrob r hr ⟨x.1 - y.1, hxy⟩ = Acris.divFrob r hr x - Acris.divFrob r hr y :=
  LinearMap.map_sub (Acris.divFrob r hr) x y

private lemma Acris.ofAinf_xi_pow_mul_mem_pdFil (r : ℕ) (b : Ainf (p := p)) :
    Acris.ofAinf (xi (p := p) ^ r * b) ∈ Acris.pdFil (p := p) r := by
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

/-- For `0 ≤ r < p - 1`, `Acris.toAmax` is injective on `ker(φ_r - 1 : Fil^r A_cris → A_cris)`. -/
lemma Acris.toAmax_injective_on_divFrob_fixed {r : ℕ} (hr : r < p - 1)
    {z : Acris (p := p)} (hz : z ∈ Acris.pdFil (p := p) r)
    (hfix : Acris.divFrob r (Nat.le_of_lt hr) ⟨z, hz⟩ = z)
    (h0 : Acris.toAmax z = 0) : z = 0 := by
  have hp_dvd_step : ∀ w : Acris (p := p), (hw : w ∈ Acris.pdFil (p := p) r) →
      Acris.divFrob r (Nat.le_of_lt hr) ⟨w, hw⟩ = w → Acris.toAmax w = 0 →
      (p : Acris (p := p)) ∣ w := by
    intro w hw hw_fix hw0
    obtain ⟨a, y, hy, rfl⟩ := Acris.exists_ofAinf_add_mem_pdFil w
    have hy_r : y ∈ Acris.pdFil (p := p) r := Acris.pdFil_antitone (by omega) hy
    have ha_pd : Acris.ofAinf a ∈ Acris.pdFil (p := p) r := by
      have := Submodule.sub_mem _ hw hy_r
      simpa using this
    have ha_fil : Acris.ofAinf a ∈ Acris.fil (p := p) r := Acris.pdFil_le_fil r ha_pd
    have hdvd_bdr : (algebraMap Ainf BdRPlus (xi (p := p))) ^ r ∣ algebraMap Ainf BdRPlus a := by
      simpa [Acris.fil, Ideal.mem_comap, Ideal.mem_span_singleton, Acris.toBdRPlus_ofAinf] using ha_fil
    have hdvd_bplus : (algebraMap Ainf BPlus (xi (p := p))) ^ r ∣ algebraMap Ainf BPlus a := by
      rw [IsScalarTower.algebraMap_apply Ainf BPlus BdRPlus] at hdvd_bdr
      exact BdRPlus.xi_pow_dvd_iff.mp hdvd_bdr
    obtain ⟨b, rfl⟩ : xi (p := p) ^ r ∣ a := xi_pow_dvd_of_algebraMap_BPlus_dvd hdvd_bplus
    have hy_r1 : y ∈ Acris.pdFil (p := p) (r + 1) := Acris.pdFil_antitone (by omega) hy
    obtain ⟨d, hd⟩ := Acris.p_pow_mul_xiDivP_pow_dvd_toAmax_of_mem_pdFil (r := r + 1) (by omega) hy_r1
    have hxi_amax : algebraMap Ainf Amax (xi (p := p)) = (p : Amax (p := p)) * Amax.xiDivP :=
      (p_mul_X (p := p)).symm
    have hsum0 : (p : Amax (p := p)) ^ r * Amax.xiDivP ^ r * algebraMap Ainf Amax b =
        (p : Amax (p := p)) ^ r * Amax.xiDivP ^ r * (-((p : Amax (p := p)) * Amax.xiDivP * d)) := by
      have h1 : Acris.toAmax (Acris.ofAinf (xi (p := p) ^ r * b)) + Acris.toAmax y = 0 := by
        rw [← Acris.toAmax_add', hw0]
      have h2 : Acris.toAmax (Acris.ofAinf (xi (p := p) ^ r * b)) =
          (p : Amax (p := p)) ^ r * Amax.xiDivP ^ r * algebraMap Ainf Amax b := by
        rw [Acris.toAmax_ofAinf, map_mul, map_pow, hxi_amax, mul_pow]
      rw [h2, hd, pow_succ, pow_succ] at h1
      linear_combination h1
    have hb_eq : algebraMap Ainf Amax b = -((p : Amax (p := p)) * Amax.xiDivP * d) := by
      apply injective_Amax_BPlus
      apply injective_BPlus_Bmax
      let fB : Amax (p := p) →+* Bmax (p := p) :=
        (algebraMap BPlus (Bmax (p := p))).comp (algebraMap Amax (BPlus (p := p)))
      have hbm : fB ((p : Amax (p := p)) ^ r * Amax.xiDivP ^ r) *
          fB (algebraMap Ainf Amax b) =
          fB ((p : Amax (p := p)) ^ r * Amax.xiDivP ^ r) *
            fB (-((p : Amax (p := p)) * Amax.xiDivP * d)) := by
        rw [← fB.map_mul, ← fB.map_mul, hsum0]
      have hxi_ne : fB ((p : Amax (p := p)) ^ r * Amax.xiDivP ^ r) ≠ 0 := by
        have hxi_eq : fB ((p : Amax (p := p)) ^ r * Amax.xiDivP ^ r) =
            (algebraMap Ainf (Bmax (p := p)) (xi (p := p))) ^ r := by
          rw [← mul_pow, ← hxi_amax, fB.map_pow]
          rfl
        rw [hxi_eq]
        have hxi_unit : IsUnit (algebraMap Ainf (Bmax (p := p)) (xi (p := p))) := by
          have := isUnit_smul_of_dvd_mu (m := (1 : FrobGal (p := p))) (Dvd.intro tau xi_mul_tau)
          simpa using this
        exact (hxi_unit.pow r).ne_zero
      exact mul_left_cancel₀ hxi_ne hbm
    have hp_dvd_b : (p : Amax (p := p)) ∣ algebraMap Ainf Amax b :=
      ⟨-(Amax.xiDivP * d), by rw [hb_eq]; ring⟩
    have hb_mem : b ∈ Ideal.span {(p : Ainf (p := p)), xi (p := p)} := by
      simpa using Amax.mem_span_pow_of_p_pow_dvd (m := 1) (by simpa [pow_one] using hp_dvd_b)
    rcases Ideal.mem_span_pair.mp hb_mem with ⟨r₁, s₁, hrs⟩
    have hsplit_a : Acris.ofAinf (xi (p := p) ^ r * b) =
        (p : Acris (p := p)) * Acris.ofAinf (xi (p := p) ^ r * r₁) +
          Acris.ofAinf (xi (p := p) ^ (r + 1) * s₁) := by
      have : xi (p := p) ^ r * b =
          (p : Ainf (p := p)) * (xi (p := p) ^ r * r₁) + xi (p := p) ^ (r + 1) * s₁ := by
        rw [← hrs, pow_succ]; ring
      rw [this, map_add, map_mul, map_natCast]
    have h1_pd : Acris.ofAinf (xi (p := p) ^ r * r₁) ∈ Acris.pdFil (p := p) r :=
      Acris.ofAinf_xi_pow_mul_mem_pdFil r r₁
    have h2_pd1 : Acris.ofAinf (xi (p := p) ^ (r + 1) * s₁) ∈ Acris.pdFil (p := p) (r + 1) :=
      Acris.ofAinf_xi_pow_mul_mem_pdFil (r + 1) s₁
    have h2_pd : Acris.ofAinf (xi (p := p) ^ (r + 1) * s₁) ∈ Acris.pdFil (p := p) r :=
      Acris.pdFil_antitone (Nat.le_succ r) h2_pd1
    have hdiv_sum : Acris.divFrob r (Nat.le_of_lt hr) ⟨Acris.ofAinf (xi (p := p) ^ r * b) + y, hw⟩ =
        (p : Acris (p := p)) * Acris.divFrob r (Nat.le_of_lt hr)
            ⟨Acris.ofAinf (xi (p := p) ^ r * r₁), h1_pd⟩ +
          Acris.divFrob r (Nat.le_of_lt hr)
            ⟨Acris.ofAinf (xi (p := p) ^ (r + 1) * s₁), h2_pd⟩ +
          Acris.divFrob r (Nat.le_of_lt hr) ⟨y, hy_r⟩ := by
      have hsub : (⟨Acris.ofAinf (xi (p := p) ^ r * b) + y, hw⟩ : Acris.pdFil (p := p) r) =
          (p : ℤ_[p]) • ⟨Acris.ofAinf (xi (p := p) ^ r * r₁), h1_pd⟩ +
          ⟨Acris.ofAinf (xi (p := p) ^ (r + 1) * s₁), h2_pd⟩ + ⟨y, hy_r⟩ := by
        apply Subtype.ext
        change Acris.ofAinf (xi (p := p) ^ r * b) + y =
          (p : ℤ_[p]) • Acris.ofAinf (xi (p := p) ^ r * r₁) +
            Acris.ofAinf (xi (p := p) ^ (r + 1) * s₁) + y
        rw [Algebra.smul_def, map_natCast, hsplit_a]
      rw [hsub, map_add, map_add, map_smul, Algebra.smul_def, map_natCast]
    have hdvd1 : (p : Acris (p := p)) ∣
        (p : Acris (p := p)) * Acris.divFrob r (Nat.le_of_lt hr)
          ⟨Acris.ofAinf (xi (p := p) ^ r * r₁), h1_pd⟩ := dvd_mul_right _ _
    have hdvd2 : (p : Acris (p := p)) ∣
        Acris.divFrob r (Nat.le_of_lt hr)
          ⟨Acris.ofAinf (xi (p := p) ^ (r + 1) * s₁), h2_pd⟩ :=
      ⟨Acris.divFrob (r + 1) (by omega) ⟨Acris.ofAinf (xi (p := p) ^ (r + 1) * s₁), h2_pd1⟩,
        Acris.divFrob_succ (by omega) ⟨Acris.ofAinf (xi (p := p) ^ (r + 1) * s₁), h2_pd1⟩⟩
    have hdvd3 : (p : Acris (p := p)) ∣ Acris.divFrob r (Nat.le_of_lt hr) ⟨y, hy_r⟩ :=
      Acris.p_dvd_divFrob_of_mem_pdFil_p hr hy
    rw [← hw_fix, hdiv_sum]
    exact dvd_add (dvd_add hdvd1 hdvd2) hdvd3
  have hpow_dvd : ∀ m : ℕ, ∀ w : Acris (p := p), (hw : w ∈ Acris.pdFil (p := p) r) →
      Acris.divFrob r (Nat.le_of_lt hr) ⟨w, hw⟩ = w → Acris.toAmax w = 0 →
      (p : Acris (p := p)) ^ m ∣ w := by
    intro m
    induction m with
    | zero => intro _ _ _ _; simp
    | succ m ih =>
      intro w hw hw_fix hw0
      rcases hp_dvd_step w hw hw_fix hw0 with ⟨w', rfl⟩
      have hw'_pd : w' ∈ Acris.pdFil (p := p) r := Acris.pdFil_p_saturated (by omega) hw
      have hw'_fix : Acris.divFrob r (Nat.le_of_lt hr) ⟨w', hw'_pd⟩ = w' := by
        apply Acris.p_regular (p := p)
        change (p : Acris (p := p)) * Acris.divFrob r (Nat.le_of_lt hr) ⟨w', hw'_pd⟩ =
          (p : Acris (p := p)) * w'
        have h1 : Acris.divFrob r (Nat.le_of_lt hr) ⟨(p : Acris (p := p)) * w', hw⟩ =
            (p : Acris (p := p)) * Acris.divFrob r (Nat.le_of_lt hr) ⟨w', hw'_pd⟩ := by
          simpa [pow_one] using Acris.divFrob_p_pow_mul r (Nat.le_of_lt hr) 1 ⟨w', hw'_pd⟩
            (by simpa [pow_one] using hw)
        rw [← h1, hw_fix]
      have hw'0 : Acris.toAmax w' = 0 := by
        have h1 : (p : Amax (p := p)) * Acris.toAmax w' = 0 := by
          have h2 : Acris.toAmax ((p : Acris (p := p)) * w') =
              (p : Amax (p := p)) * Acris.toAmax w' := by
            rw [Acris.toAmax_mul', map_natCast]
          rw [← h2, hw0]
        exact (mem_nonZeroDivisors_iff_left.mp (Amax.p_mem_nonZeroDivisors (p := p))) _ h1
      rcases ih w' hw'_pd hw'_fix hw'0 with ⟨v, hv⟩
      exact ⟨v, by rw [hv, _root_.pow_succ', mul_assoc]⟩
  refine IsHausdorff.haus' (I := Ideal.span {(p : Acris (p := p))})
    (self := (AcrisObj (p := p)).property.complete.toIsHausdorff) z fun m => ?_
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  exact hpow_dvd m z hz hfix h0

set_option maxHeartbeats 400000 in
/-- **Weight-`r` Fundamental Exact Sequence Kernel on `A_cris`:**
for `0 ≤ r < p - 1`, every `x ∈ Fil^r A_cris` with `φ_r(x) = x` is a `ℤ_[p]`-multiple of
`Acris.tPrim ^ r`. -/
theorem Acris.ker_divFrob_sub_id_tPrim {r : ℕ} (hr : r < p - 1)
    {x : Acris (p := p)} (hx : x ∈ Acris.pdFil (p := p) r)
    (hfix : Acris.divFrob r (Nat.le_of_lt hr) ⟨x, hx⟩ = x) :
    ∃ b : ℤ_[p], x = b • Acris.tPrim (p := p) ^ r := by
  let toBmax : Acris (p := p) →+* Bmax (p := p) :=
    (algebraMap BPlus (Bmax (p := p))).comp
      ((algebraMap Amax (BPlus (p := p))).comp (Acris.toAmax (p := p)).toRingHom)
  have htoBmax_frob : ∀ a : Acris (p := p), toBmax (Acris.frob a) = frobEnd (toBmax a) := by
    intro a
    change algebraMap BPlus Bmax (algebraMap Amax BPlus (Acris.toAmax (Acris.frob a))) =
      frobEnd (algebraMap BPlus Bmax (algebraMap Amax BPlus (Acris.toAmax a)))
    rw [Acris.toAmax_frob]
    have h1 : algebraMap Amax (BPlus (p := p)) (frobEnd (Acris.toAmax a)) =
        frobEnd (algebraMap Amax (BPlus (p := p)) (Acris.toAmax a)) :=
      (frobEnd_algebraMap (Acris.toAmax a)).symm
    have h2 : algebraMap BPlus (Bmax (p := p)) (frobEnd (algebraMap Amax (BPlus (p := p)) (Acris.toAmax a))) =
        frobEnd (algebraMap BPlus (Bmax (p := p)) (algebraMap Amax (BPlus (p := p)) (Acris.toAmax a))) :=
      (frobEnd_algebraMap (algebraMap Amax (BPlus (p := p)) (Acris.toAmax a))).symm
    rw [h1, h2]
  have htoBmax_tPrim_unit : IsUnit (toBmax (Acris.tPrim (p := p) ^ r)) := by
    obtain ⟨u, hu⟩ := Acris.associated_mu_tPrim (p := p)
    rw [← hu, mul_pow, toBmax.map_mul, toBmax.map_pow, toBmax.map_pow]
    have hmu_unit : IsUnit (toBmax (Acris.ofAinf (mu (p := p)))) := by
      have h1 : toBmax (Acris.ofAinf (mu (p := p))) = algebraMap Ainf Bmax (mu (p := p)) := by
        change algebraMap BPlus Bmax (algebraMap Amax BPlus (Acris.toAmax (Acris.ofAinf _))) = _
        rw [Acris.toAmax_ofAinf, ← IsScalarTower.algebraMap_apply Ainf Amax BPlus,
          ← IsScalarTower.algebraMap_apply Ainf BPlus Bmax]
      rw [h1]
      have := isUnit_smul_of_dvd_mu (m := (1 : FrobGal (p := p))) (dvd_refl (mu (p := p)))
      simpa using this
    exact (hmu_unit.pow r).mul ((u.isUnit.map toBmax).pow r)
  rcases htoBmax_tPrim_unit.exists_right_inv with ⟨tInv, htInv⟩
  let y : Bmax (p := p) := toBmax x * tInv
  have hfrob_x : Acris.frob x = (p : Acris (p := p)) ^ r * x := by
    rw [← Acris.p_pow_mul_divFrob r (Nat.le_of_lt hr) ⟨x, hx⟩, hfix]
  have hfrob_t : Acris.frob (Acris.tPrim (p := p) ^ r) =
      (p : Acris (p := p)) ^ r * Acris.tPrim (p := p) ^ r := by
    rw [map_pow, Acris.frob_tPrim, mul_pow]
  have hy_frob : frobEnd y = y := by
    have hmul : frobEnd y * ((p : Bmax (p := p)) ^ r * toBmax (Acris.tPrim (p := p) ^ r)) =
        y * ((p : Bmax (p := p)) ^ r * toBmax (Acris.tPrim (p := p) ^ r)) := by
      have h1 : frobEnd (toBmax (Acris.tPrim (p := p) ^ r)) =
          (p : Bmax (p := p)) ^ r * toBmax (Acris.tPrim (p := p) ^ r) := by
        rw [← htoBmax_frob, hfrob_t, toBmax.map_mul, toBmax.map_pow, map_natCast]
      have h2 : frobEnd (toBmax x) = (p : Bmax (p := p)) ^ r * toBmax x := by
        rw [← htoBmax_frob, hfrob_x, toBmax.map_mul, toBmax.map_pow, map_natCast]
      calc frobEnd y * ((p : Bmax (p := p)) ^ r * toBmax (Acris.tPrim (p := p) ^ r))
          = frobEnd y * frobEnd (toBmax (Acris.tPrim (p := p) ^ r)) := by rw [h1]
        _ = frobEnd (y * toBmax (Acris.tPrim (p := p) ^ r)) := (map_mul frobEnd _ _).symm
        _ = frobEnd (toBmax x * (toBmax (Acris.tPrim (p := p) ^ r) * tInv)) := by
              congr 1; ring
        _ = frobEnd (toBmax x) := by rw [htInv, mul_one]
        _ = (p : Bmax (p := p)) ^ r * toBmax x := h2
        _ = (p : Bmax (p := p)) ^ r * (toBmax x * (toBmax (Acris.tPrim (p := p) ^ r) * tInv)) := by
              rw [htInv, mul_one]
        _ = y * ((p : Bmax (p := p)) ^ r * toBmax (Acris.tPrim (p := p) ^ r)) := by ring
    have hp_unit : IsUnit ((p : Bmax (p := p)) ^ r) := by
      have h1 : IsUnit (p : BPlus (p := p)) := BPlus.isUnit_p (p := p)
      simpa [map_natCast] using (h1.map (algebraMap BPlus (Bmax (p := p)))).pow r
    exact mul_right_cancel₀ (hp_unit.mul htoBmax_tPrim_unit).ne_zero hmul
  -- Show `(y : BdR)` lies in `BdRPlus`.
  have hy_bdr : ∃ z : BdRPlus (p := p),
      algebraMap Bmax (BdR (p := p)) y = algebraMap BdRPlus (BdR (p := p)) z := by
    have hx_fil : (algebraMap Ainf BdRPlus (xi (p := p))) ^ r ∣ Acris.toBdRPlus x := by
      simpa [Acris.fil, Ideal.mem_comap, Ideal.mem_span_singleton] using Acris.pdFil_le_fil r hx
    rcases hx_fil with ⟨w, hw⟩
    obtain ⟨u, hu⟩ := Acris.associated_mu_tPrim (p := p)
    have htau_unit : IsUnit (algebraMap Ainf (BdRPlus (p := p)) (tau (p := p))) := by simp
    have hu_unit : IsUnit (Acris.toBdRPlus (u.val : Acris (p := p))) :=
      u.isUnit.map (Acris.toBdRPlus (p := p))
    have htu_unit : IsUnit ((algebraMap Ainf (BdRPlus (p := p)) (tau (p := p)) *
        Acris.toBdRPlus (u.val : Acris (p := p))) ^ r) := (htau_unit.mul hu_unit).pow r
    rcases htu_unit.exists_right_inv with ⟨v, hv⟩
    refine ⟨w * v, ?_⟩
    have hcomm : ∀ a : Acris (p := p),
        algebraMap Bmax (BdR (p := p)) (toBmax a) =
          algebraMap BdRPlus (BdR (p := p)) (Acris.toBdRPlus a) := by
      intro a
      change algebraMap Bmax (BdR (p := p))
          (algebraMap BPlus (Bmax (p := p)) (algebraMap Amax (BPlus (p := p)) (Acris.toAmax a))) =
        algebraMap BdRPlus (BdR (p := p))
          (algebraMap BPlus (BdRPlus (p := p)) (algebraMap Amax (BPlus (p := p)) (Acris.toAmax a)))
      rw [← IsScalarTower.algebraMap_apply BPlus Bmax BdR,
        ← IsScalarTower.algebraMap_apply BPlus BdRPlus BdR]
    have ht_bdr : Acris.toBdRPlus (Acris.tPrim (p := p) ^ r) =
        (algebraMap Ainf BdRPlus (xi (p := p))) ^ r *
          (algebraMap Ainf BdRPlus (tau (p := p)) * Acris.toBdRPlus u.val) ^ r := by
      rw [← hu, mul_pow, Acris.toBdRPlus_mul', Acris.toBdRPlus_pow', Acris.toBdRPlus_pow',
        Acris.toBdRPlus_ofAinf, ← xi_mul_tau, map_mul, mul_pow, mul_pow]
      ring
    have hunit_bdr : IsUnit (algebraMap Bmax (BdR (p := p)) (toBmax (Acris.tPrim (p := p) ^ r))) :=
      htoBmax_tPrim_unit.map (algebraMap Bmax (BdR (p := p)))
    apply mul_right_cancel₀ hunit_bdr.ne_zero
    calc algebraMap Bmax (BdR (p := p)) y *
            algebraMap Bmax (BdR (p := p)) (toBmax (Acris.tPrim (p := p) ^ r))
        = algebraMap Bmax (BdR (p := p)) (toBmax x * (toBmax (Acris.tPrim (p := p) ^ r) * tInv)) := by
            rw [← map_mul]; congr 1; ring
      _ = algebraMap Bmax (BdR (p := p)) (toBmax x) := by rw [htInv, mul_one]
      _ = algebraMap BdRPlus (BdR (p := p)) (Acris.toBdRPlus x) := hcomm x
      _ = algebraMap BdRPlus (BdR (p := p)) ((algebraMap Ainf BdRPlus (xi (p := p))) ^ r * w) := by
            rw [hw]
      _ = algebraMap BdRPlus (BdR (p := p))
            ((w * v) * Acris.toBdRPlus (Acris.tPrim (p := p) ^ r)) := by
            congr 1
            rw [ht_bdr]
            calc (algebraMap Ainf BdRPlus (xi (p := p))) ^ r * w
                = (algebraMap Ainf BdRPlus (xi (p := p))) ^ r * w *
                    ((algebraMap Ainf BdRPlus (tau (p := p)) * Acris.toBdRPlus u.val) ^ r * v) := by
                    rw [hv, mul_one]
              _ = (w * v) * ((algebraMap Ainf BdRPlus (xi (p := p))) ^ r *
                    (algebraMap Ainf BdRPlus (tau (p := p)) * Acris.toBdRPlus u.val) ^ r) := by
                    ring
      _ = algebraMap BdRPlus (BdR (p := p)) (w * v) *
            algebraMap Bmax (BdR (p := p)) (toBmax (Acris.tPrim (p := p) ^ r)) := by
            rw [map_mul, hcomm]
  rcases hy_bdr with ⟨z, hz⟩
  obtain ⟨c, hc⟩ : ∃ c : ℚ_[p], algebraMap ℚ_[p] (Bmax (p := p)) c = y :=
    Bmax.exists_padic_eq_of_frobEnd_fixed_chartFree hy_frob hz
  -- Clear `p`-power denominator of `c ∈ ℚ_[p]`.
  have : Fact p.Prime := ⟨hp.out⟩
  obtain ⟨k, b, hcb⟩ : ∃ (k : ℕ) (b : ℤ_[p]), (p : ℚ_[p]) ^ k * c = (b : ℚ_[p]) := by
    by_cases hc0 : c = 0
    · exact ⟨0, 0, by simp [hc0]⟩
    · refine ⟨(-Padic.valuation c).toNat, ⟨(p : ℚ_[p]) ^ (-Padic.valuation c).toNat * c, ?_⟩, rfl⟩
      change ‖(p : ℚ_[p]) ^ (-Padic.valuation c).toNat * c‖ ≤ 1
      rw [norm_mul, norm_pow, Padic.norm_p, Padic.norm_eq_zpow_neg_valuation hc0]
      have hle : -(Padic.valuation c) ≤ ((-Padic.valuation c).toNat : ℤ) := Int.self_le_toNat _
      calc ((p : ℝ)⁻¹) ^ (-Padic.valuation c).toNat * (p : ℝ) ^ (-Padic.valuation c)
          = (p : ℝ) ^ (-((-Padic.valuation c).toNat : ℤ) + (-Padic.valuation c)) := by
              rw [← zpow_neg_one, ← zpow_natCast, ← zpow_mul, neg_one_mul, ← zpow_add₀
                (Nat.cast_ne_zero.mpr hp.out.ne_zero)]
        _ ≤ (p : ℝ) ^ (0 : ℤ) :=
              zpow_le_zpow_right₀ (Nat.one_le_cast.mpr hp.out.one_lt.le) (by omega)
        _ = 1 := zpow_zero _
  have hdiff_zero : (p : Acris (p := p)) ^ k * x - b • Acris.tPrim (p := p) ^ r = 0 := by
    have hpx_pd : (p : Acris (p := p)) ^ k * x ∈ Acris.pdFil (p := p) r :=
      Ideal.mul_mem_left _ _ hx
    have hbt_pd : b • Acris.tPrim (p := p) ^ r ∈ Acris.pdFil (p := p) r := by
      rw [Algebra.smul_def]; exact Ideal.mul_mem_left _ _ (Acris.tPrim_pow_mem_pdFil r)
    have hpd_diff : (p : Acris (p := p)) ^ k * x - b • Acris.tPrim (p := p) ^ r ∈ Acris.pdFil (p := p) r :=
      Submodule.sub_mem _ hpx_pd hbt_pd
    have hfix_diff : Acris.divFrob r (Nat.le_of_lt hr) ⟨_, hpd_diff⟩ =
        (p : Acris (p := p)) ^ k * x - b • Acris.tPrim (p := p) ^ r := by
      rw [Acris.divFrob_sub' r (Nat.le_of_lt hr) ⟨_, hpx_pd⟩ ⟨_, hbt_pd⟩ hpd_diff,
        Acris.divFrob_p_pow_mul r (Nat.le_of_lt hr) k ⟨x, hx⟩ hpx_pd, hfix]
      have hbt_div : Acris.divFrob r (Nat.le_of_lt hr) ⟨b • Acris.tPrim (p := p) ^ r, hbt_pd⟩ =
          b • Acris.tPrim (p := p) ^ r := by
        have h1 := LinearMap.map_smul (Acris.divFrob r (Nat.le_of_lt hr)) b
          ⟨Acris.tPrim (p := p) ^ r, Acris.tPrim_pow_mem_pdFil r⟩
        rw [Acris.divFrob_tPrim_pow r (Nat.le_of_lt hr)] at h1
        exact h1
      rw [hbt_div]
    have hamax_diff : Acris.toAmax ((p : Acris (p := p)) ^ k * x - b • Acris.tPrim (p := p) ^ r) = 0 := by
      apply injective_Amax_BPlus
      apply injective_BPlus_Bmax
      have hzero : algebraMap BPlus (Bmax (p := p)) (algebraMap Amax (BPlus (p := p)) (0 : Amax (p := p))) = 0 := by
        rw [map_zero, map_zero]
      change toBmax ((p : Acris (p := p)) ^ k * x - b • Acris.tPrim (p := p) ^ r) =
        algebraMap BPlus (Bmax (p := p)) (algebraMap Amax (BPlus (p := p)) (0 : Amax (p := p)))
      rw [hzero]
      rw [toBmax.map_sub, toBmax.map_mul, toBmax.map_pow, map_natCast, Algebra.smul_def, toBmax.map_mul]
      have hbx : toBmax (algebraMap ℤ_[p] (Acris (p := p)) b) =
          (p : Bmax (p := p)) ^ k * y := by
        have h1 : toBmax (algebraMap ℤ_[p] (Acris (p := p)) b) =
            algebraMap ℚ_[p] (Bmax (p := p)) (b : ℚ_[p]) := by
          change algebraMap BPlus (Bmax (p := p))
              (algebraMap Amax (BPlus (p := p)) (Acris.toAmax (algebraMap ℤ_[p] (Acris (p := p)) b))) =
            algebraMap ℚ_[p] (Bmax (p := p)) (algebraMap ℤ_[p] ℚ_[p] b)
          rw [AlgHom.commutes, ← IsScalarTower.algebraMap_apply ℤ_[p] Amax BPlus,
            ← IsScalarTower.algebraMap_apply ℤ_[p] BPlus Bmax,
            ← IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] Bmax]
        rw [h1, ← hcb, map_mul, map_pow, map_natCast, hc]
      rw [hbx]
      calc (p : Bmax (p := p)) ^ k * toBmax x -
            (p : Bmax (p := p)) ^ k * y * toBmax (Acris.tPrim (p := p) ^ r)
          = (p : Bmax (p := p)) ^ k * (toBmax x - toBmax x * (toBmax (Acris.tPrim (p := p) ^ r) * tInv)) := by
              ring
        _ = (p : Bmax (p := p)) ^ k * (toBmax x - toBmax x) := by rw [htInv, mul_one]
        _ = 0 := by ring
    exact Acris.toAmax_injective_on_divFrob_fixed hr hpd_diff hfix_diff hamax_diff
  have heq : b • Acris.tPrim (p := p) ^ r = (p : Acris (p := p)) ^ k * x :=
    (sub_eq_zero.mp hdiff_zero).symm
  have hpk_dvd_b : (p : ℤ_[p]) ^ k ∣ b := by
    rw [← AcrisMod.smul_tPrim_pow_eq_zero_iff k hr b]
    have hsmul : b • AcrisMod.mk (p := p) k (Acris.tPrim (p := p) ^ r) =
        AcrisMod.mk k (b • Acris.tPrim (p := p) ^ r) := (map_smul _ _ _).symm
    rw [hsmul, heq]
    change Ideal.Quotient.mk (Ideal.span {(p : Acris (p := p)) ^ k}) _ = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact dvd_mul_right _ _
  rcases hpk_dvd_b with ⟨b', rfl⟩
  refine ⟨b', Acris.p_pow_regular (p := p) k ?_⟩
  change (p : Acris (p := p)) ^ k * x = (p : Acris (p := p)) ^ k * (b' • Acris.tPrim (p := p) ^ r)
  rw [← heq, Algebra.smul_def, Algebra.smul_def, map_mul, map_pow, map_natCast, mul_assoc]

/-- Surjectivity of `φ_r - 1 : Fil^r A_cris → A_cris` for `0 ≤ r < p - 1`, proved by `p`-adic
successive approximation using `Acris.exists_divFrob_sub_self_mod_p` and `p`-adic closedness
of `Acris.pdFil r`. -/
theorem Acris.divFrob_sub_id_surjective {r : ℕ} (hr : r < p - 1) (y : Acris (p := p)) :
    ∃ x : Acris.pdFil (p := p) r, Acris.divFrob r (Nat.le_of_lt hr) x - x.1 = y := by
  choose dStep wStep hStep using fun w : Acris (p := p) =>
    Acris.exists_divFrob_sub_self_mod_p r hr w
  let seq : ℕ → Acris (p := p) := Nat.rec y (fun _ cur => -(wStep cur))
  have hseq_zero : seq 0 = y := rfl
  have hseq_succ : ∀ m : ℕ, seq (m + 1) = -(wStep (seq m)) := fun _ => rfl
  let X : ℕ → Acris (p := p) :=
    fun m => ∑ i ∈ Finset.range m, (p : Acris (p := p)) ^ i * (dStep (seq i)).1
  have hX_pd : ∀ m : ℕ, X m ∈ Acris.pdFil (p := p) r := by
    intro m
    exact Submodule.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (dStep (seq i)).2
  have hX_eq : ∀ m : ℕ,
      Acris.divFrob r (Nat.le_of_lt hr) ⟨X m, hX_pd m⟩ - X m =
        y - (p : Acris (p := p)) ^ m * seq m := by
    intro m
    induction m with
    | zero =>
      have h0 : X 0 = 0 := Finset.sum_range_zero _
      have hdiv0 : Acris.divFrob r (Nat.le_of_lt hr) ⟨X 0, hX_pd 0⟩ = 0 := by
        have hsub : (⟨X 0, hX_pd 0⟩ : Acris.pdFil (p := p) r) = 0 := Subtype.ext h0
        rw [hsub, map_zero]
      rw [hdiv0, h0, hseq_zero]
      simp
    | succ m ih =>
      have hXm : X (m + 1) = X m + (p : Acris (p := p)) ^ m * (dStep (seq m)).1 :=
        Finset.sum_range_succ _ m
      have hterm_pd : (p : Acris (p := p)) ^ m * (dStep (seq m)).1 ∈ Acris.pdFil (p := p) r :=
        Ideal.mul_mem_left _ _ (dStep (seq m)).2
      have hdiv_add : Acris.divFrob r (Nat.le_of_lt hr) ⟨X (m + 1), hX_pd (m + 1)⟩ =
          Acris.divFrob r (Nat.le_of_lt hr) ⟨X m, hX_pd m⟩ +
            (p : Acris (p := p)) ^ m * Acris.divFrob r (Nat.le_of_lt hr) (dStep (seq m)) := by
        have hsub : (⟨X (m + 1), hX_pd (m + 1)⟩ : Acris.pdFil (p := p) r) =
            ⟨X m, hX_pd m⟩ + ⟨(p : Acris (p := p)) ^ m * (dStep (seq m)).1, hterm_pd⟩ :=
          Subtype.ext hXm
        rw [hsub, LinearMap.map_add (Acris.divFrob r (Nat.le_of_lt hr)),
          Acris.divFrob_p_pow_mul r (Nat.le_of_lt hr) m (dStep (seq m)) hterm_pd]
      rw [hdiv_add, hXm, hseq_succ, pow_succ]
      linear_combination ih + (p : Acris (p := p)) ^ m * hStep (seq m)
  have hX_cauchy : ∀ {m n : ℕ}, m ≤ n →
      X m ≡ X n [SMOD (Ideal.span {(p : Acris (p := p))} ^ m • (⊤ : Submodule (Acris (p := p)) (Acris (p := p))))] := by
    intro m n hmn
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    have hdiff : X m - X n =
        -(∑ i ∈ Finset.Ico m n, (p : Acris (p := p)) ^ i * (dStep (seq i)).1) := by
      have hsplit := Finset.sum_range_add_sum_Ico
        (fun i => (p : Acris (p := p)) ^ i * (dStep (seq i)).1) hmn
      linear_combination hsplit
    rw [hdiff]
    refine dvd_neg.mpr (Finset.dvd_sum fun i hi => ?_)
    exact (pow_dvd_pow _ (Finset.mem_Ico.mp hi).1).trans (dvd_mul_right _ _)
  have : IsAdicComplete (Ideal.span {(p : Acris (p := p))}) (Acris (p := p)) :=
    (AcrisObj (p := p)).property.complete
  obtain ⟨x, hx_lim⟩ := IsPrecomplete.prec' X hX_cauchy
  have hx_approx : ∀ m : ℕ, (p : Acris (p := p)) ^ m ∣ X m - x := by
    intro m
    have hm := hx_lim m
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hm
    exact hm
  have hx_pd : x ∈ Acris.pdFil (p := p) r := by
    rw [Acris.pdFil, Ideal.mem_iInf]
    intro m
    rcases hx_approx m with ⟨c, hc⟩
    have hXm_mem : X m ∈ Acris.pdFilAlg r ⊔ Ideal.span {(p : Acris (p := p)) ^ m} :=
      Ideal.mem_iInf.mp (hX_pd m) m
    have hdiff_mem : (p : Acris (p := p)) ^ m * c ∈
        Acris.pdFilAlg r ⊔ Ideal.span {(p : Acris (p := p)) ^ m} :=
      Ideal.mem_sup_right (Ideal.mem_span_singleton.mpr ⟨c, rfl⟩)
    have hx_eq : x = X m - (p : Acris (p := p)) ^ m * c := by linear_combination -hc
    rw [hx_eq]
    exact Submodule.sub_mem _ hXm_mem hdiff_mem
  refine ⟨⟨x, hx_pd⟩, ?_⟩
  have hzero : Acris.divFrob r (Nat.le_of_lt hr) ⟨x, hx_pd⟩ - x - y = 0 := by
    refine IsHausdorff.haus' (I := Ideal.span {(p : Acris (p := p))})
      (self := (AcrisObj (p := p)).property.complete.toIsHausdorff) _ fun m => ?_
    rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    rcases hx_approx m with ⟨c, hc⟩
    have hc_pd : c ∈ Acris.pdFil (p := p) r :=
      Acris.pdFil_p_pow_saturated (by omega) m (hc ▸ Submodule.sub_mem _ (hX_pd m) hx_pd)
    have hdiv_diff : Acris.divFrob r (Nat.le_of_lt hr) ⟨X m, hX_pd m⟩ -
        Acris.divFrob r (Nat.le_of_lt hr) ⟨x, hx_pd⟩ =
        (p : Acris (p := p)) ^ m * Acris.divFrob r (Nat.le_of_lt hr) ⟨c, hc_pd⟩ := by
      have h1 := Acris.divFrob_sub' r (Nat.le_of_lt hr) ⟨X m, hX_pd m⟩ ⟨x, hx_pd⟩
        (Submodule.sub_mem _ (hX_pd m) hx_pd)
      have h2 := Acris.divFrob_p_pow_mul r (Nat.le_of_lt hr) m ⟨c, hc_pd⟩
        (hc ▸ Submodule.sub_mem _ (hX_pd m) hx_pd)
      have h3 : (⟨X m - x, Submodule.sub_mem _ (hX_pd m) hx_pd⟩ : Acris.pdFil (p := p) r) =
          ⟨(p : Acris (p := p)) ^ m * c, hc ▸ Submodule.sub_mem _ (hX_pd m) hx_pd⟩ :=
        Subtype.ext hc
      rw [← h1, h3, h2]
    refine ⟨c - Acris.divFrob r (Nat.le_of_lt hr) ⟨c, hc_pd⟩ - seq m, ?_⟩
    linear_combination -hdiv_diff + hc + hX_eq m
  exact sub_eq_zero.mp hzero

private lemma AcrisMod.mk_sub' (n : ℕ) (a b : Acris (p := p)) :
    AcrisMod.mk n (a - b) = AcrisMod.mk n a - AcrisMod.mk n b :=
  RingHom.map_sub (AcrisMod.mk (p := p) n).toRingHom a b

private lemma AcrisMod.mk_mul' (n : ℕ) (a b : Acris (p := p)) :
    AcrisMod.mk n (a * b) = AcrisMod.mk n a * AcrisMod.mk n b :=
  RingHom.map_mul (AcrisMod.mk (p := p) n).toRingHom a b

set_option maxHeartbeats 400000 in
/-- **Weight-`r` Fundamental Exact Sequence Kernel on `A_cris / p^n`:**
for every `n : ℕ` and `0 ≤ r < p - 1`, every `y ∈ Fil^r (A_cris / p^n)` fixed by `φ_r`
is a `ℤ_[p]`-multiple of `AcrisMod.mk n (Acris.tPrim ^ r)`. -/
theorem AcrisMod.ker_divFrob_sub_id_tPrim (n : ℕ) {r : ℕ} (hr : r < p - 1)
    (y : AcrisMod (p := p) n) (hy : y ∈ AcrisMod.fil (p := p) n r)
    (hfix : AcrisMod.divFrob n r (Nat.le_of_lt hr) ⟨y, hy⟩ = y) :
    ∃ b : ℤ_[p], y = b • AcrisMod.mk (p := p) n (Acris.tPrim (p := p) ^ r) := by
  obtain ⟨x, hx, hxy⟩ := (AcrisMod.mem_fil_iff n r y).mp hy
  have hdiv : AcrisMod.mk n (Acris.divFrob r (Nat.le_of_lt hr) ⟨x, hx⟩) = y := by
    have h1 := AcrisMod.divFrob_mk n r (Nat.le_of_lt hr) ⟨x, hx⟩
    have h2 : (⟨AcrisMod.mk n x, Ideal.mem_map_of_mem (AcrisMod.mk (p := p) n).toRingHom hx⟩ :
        (AcrisMod.fil (p := p) n r).restrictScalars ℤ_[p]) = ⟨y, hy⟩ := Subtype.ext hxy
    rw [← h1, h2]
    exact hfix
  have hmk_sub : AcrisMod.mk n (Acris.divFrob r (Nat.le_of_lt hr) ⟨x, hx⟩ - x) = 0 := by
    rw [AcrisMod.mk_sub', hdiv, hxy, sub_self]
  rcases Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hmk_sub) with ⟨z, hz⟩
  obtain ⟨w, hw⟩ := Acris.divFrob_sub_id_surjective hr z
  have hpnw_pd : (p : Acris (p := p)) ^ n * w.1 ∈ Acris.pdFil (p := p) r :=
    Ideal.mul_mem_left _ _ w.2
  have hx'_pd : x - (p : Acris (p := p)) ^ n * w.1 ∈ Acris.pdFil (p := p) r :=
    Submodule.sub_mem _ hx hpnw_pd
  have hx'_fix : Acris.divFrob r (Nat.le_of_lt hr) ⟨x - (p : Acris (p := p)) ^ n * w.1, hx'_pd⟩ =
      x - (p : Acris (p := p)) ^ n * w.1 := by
    have h1 := Acris.divFrob_sub' r (Nat.le_of_lt hr) ⟨x, hx⟩ ⟨_, hpnw_pd⟩ hx'_pd
    have h2 := Acris.divFrob_p_pow_mul r (Nat.le_of_lt hr) n w hpnw_pd
    rw [h1, h2]
    linear_combination hz - (p : Acris (p := p)) ^ n * hw
  obtain ⟨b, hb⟩ := Acris.ker_divFrob_sub_id_tPrim hr hx'_pd hx'_fix
  refine ⟨b, ?_⟩
  have hmk_eq : AcrisMod.mk n (x - (p : Acris (p := p)) ^ n * w.1) = y := by
    rw [AcrisMod.mk_sub', AcrisMod.mk_mul']
    have hp0 : AcrisMod.mk n ((p : Acris (p := p)) ^ n) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    rw [hp0, zero_mul, sub_zero, hxy]
  rw [← hmk_eq, hb, map_smul]

/-- Every element of `TcrisHom (FLModule.rankOne ℤ_[p] id p r hr) (AcrisModPeriodTarget n)` is a
`ℤ_[p]`-multiple of the canonical generator `TcrisHom.rankOneGen n r hr`. -/
theorem TcrisHom.eq_smul_rankOneGen (n r : ℕ) (hr : r < p - 1)
    (f : TcrisHom (FLModule.rankOne ℤ_[p] (RingHom.id ℤ_[p]) p r hr)
      (AcrisModPeriodTarget (p := p) n)) :
    ∃ b : ℤ_[p], f = b • TcrisHom.rankOneGen (p := p) n r hr := by
  let e := TcrisHom.equivRankOne (AcrisModPeriodTarget (p := p) n) r hr f
  obtain ⟨b, hb⟩ := AcrisMod.ker_divFrob_sub_id_tPrim n hr e.1.1 e.1.2 e.2
  refine ⟨b, ?_⟩
  apply (TcrisHom.equivRankOne (AcrisModPeriodTarget (p := p) n) r hr).injective
  apply Subtype.ext
  apply Subtype.ext
  change e.1.1 = b • (TcrisHom.rankOneGen n r hr).toLinearMap 1
  rw [TcrisHom.rankOneGen_apply_one, hb]
  rfl

end WeightRFundSeqKernel

/-! ### Section 3: Torsion Rank-1 FL Modules & Short-Exactness on Torsion Dévissage -/

section TorsionRankOne

/-- The `p^m`-torsion quotient ring `ℤ_[p] / (p^m)`. -/
abbrev ZpMod (p : ℕ) [ThePrime p] (m : ℕ) : Type :=
  ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ m}

/-- The `p^m`-torsion rank-1 Fontaine–Laffaille module `(ℤ_[p] / p^m)(r)` of pure weight
`r < p - 1` over `(ℤ_[p], id, p)`. -/
@[reducible]
def FLModule.rankOneMod (m r : ℕ) (hr : r < p - 1) :
    FLModule ℤ_[p] (RingHom.id ℤ_[p]) p where
  Carrier := ZpMod p m
  fil j := if j ≤ r then ⊤ else ⊥
  fil_zero := by simp
  fil_top := by
    have hnot : ¬ (p - 1 ≤ r) := by omega
    simp [hnot]
  fil_antitone a b hab := by
    by_cases ha : a ≤ r <;> by_cases hb : b ≤ r
    · simp [ha, hb]
    · simp [ha, hb]
    · omega
    · simp [ha, hb]
  divFrob j :=
    if hj : j ≤ r then
      { toFun := fun x => p ^ (r - j) • x.1
        map_add' := fun x y => by
          change p ^ (r - j) • (x.1 + y.1) = p ^ (r - j) • x.1 + p ^ (r - j) • y.1
          rw [smul_add]
        map_smul' := fun c x => by
          change p ^ (r - j) • (c • x.1) = c • (p ^ (r - j) • x.1)
          rw [smul_comm] }
    else 0
  divFrob_succ j x := by
    by_cases hj1 : j + 1 ≤ r
    · have hj : j ≤ r := by omega
      simp only [hj, hj1, dite_true, LinearMap.coe_mk, AddHom.coe_mk]
      have hexp : r - j = (r - (j + 1)) + 1 := by omega
      rw [hexp, pow_succ, mul_nsmul', smul_comm]
    · by_cases hj : j ≤ r
      · have hxbot : x.1 = 0 := by
          have hx := x.2
          simp only [hj1, ↓reduceIte, Submodule.mem_bot] at hx
          exact hx
        simp only [hj, hj1, dite_true, dite_false, LinearMap.coe_mk, AddHom.coe_mk,
          LinearMap.zero_apply, smul_zero, hxbot]
      · simp [hj, hj1]
  span_range_divFrob := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hx : (Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ m}) a : ZpMod p m) =
        a • (1 : ZpMod p m) := by
      change Ideal.Quotient.mk _ a = Ideal.Quotient.mk _ a * 1
      rw [mul_one]
    rw [hx]
    refine Submodule.smul_mem _ a (Submodule.subset_span ?_)
    refine Set.mem_iUnion.mpr ⟨⟨r, hr⟩, ⟨⟨(1 : ZpMod p m), by simp⟩, ?_⟩⟩
    simp

lemma FLModule.rankOneMod_isPureWeight (m r : ℕ) (hr : r < p - 1) :
    (FLModule.rankOneMod (p := p) m r hr).IsPureWeight r where
  hr := hr
  fil_r := by change (if r ≤ r then (⊤ : Submodule ℤ_[p] (ZpMod p m)) else ⊥) = ⊤; simp
  fil_succ := by
    have hnot : ¬ (r + 1 ≤ r) := by omega
    change (if r + 1 ≤ r then (⊤ : Submodule ℤ_[p] (ZpMod p m)) else ⊥) = ⊥
    simp [hnot]

lemma FLModule.rankOneMod_pm_torsion (m r : ℕ) (hr : r < p - 1)
    (x : (FLModule.rankOneMod (p := p) m r hr).Carrier) :
    p ^ m • x = 0 := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective (I := Ideal.span {(p : ℤ_[p]) ^ m}) x
  have h1 : p ^ m • (Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ m}) a : ZpMod p m) =
      Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ m}) ((p : ℤ_[p]) ^ m * a) := by
    rw [← Nat.cast_smul_eq_nsmul ℤ_[p], Algebra.smul_def, Nat.cast_pow]
    change Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ m}) ((p : ℤ_[p]) ^ m) *
      Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ m}) a = _
    rw [← map_mul]
  change p ^ m • (Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ m}) a : ZpMod p m) = 0
  rw [h1, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  exact dvd_mul_right _ _

lemma FLModule.rankOneMod_pn_torsion {m n : ℕ} (hm : m ≤ n) (r : ℕ) (hr : r < p - 1)
    (x : (FLModule.rankOneMod (p := p) m r hr).Carrier) :
    p ^ n • x = 0 := by
  have hpow : p ^ n = p ^ (n - m) * p ^ m := by rw [← pow_add, Nat.sub_add_cancel hm]
  rw [hpow, mul_nsmul', FLModule.rankOneMod_pm_torsion m r hr x, smul_zero]

lemma zp_pow_dvd_mul_iff {k m : ℕ} {b : ℤ_[p]} :
    (p : ℤ_[p]) ^ (k + m) ∣ (p : ℤ_[p]) ^ k * b ↔ (p : ℤ_[p]) ^ m ∣ b := by
  constructor
  · rintro ⟨d, hd⟩
    refine ⟨d, ?_⟩
    rw [pow_add, mul_assoc] at hd
    have : Fact p.Prime := ⟨hp.out⟩
    have hne : (p : ℤ_[p]) ^ k ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr hp.out.ne_zero)
    exact mul_left_cancel₀ hne hd
  · rintro ⟨d, rfl⟩
    exact ⟨d, by rw [pow_add, mul_assoc]⟩

/-- The canonical generator of `TcrisHom (FLModule.rankOneMod m r hr) (AcrisModPeriodTarget n)`
for `m ≤ n`, sending `1 ↦ p^(n - m) • AcrisMod.mk n (Acris.tPrim ^ r)`. -/
def TcrisHom.rankOneModGen (n m r : ℕ) (hm : m ≤ n) (hr : r < p - 1) :
    TcrisHom (FLModule.rankOneMod (p := p) m r hr) (AcrisModPeriodTarget (p := p) n) :=
  let g0 : AcrisMod (p := p) n :=
    ((p : ℤ_[p]) ^ (n - m)) • AcrisMod.mk (p := p) n (Acris.tPrim (p := p) ^ r)
  have hg0_fil : g0 ∈ (AcrisModPeriodTarget (p := p) n).fil r :=
    Submodule.smul_mem _ _
      (Ideal.mem_map_of_mem (AcrisMod.mk (p := p) n).toRingHom (Acris.tPrim_pow_mem_pdFil r))
  have hg0_fix : (AcrisModPeriodTarget (p := p) n).divFrob r (Nat.le_of_lt hr) ⟨g0, hg0_fil⟩ = g0 := by
    have h1 := LinearMap.map_smul (AcrisMod.divFrob (p := p) n r (Nat.le_of_lt hr))
      ((p : ℤ_[p]) ^ (n - m))
      ⟨AcrisMod.mk n (Acris.tPrim (p := p) ^ r),
        Ideal.mem_map_of_mem (AcrisMod.mk (p := p) n).toRingHom (Acris.tPrim_pow_mem_pdFil r)⟩
    have h2 : AcrisMod.divFrob (p := p) n r (Nat.le_of_lt hr)
        ⟨AcrisMod.mk n (Acris.tPrim (p := p) ^ r),
          Ideal.mem_map_of_mem (AcrisMod.mk (p := p) n).toRingHom (Acris.tPrim_pow_mem_pdFil r)⟩ =
        AcrisMod.mk n (Acris.tPrim (p := p) ^ r) := by
      rw [AcrisMod.divFrob_mk n r (Nat.le_of_lt hr)
        ⟨Acris.tPrim (p := p) ^ r, Acris.tPrim_pow_mem_pdFil r⟩,
        Acris.divFrob_tPrim_pow r (Nat.le_of_lt hr)]
    change AcrisMod.divFrob (p := p) n r (Nat.le_of_lt hr) ⟨g0, hg0_fil⟩ = g0
    rw [show (⟨g0, hg0_fil⟩ : (AcrisMod.fil (p := p) n r).restrictScalars ℤ_[p]) =
      ((p : ℤ_[p]) ^ (n - m)) • ⟨AcrisMod.mk n (Acris.tPrim (p := p) ^ r),
        Ideal.mem_map_of_mem (AcrisMod.mk (p := p) n).toRingHom (Acris.tPrim_pow_mem_pdFil r)⟩ from rfl,
      h1, h2]
  let fLin : ZpMod p m →ₗ[ℤ_[p]] (AcrisModPeriodTarget (p := p) n).Carrier :=
    Submodule.liftQ (Ideal.span {(p : ℤ_[p]) ^ m})
      { toFun := fun a => a • g0
        map_add' := fun a b => add_smul a b g0
        map_smul' := fun c a => mul_smul c a g0 }
      (by
        intro a ha
        rw [LinearMap.mem_ker]
        rcases Ideal.mem_span_singleton.mp ha with ⟨d, rfl⟩
        change ((p : ℤ_[p]) ^ m * d) • (((p : ℤ_[p]) ^ (n - m)) • AcrisMod.mk n (Acris.tPrim (p := p) ^ r)) = 0
        rw [smul_smul, AcrisMod.smul_tPrim_pow_eq_zero_iff n hr]
        refine ⟨d, ?_⟩
        have hpow : (p : ℤ_[p]) ^ m * (p : ℤ_[p]) ^ (n - m) = (p : ℤ_[p]) ^ n := by
          rw [← pow_add, Nat.add_sub_of_le hm]
        rw [mul_right_comm, hpow])
  (TcrisHom.equivPureWeight (FLModule.rankOneMod_isPureWeight m r hr)
    (AcrisModPeriodTarget (p := p) n)).symm
    ⟨fLin, ⟨fun x => by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        change a • g0 ∈ (AcrisModPeriodTarget (p := p) n).fil r
        exact Submodule.smul_mem _ a hg0_fil,
      fun x => by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        have hpf : (FLModule.rankOneMod (p := p) m r hr).pureFrob
            (FLModule.rankOneMod_isPureWeight m r hr)
            (Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ m}) a) =
            Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ m}) a := by
          unfold FLModule.pureFrob
          simp [FLModule.rankOneMod]
        rw [hpf]
        change a • g0 = (AcrisModPeriodTarget (p := p) n).divFrob r (Nat.le_of_lt hr) (a • ⟨g0, hg0_fil⟩)
        rw [LinearMap.map_smul, hg0_fix]
        rfl⟩⟩

lemma TcrisHom.rankOneModGen_apply_mk (n m r : ℕ) (hm : m ≤ n) (hr : r < p - 1) (a : ℤ_[p]) :
    (TcrisHom.rankOneModGen (p := p) n m r hm hr).toLinearMap
      (Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ m}) a) =
      a • (((p : ℤ_[p]) ^ (n - m)) • AcrisMod.mk (p := p) n (Acris.tPrim (p := p) ^ r)) := rfl

lemma TcrisHom.rankOneModGen_apply_one (n m r : ℕ) (hm : m ≤ n) (hr : r < p - 1) :
    (TcrisHom.rankOneModGen (p := p) n m r hm hr).toLinearMap (1 : ZpMod p m) =
      ((p : ℤ_[p]) ^ (n - m)) • AcrisMod.mk (p := p) n (Acris.tPrim (p := p) ^ r) := by
  change (1 : ℤ_[p]) • (((p : ℤ_[p]) ^ (n - m)) • AcrisMod.mk (p := p) n (Acris.tPrim (p := p) ^ r)) = _
  exact one_smul ℤ_[p] _

lemma TcrisHom.galAction_rankOneModGen (n m r : ℕ) (hm : m ≤ n) (hr : r < p - 1) (g : Gp p) :
    TcrisHom.galAction _ (AcrisModPeriodTarget (p := p) n) g (TcrisHom.rankOneModGen n m r hm hr) =
      ((cyclotomicGp g : ℤ_[p]) ^ r) • TcrisHom.rankOneModGen n m r hm hr := by
  ext x
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  change AcrisMod.galAct n g (a • (((p : ℤ_[p]) ^ (n - m)) • AcrisMod.mk n (Acris.tPrim (p := p) ^ r))) =
    ((cyclotomicGp g : ℤ_[p]) ^ r) • (a • (((p : ℤ_[p]) ^ (n - m)) • AcrisMod.mk n (Acris.tPrim (p := p) ^ r)))
  rw [map_smul, map_smul, AcrisMod.galAct_mk, Acris.galAct_tPrim_pow, map_smul,
    smul_smul, smul_smul, smul_smul, smul_smul]
  congr 1
  ring

theorem TcrisHom.smul_rankOneModGen_eq_zero_iff (n m r : ℕ) (hm : m ≤ n) (hr : r < p - 1)
    (b : ℤ_[p]) :
    b • TcrisHom.rankOneModGen (p := p) n m r hm hr = 0 ↔ (p : ℤ_[p]) ^ m ∣ b := by
  constructor
  · intro h0
    have h1 : b • (((p : ℤ_[p]) ^ (n - m)) • AcrisMod.mk (p := p) n (Acris.tPrim (p := p) ^ r)) = 0 := by
      have h := congrArg (fun f : TcrisHom _ _ => f.toLinearMap (1 : ZpMod p m)) h0
      change b • (TcrisHom.rankOneModGen n m r hm hr).toLinearMap (1 : ZpMod p m) = 0 at h
      rwa [TcrisHom.rankOneModGen_apply_one] at h
    rw [smul_smul, mul_comm b, AcrisMod.smul_tPrim_pow_eq_zero_iff n hr] at h1
    have h1' : (p : ℤ_[p]) ^ ((n - m) + m) ∣ (p : ℤ_[p]) ^ (n - m) * b := by
      rwa [Nat.sub_add_cancel hm]
    exact zp_pow_dvd_mul_iff.mp h1'
  · intro hdvd
    ext x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    change b • (a • (((p : ℤ_[p]) ^ (n - m)) • AcrisMod.mk n (Acris.tPrim (p := p) ^ r))) = 0
    rw [smul_smul, smul_smul, AcrisMod.smul_tPrim_pow_eq_zero_iff n hr]
    rcases hdvd with ⟨d, rfl⟩
    refine ⟨d * a, ?_⟩
    have hpow : (p : ℤ_[p]) ^ m * (p : ℤ_[p]) ^ (n - m) = (p : ℤ_[p]) ^ n := by
      rw [← pow_add, Nat.add_sub_of_le hm]
    calc (p : ℤ_[p]) ^ m * d * a * (p : ℤ_[p]) ^ (n - m)
        = (p : ℤ_[p]) ^ m * (p : ℤ_[p]) ^ (n - m) * (d * a) := by ring
      _ = (p : ℤ_[p]) ^ n * (d * a) := by rw [hpow]

theorem TcrisHom.rankOneModGen_ne_zero {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n)
    (r : ℕ) (hr : r < p - 1) :
    TcrisHom.rankOneModGen (p := p) n m r hmn hr ≠ 0 := by
  intro h0
  have h1 : (1 : ℤ_[p]) • TcrisHom.rankOneModGen (p := p) n m r hmn hr = 0 := by
    rw [one_smul]; exact h0
  have hdvd : (p : ℤ_[p]) ^ m ∣ 1 := (TcrisHom.smul_rankOneModGen_eq_zero_iff n m r hmn hr 1).mp h1
  have hp_dvd : (p : ℤ_[p]) ∣ 1 := (dvd_pow_self _ (by omega)).trans hdvd
  have : Fact p.Prime := ⟨hp.out⟩
  have hnorm := PadicInt.isUnit_iff.mp (isUnit_of_dvd_one hp_dvd)
  have hnp : ‖(p : ℤ_[p])‖ = (p : ℝ)⁻¹ := by
    change ‖((p : ℤ_[p]) : ℚ_[p])‖ = (p : ℝ)⁻¹
    simp [Padic.norm_p]
  rw [hnp] at hnorm
  have hlt : ((p : ℝ)⁻¹) < 1 := inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.mpr hp.out.one_lt)
  linarith

/-- Every element of `TcrisHom (FLModule.rankOneMod m r hr) (AcrisModPeriodTarget n)` (for `m ≤ n`)
is a `ℤ_[p]`-multiple of `TcrisHom.rankOneModGen n m r hm hr`. -/
theorem TcrisHom.eq_smul_rankOneModGen (n m r : ℕ) (hm : m ≤ n) (hr : r < p - 1)
    (f : TcrisHom (FLModule.rankOneMod (p := p) m r hr) (AcrisModPeriodTarget (p := p) n)) :
    ∃ b : ℤ_[p], f = b • TcrisHom.rankOneModGen (p := p) n m r hm hr := by
  have h1_fil : f.toLinearMap (1 : ZpMod p m) ∈ AcrisMod.fil (p := p) n r :=
    f.map_fil r (Nat.le_of_lt hr) ⟨(1 : ZpMod p m), by simp [FLModule.rankOneMod], rfl⟩
  have h1_fix : AcrisMod.divFrob (p := p) n r (Nat.le_of_lt hr)
      ⟨f.toLinearMap (1 : ZpMod p m), h1_fil⟩ = f.toLinearMap (1 : ZpMod p m) := by
    have hc := f.comm_divFrob r (Nat.le_of_lt hr) ⟨(1 : ZpMod p m), by simp [FLModule.rankOneMod]⟩
    have hdiv1 : (FLModule.rankOneMod (p := p) m r hr).divFrob r
        ⟨(1 : ZpMod p m), by simp [FLModule.rankOneMod]⟩ = (1 : ZpMod p m) := by
      simp [FLModule.rankOneMod]
    rw [hdiv1] at hc
    exact hc.symm
  obtain ⟨c, hc⟩ := AcrisMod.ker_divFrob_sub_id_tPrim n hr (f.toLinearMap (1 : ZpMod p m)) h1_fil h1_fix
  have hpm : ((p : ℤ_[p]) ^ m) • (f.toLinearMap (1 : ZpMod p m) : AcrisMod (p := p) n) = 0 := by
    have h1 : ((p : ℤ_[p]) ^ m) • (1 : ZpMod p m) = 0 := by
      rw [Algebra.smul_def, mul_one]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    change ((p : ℤ_[p]) ^ m) • f.toLinearMap (1 : ZpMod p m) = 0
    rw [← map_smul, h1, map_zero]
  have hpm' : ((p : ℤ_[p]) ^ m * c) • AcrisMod.mk (p := p) n (Acris.tPrim (p := p) ^ r) = 0 := by
    rw [← smul_smul, ← hc]
    exact hpm
  rw [AcrisMod.smul_tPrim_pow_eq_zero_iff n hr] at hpm'
  have hpm'' : (p : ℤ_[p]) ^ (m + (n - m)) ∣ (p : ℤ_[p]) ^ m * c := by
    rwa [Nat.add_sub_of_le hm]
  rcases zp_pow_dvd_mul_iff.mp hpm'' with ⟨b, rfl⟩
  refine ⟨b, ?_⟩
  ext x
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective (I := Ideal.span {(p : ℤ_[p]) ^ m}) x
  have hmk : (Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ m}) a : ZpMod p m) =
      a • (1 : ZpMod p m) := by
    change Ideal.Quotient.mk _ a = Ideal.Quotient.mk _ a * 1
    rw [mul_one]
  change f.toLinearMap (Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ m}) a) =
    b • (TcrisHom.rankOneModGen (p := p) n m r hm hr).toLinearMap
      (Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ m}) a)
  rw [TcrisHom.rankOneModGen_apply_mk, hmk, map_smul, hc]
  change a • (((p : ℤ_[p]) ^ (n - m) * b) • AcrisMod.mk n (Acris.tPrim (p := p) ^ r)) =
    b • (a • (((p : ℤ_[p]) ^ (n - m)) • AcrisMod.mk n (Acris.tPrim (p := p) ^ r)))
  rw [smul_smul, smul_smul, smul_smul]
  congr 1
  ring

set_option maxHeartbeats 400000 in
/-- **Right-exactness of `T_cris^*(-, A_cris / p^n)` on extensions by `FLModule.rankOneMod m r hr`:**
For any strict short exact sequence `0 → A → E → (ℤ_[p]/p^m)(r) → 0` with `E` `p^n`-torsion and
`m ≤ n`, `TcrisHom.map (AcrisModPeriodTarget n) S.ι` is surjective. -/
theorem TcrisHom.map_surjective_of_rankOneMod {n m r : ℕ} (hm : m ≤ n) (hr : r < p - 1)
    {A E : FLModule ℤ_[p] (RingHom.id ℤ_[p]) p}
    (hE : ∀ e : E.Carrier, p ^ n • e = 0)
    (S : FLModule.StrictShortExact A E (FLModule.rankOneMod (p := p) m r hr)) :
    Function.Surjective (TcrisHom.map (AcrisModPeriodTarget (p := p) n) S.ι) := by
  classical
  intro f
  let P := AcrisModPeriodTarget (p := p) n
  -- Step 1: Pick a filtered lift `e₀ ∈ E.fil r` of `1 ∈ Fil^r (ℤ_[p]/p^m)(r)`.
  have h1 : (1 : ZpMod p m) ∈ Submodule.map S.π.toLinearMap (E.fil r) := by
    rw [S.strict_π r]; simp [FLModule.rankOneMod]
  rcases h1 with ⟨e₀, he₀_fil, he₀_π⟩
  -- Step 2: Extract `a₀ ∈ A` with `S.ι a₀ = E.divFrob r e₀ - e₀`.
  have hdiff_ker : E.divFrob r ⟨e₀, he₀_fil⟩ - e₀ ∈ LinearMap.ker S.π.toLinearMap := by
    rw [LinearMap.mem_ker, map_sub, S.π.comm_divFrob r ⟨e₀, he₀_fil⟩]
    have hsub : (⟨S.π.toLinearMap e₀, S.π.map_fil r ⟨e₀, he₀_fil, rfl⟩⟩ :
        (FLModule.rankOneMod (p := p) m r hr).fil r) = ⟨(1 : ZpMod p m), by simp [FLModule.rankOneMod]⟩ :=
      Subtype.ext he₀_π
    rw [hsub]
    have h1f : (FLModule.rankOneMod (p := p) m r hr).divFrob r
        ⟨(1 : ZpMod p m), by simp [FLModule.rankOneMod]⟩ = (1 : ZpMod p m) := by
      simp [FLModule.rankOneMod]
    rw [h1f, he₀_π, sub_self]
  rw [← S.exact] at hdiff_ker
  rcases hdiff_ker with ⟨a₀, ha₀⟩
  -- Step 3: Extract `a₁ ∈ A.fil r` with `S.ι a₁ = p^m • e₀`.
  have hpm_mem : p ^ m • e₀ ∈ E.fil r ⊓ LinearMap.range S.ι.toLinearMap := by
    refine ⟨?_, ?_⟩
    · have h := Submodule.smul_mem (E.fil r) ((p ^ m : ℕ) : ℤ_[p]) he₀_fil
      rwa [Nat.cast_smul_eq_nsmul] at h
    · change p ^ m • e₀ ∈ LinearMap.range S.ι.toLinearMap
      rw [S.exact, LinearMap.mem_ker, map_nsmul, he₀_π]
      exact FLModule.rankOneMod_pm_torsion m r hr (1 : ZpMod p m)
  rw [← S.strict_ι r] at hpm_mem
  rcases hpm_mem with ⟨a₁, ha₁_fil, ha₁⟩
  -- Step 4: Solve `φ_r(x₁) - x₁ = f(a₀)` in `P.fil r` and adjust by a multiple of `tPrim^r`
  -- so that `p^m • x₀ = f(a₁)`.
  obtain ⟨x₁, hx₁⟩ := AcrisModPeriodTarget.fundExactSurj n r hr (f.toLinearMap a₀)
  have hfa₁_fil : f.toLinearMap a₁ ∈ P.fil r :=
    f.map_fil r (Nat.le_of_lt hr) ⟨a₁, ha₁_fil, rfl⟩
  let y : P.fil r := ((p : ℤ_[p]) ^ m) • x₁ - ⟨f.toLinearMap a₁, hfa₁_fil⟩
  have hy_fix : AcrisMod.divFrob (p := p) n r (Nat.le_of_lt hr) y = y.1 := by
    have hcomm_a : A.divFrob r ⟨a₁, ha₁_fil⟩ - a₁ = p ^ m • a₀ := by
      apply S.inj
      rw [map_sub, S.ι.comm_divFrob r ⟨a₁, ha₁_fil⟩, map_nsmul, ha₀, smul_sub]
      have hsub : (⟨S.ι.toLinearMap a₁, S.ι.map_fil r ⟨a₁, ha₁_fil, rfl⟩⟩ : E.fil r) =
          p ^ m • ⟨e₀, he₀_fil⟩ := Subtype.ext ha₁
      rw [hsub, map_nsmul, ha₁]
    have hdiv_y : P.divFrob r (Nat.le_of_lt hr) y - y.1 =
        (p : ℤ_[p]) ^ m • (P.divFrob r (Nat.le_of_lt hr) x₁ - x₁.1) -
          (P.divFrob r (Nat.le_of_lt hr) ⟨f.toLinearMap a₁, hfa₁_fil⟩ - f.toLinearMap a₁) := by
      change P.divFrob r (Nat.le_of_lt hr) (((p : ℤ_[p]) ^ m) • x₁ - ⟨f.toLinearMap a₁, hfa₁_fil⟩) -
          (((p : ℤ_[p]) ^ m) • x₁.1 - f.toLinearMap a₁) = _
      rw [map_sub, map_smul, smul_sub]
      abel
    have hfa₁_div : P.divFrob r (Nat.le_of_lt hr) ⟨f.toLinearMap a₁, hfa₁_fil⟩ =
        f.toLinearMap (A.divFrob r ⟨a₁, ha₁_fil⟩) := (f.comm_divFrob r (Nat.le_of_lt hr) ⟨a₁, ha₁_fil⟩).symm
    have h0 : P.divFrob r (Nat.le_of_lt hr) y - y.1 = 0 := by
      rw [hdiv_y, hx₁, hfa₁_div, ← map_sub, hcomm_a, map_nsmul, ← Nat.cast_smul_eq_nsmul ℤ_[p],
        Nat.cast_pow, sub_self]
    exact sub_eq_zero.mp h0
  obtain ⟨c, hc⟩ := AcrisMod.ker_divFrob_sub_id_tPrim n hr y.1 y.2 hy_fix
  have ha₁_tors : p ^ (n - m) • a₁ = 0 := by
    apply S.inj
    rw [map_nsmul, map_zero, ha₁, ← mul_nsmul', ← pow_add, Nat.sub_add_cancel hm]
    exact hE e₀
  have hy_tors : ((p : ℤ_[p]) ^ (n - m)) • (y.1 : AcrisMod (p := p) n) = 0 := by
    have hfa₁_tors : ((p : ℤ_[p]) ^ (n - m)) • f.toLinearMap a₁ = 0 := by
      rw [← map_smul, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul ℤ_[p], ha₁_tors, map_zero]
    have hpn_x : ((p : ℤ_[p]) ^ n) • (x₁.1 : AcrisMod (p := p) n) = 0 := by
      let u0 : AcrisMod (p := p) n := x₁.1
      obtain ⟨u, hu⟩ := Ideal.Quotient.mk_surjective u0
      change ((p : ℤ_[p]) ^ n) • u0 = 0
      rw [← hu, Algebra.smul_def, map_pow, map_natCast]
      have hp0 : (p : AcrisMod (p := p) n) ^ n = 0 := by
        change AcrisMod.mk n ((p : Acris (p := p)) ^ n) = 0
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
      rw [hp0, zero_mul]
    change ((p : ℤ_[p]) ^ (n - m)) • (((p : ℤ_[p]) ^ m) • x₁.1 - f.toLinearMap a₁) = 0
    rw [smul_sub, smul_smul, ← pow_add, Nat.sub_add_cancel hm, hfa₁_tors, sub_zero]
    exact hpn_x
  have hy_tors' : ((p : ℤ_[p]) ^ (n - m) * c) • AcrisMod.mk (p := p) n (Acris.tPrim (p := p) ^ r) = 0 := by
    rw [← smul_smul, ← hc]
    exact hy_tors
  rw [AcrisMod.smul_tPrim_pow_eq_zero_iff n hr] at hy_tors'
  have hy_tors'' : (p : ℤ_[p]) ^ ((n - m) + m) ∣ (p : ℤ_[p]) ^ (n - m) * c := by
    rwa [Nat.sub_add_cancel hm]
  rcases zp_pow_dvd_mul_iff.mp hy_tors'' with ⟨b, hb_eq⟩
  let tMod : P.fil r :=
    ⟨AcrisMod.mk n (Acris.tPrim (p := p) ^ r),
      Ideal.mem_map_of_mem (AcrisMod.mk (p := p) n).toRingHom (Acris.tPrim_pow_mem_pdFil r)⟩
  have htMod_fix : P.divFrob r (Nat.le_of_lt hr) tMod = tMod.1 := by
    change AcrisMod.divFrob (p := p) n r (Nat.le_of_lt hr)
        ⟨AcrisMod.mk n (Acris.tPrim (p := p) ^ r),
          Ideal.mem_map_of_mem (AcrisMod.mk (p := p) n).toRingHom (Acris.tPrim_pow_mem_pdFil r)⟩ =
      AcrisMod.mk n (Acris.tPrim (p := p) ^ r)
    rw [AcrisMod.divFrob_mk n r (Nat.le_of_lt hr)
      ⟨Acris.tPrim (p := p) ^ r, Acris.tPrim_pow_mem_pdFil r⟩,
      Acris.divFrob_tPrim_pow r (Nat.le_of_lt hr)]
  let x₀ : P.fil r := x₁ - b • tMod
  have hx₀_frob : P.divFrob r (Nat.le_of_lt hr) x₀ - x₀.1 = f.toLinearMap a₀ := by
    change P.divFrob r (Nat.le_of_lt hr) (x₁ - b • tMod) - (x₁.1 - b • tMod.1) = f.toLinearMap a₀
    rw [map_sub, map_smul, htMod_fix]
    calc P.divFrob r (Nat.le_of_lt hr) x₁ - b • tMod.1 - (x₁.1 - b • tMod.1)
        = P.divFrob r (Nat.le_of_lt hr) x₁ - x₁.1 := by abel
      _ = f.toLinearMap a₀ := hx₁
  have hx₀_pm : ((p : ℤ_[p]) ^ m) • x₀.1 = f.toLinearMap a₁ := by
    let x1v : AcrisMod (p := p) n := x₁.1
    let fa1v : AcrisMod (p := p) n := f.toLinearMap a₁
    change ((p : ℤ_[p]) ^ m) • (x₁.1 - b • tMod.1) = f.toLinearMap a₁
    rw [smul_sub, smul_smul]
    change ((p : ℤ_[p]) ^ m) • x1v -
        ((p : ℤ_[p]) ^ m * b) • AcrisMod.mk (p := p) n (Acris.tPrim (p := p) ^ r) = fa1v
    rw [← hb_eq, ← hc]
    change ((p : ℤ_[p]) ^ m) • x1v - (((p : ℤ_[p]) ^ m) • x1v - fa1v) = fa1v
    abel
  -- Step 5: Every `e : E.Carrier` decomposes as `S.ι a + c • e₀` with `f(a) + c • x₀` independent
  -- of the choice of `(a, c)`.
  have hdecomp : ∀ e : E.Carrier, ∃ (a : A.Carrier) (c : ℤ_[p]), e = S.ι.toLinearMap a + c • e₀ := by
    intro e
    obtain ⟨c, hc_eq⟩ := Ideal.Quotient.mk_surjective (S.π.toLinearMap e)
    have hker : e - c • e₀ ∈ LinearMap.ker S.π.toLinearMap := by
      rw [LinearMap.mem_ker, map_sub, map_smul, he₀_π, ← hc_eq]
      have h1 : c • (1 : ZpMod p m) = Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ m}) c := by
        change Ideal.Quotient.mk _ c * 1 = _; rw [mul_one]
      rw [h1, sub_self]
    rw [← S.exact] at hker
    rcases hker with ⟨a, ha⟩
    exact ⟨a, c, by rw [ha, sub_add_cancel]⟩
  have hwell : ∀ {a a' : A.Carrier} {c c' : ℤ_[p]},
      S.ι.toLinearMap a + c • e₀ = S.ι.toLinearMap a' + c' • e₀ →
      f.toLinearMap a + c • x₀.1 = f.toLinearMap a' + c' • x₀.1 := by
    intro a a' c c' h
    have hπ : S.π.toLinearMap (S.ι.toLinearMap a + c • e₀) =
        S.π.toLinearMap (S.ι.toLinearMap a' + c' • e₀) := congrArg S.π.toLinearMap h
    have hπι : ∀ z : A.Carrier, S.π.toLinearMap (S.ι.toLinearMap z) = 0 := fun z =>
      LinearMap.mem_ker.mp (S.exact ▸ ⟨z, rfl⟩)
    rw [map_add, map_add, hπι, hπι, zero_add, zero_add, map_smul, map_smul, he₀_π] at hπ
    have hmk_eq : Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ m}) c =
        Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ m}) c' := by
      simpa [Algebra.smul_def, mul_one] using hπ
    have hdvd : (p : ℤ_[p]) ^ m ∣ c - c' := by
      rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, hmk_eq, sub_self]
    rcases hdvd with ⟨d, hd⟩
    have ha_diff : a' - a = d • a₁ := by
      apply S.inj
      rw [map_sub, map_smul, ha₁, ← Nat.cast_smul_eq_nsmul ℤ_[p], Nat.cast_pow, smul_smul,
        mul_comm d, ← hd, sub_smul]
      have h1 : S.ι.toLinearMap a' - S.ι.toLinearMap a = c • e₀ - c' • e₀ := by
        rw [sub_eq_sub_iff_add_eq_add, add_comm (c • e₀) _]
        exact h.symm
      exact h1
    have hsub0 : (f.toLinearMap a' + c' • x₀.1) - (f.toLinearMap a + c • x₀.1) = 0 := by
      calc (f.toLinearMap a' + c' • x₀.1) - (f.toLinearMap a + c • x₀.1)
          = f.toLinearMap (a' - a) - (c - c') • x₀.1 := by rw [map_sub, sub_smul]; abel
        _ = f.toLinearMap (d • a₁) - ((p : ℤ_[p]) ^ m * d) • x₀.1 := by rw [ha_diff, hd]
        _ = d • f.toLinearMap a₁ - d • (((p : ℤ_[p]) ^ m) • x₀.1) := by
              rw [map_smul, mul_comm, mul_smul]
        _ = 0 := by rw [hx₀_pm, sub_self]
    exact (sub_eq_zero.mp hsub0).symm
  -- Step 6: Define `gLin : E →ₗ[ℤ_[p]] P` and verify `map_fil`, `comm_divFrob`, and `g ∘ S.ι = f`.
  let gFun : E.Carrier → P.Carrier := fun e =>
    let h := hdecomp e
    f.toLinearMap h.choose + h.choose_spec.choose • x₀.1
  have hg_val : ∀ (a : A.Carrier) (c : ℤ_[p]),
      gFun (S.ι.toLinearMap a + c • e₀) = f.toLinearMap a + c • x₀.1 := fun a c => by
    dsimp only [gFun]
    exact hwell (hdecomp (S.ι.toLinearMap a + c • e₀)).choose_spec.choose_spec.symm
  let gLin : E.Carrier →ₗ[ℤ_[p]] P.Carrier :=
    { toFun := gFun
      map_add' := fun e₁ e₂ => by
        obtain ⟨a₁', c₁, rfl⟩ := hdecomp e₁
        obtain ⟨a₂', c₂, rfl⟩ := hdecomp e₂
        have hsum : (S.ι.toLinearMap a₁' + c₁ • e₀) + (S.ι.toLinearMap a₂' + c₂ • e₀) =
            S.ι.toLinearMap (a₁' + a₂') + (c₁ + c₂) • e₀ := by
          rw [map_add, add_smul]; abel
        rw [hsum, hg_val, hg_val, hg_val, map_add, add_smul]; abel
      map_smul' := fun r' e => by
        obtain ⟨a', c', rfl⟩ := hdecomp e
        have hsmul : r' • (S.ι.toLinearMap a' + c' • e₀) =
            S.ι.toLinearMap (r' • a') + (r' * c') • e₀ := by
          rw [smul_add, map_smul, mul_smul]
        simp only [RingHom.id_apply]
        rw [hsmul, hg_val, hg_val, map_smul, smul_add, mul_smul] }
  have hg_ι : ∀ a : A.Carrier, gLin (S.ι.toLinearMap a) = f.toLinearMap a := fun a => by
    change gFun (S.ι.toLinearMap a) = f.toLinearMap a
    have h1 := hg_val a 0
    simpa using h1
  have hg_e0 : gLin e₀ = x₀.1 := by
    change gFun e₀ = x₀.1
    have h1 := hg_val 0 1
    simpa using h1
  have hg_fil : ∀ (j : ℕ), j ≤ p - 1 → Submodule.map gLin (E.fil j) ≤ P.fil j := by
    intro j hj
    rintro _ ⟨e, he, rfl⟩
    by_cases hjr : j ≤ r
    · obtain ⟨a, c, rfl⟩ := hdecomp e
      have ha_mem : S.ι.toLinearMap a ∈ E.fil j ⊓ LinearMap.range S.ι.toLinearMap :=
        ⟨by
          have hsub : S.ι.toLinearMap a = (S.ι.toLinearMap a + c • e₀) - c • e₀ := by abel
          rw [hsub]
          exact Submodule.sub_mem _ he (Submodule.smul_mem _ c (E.fil_antitone hjr he₀_fil)),
         ⟨a, rfl⟩⟩
      rw [← S.strict_ι j] at ha_mem
      rcases ha_mem with ⟨a', ha'_fil, ha'eq⟩
      have ha_fil : a ∈ A.fil j := S.inj ha'eq ▸ ha'_fil
      rw [show gLin (S.ι.toLinearMap a + c • e₀) = f.toLinearMap a + c • x₀.1 from hg_val a c]
      exact Submodule.add_mem _ (f.map_fil j hj ⟨a, ha_fil, rfl⟩)
        (Submodule.smul_mem _ c (P.fil_antitone hjr x₀.2))
    · have hπ0 : S.π.toLinearMap e = 0 := by
        have hmem := S.π.map_fil j ⟨e, he, rfl⟩
        simp only [FLModule.rankOneMod, hjr, ↓reduceIte, Submodule.mem_bot] at hmem
        exact hmem
      have he_range : e ∈ E.fil j ⊓ LinearMap.range S.ι.toLinearMap :=
        ⟨he, S.exact.symm ▸ LinearMap.mem_ker.mpr hπ0⟩
      rw [← S.strict_ι j] at he_range
      rcases he_range with ⟨a, ha_fil, rfl⟩
      rw [hg_ι a]
      exact f.map_fil j hj ⟨a, ha_fil, rfl⟩
  have hg_divFrob_e0 : ∀ (k j : ℕ) (hjk : j + k = r) (hj : j ≤ p - 1),
      gLin (E.divFrob j ⟨e₀, E.fil_antitone (by omega) he₀_fil⟩) =
        P.divFrob j hj ⟨x₀.1, P.fil_antitone (by omega) x₀.2⟩ := by
    intro k
    induction k with
    | zero =>
      intro j hjk hj
      have hjr' : j = r := by omega
      subst hjr'
      have he_eq : E.divFrob j ⟨e₀, he₀_fil⟩ = S.ι.toLinearMap a₀ + e₀ := by
        rw [ha₀, sub_add_cancel]
      rw [he_eq, map_add, hg_ι, hg_e0, ← hx₀_frob, sub_add_cancel]
    | succ k ih =>
      intro j hjk hj
      have hM_succ := E.divFrob_succ j ⟨e₀, E.fil_antitone (by omega) he₀_fil⟩
      have hP_succ := P.divFrob_succ j (by omega) ⟨x₀.1, P.fil_antitone (by omega) x₀.2⟩
      rw [hM_succ, map_nsmul, hP_succ]
      congr 1
      exact ih (j + 1) (by omega) (by omega)
  refine ⟨{
    toLinearMap := gLin
    map_fil := hg_fil
    comm_divFrob := fun j hj e => by
      by_cases hjr : j ≤ r
      · obtain ⟨a, c, he_eq⟩ := hdecomp e.1
        have ha_mem : S.ι.toLinearMap a ∈ E.fil j ⊓ LinearMap.range S.ι.toLinearMap :=
          ⟨by
            have hsub : S.ι.toLinearMap a = e.1 - c • e₀ := by rw [he_eq]; abel
            rw [hsub]
            exact Submodule.sub_mem _ e.2 (Submodule.smul_mem _ c (E.fil_antitone hjr he₀_fil)),
           ⟨a, rfl⟩⟩
        rw [← S.strict_ι j] at ha_mem
        rcases ha_mem with ⟨a', ha'_fil, ha'eq⟩
        have ha_fil : a ∈ A.fil j := S.inj ha'eq ▸ ha'_fil
        have he_sub : e = ⟨S.ι.toLinearMap a, S.ι.map_fil j ⟨a, ha_fil, rfl⟩⟩ +
            c • ⟨e₀, E.fil_antitone hjr he₀_fil⟩ := Subtype.ext he_eq
        rw [he_sub, map_add, map_smul, map_add, map_smul, ← S.ι.comm_divFrob j ⟨a, ha_fil⟩,
          hg_ι, f.comm_divFrob j hj ⟨a, ha_fil⟩, hg_divFrob_e0 (r - j) j (by omega) hj]
        have hP_sub : (⟨gLin (S.ι.toLinearMap a + c • e₀),
            hg_fil j hj ⟨e.1, e.2, congrArg gLin he_eq⟩⟩ : P.fil j) =
            ⟨f.toLinearMap a, f.map_fil j hj ⟨a, ha_fil, rfl⟩⟩ +
            c • ⟨x₀.1, P.fil_antitone hjr x₀.2⟩ := by
          apply Subtype.ext
          exact hg_val a c
        change P.divFrob j hj ⟨f.toLinearMap a, _⟩ +
            c • P.divFrob j hj ⟨x₀.1, _⟩ =
          P.divFrob j hj ⟨gLin (S.ι.toLinearMap a + c • e₀), _⟩
        rw [hP_sub, map_add, map_smul]
      · have hπ0 : S.π.toLinearMap e.1 = 0 := by
          have hmem := S.π.map_fil j ⟨e.1, e.2, rfl⟩
          simp only [FLModule.rankOneMod, hjr, ↓reduceIte, Submodule.mem_bot] at hmem
          exact hmem
        have he_range : e.1 ∈ E.fil j ⊓ LinearMap.range S.ι.toLinearMap :=
          ⟨e.2, S.exact.symm ▸ LinearMap.mem_ker.mpr hπ0⟩
        rw [← S.strict_ι j] at he_range
        rcases he_range with ⟨a, ha_fil, hae⟩
        have he_sub : e = ⟨S.ι.toLinearMap a, S.ι.map_fil j ⟨a, ha_fil, rfl⟩⟩ := Subtype.ext hae.symm
        rw [he_sub, ← S.ι.comm_divFrob j ⟨a, ha_fil⟩, hg_ι, f.comm_divFrob j hj ⟨a, ha_fil⟩]
        congr 1
        apply Subtype.ext
        exact (hg_ι a).symm
  }, ?_⟩
  ext a
  exact hg_ι a

/-- Inductive predicate asserting that a `p^n`-torsion Fontaine–Laffaille module `B` over
`(ℤ_[p], id, p)` admits a finite dévissage by torsion rank-1 modules `FLModule.rankOneMod m r hr`
(`m ≤ n`, `0 ≤ r < p - 1`). -/
inductive FLModule.HasTorsionRankOneDevissage (n : ℕ) :
    FLModule.{0, 0} ℤ_[p] (RingHom.id ℤ_[p]) p → Prop
  | zero (B : FLModule.{0, 0} ℤ_[p] (RingHom.id ℤ_[p]) p) (h : Subsingleton B.Carrier) :
      FLModule.HasTorsionRankOneDevissage n B
  | rankOneMod (m r : ℕ) (hm : m ≤ n) (hr : r < p - 1)
      (B : FLModule.{0, 0} ℤ_[p] (RingHom.id ℤ_[p]) p)
      (e : FLModule.Iso B (FLModule.rankOneMod (p := p) m r hr)) :
      FLModule.HasTorsionRankOneDevissage n B
  | ext {B₁ B B₂ : FLModule.{0, 0} ℤ_[p] (RingHom.id ℤ_[p]) p}
      (SB : FLModule.StrictShortExact B₁ B B₂)
      (h₁ : FLModule.HasTorsionRankOneDevissage n B₁)
      (h₂ : FLModule.HasTorsionRankOneDevissage n B₂) :
      FLModule.HasTorsionRankOneDevissage n B

/-- **Right-Exactness of `T_cris^*(-, A_cris / p^n)` under Torsion Rank-1 Dévissage:** -/
theorem TcrisHom.map_surjective_acrisMod_of_torsionDevissage (n : ℕ)
    {B : FLModule.{0, 0} ℤ_[p] (RingHom.id ℤ_[p]) p}
    (hB : FLModule.HasTorsionRankOneDevissage (p := p) n B) :
    ∀ {A E : FLModule.{0, 0} ℤ_[p] (RingHom.id ℤ_[p]) p}
      (_hE : ∀ e : E.Carrier, p ^ n • e = 0)
      (S : FLModule.StrictShortExact A E B),
      Function.Surjective (TcrisHom.map (AcrisModPeriodTarget (p := p) n) S.ι) := by
  induction hB with
  | zero B hsub =>
    intro A E _ S
    exact TcrisHom.map_surjective_of_devissage (AcrisModPeriodTarget (p := p) n)
      (AcrisModPeriodTarget.fundExactSurj n) (FLModule.HasRankOneDevissage.zero B hsub) S
  | rankOneMod m r hm hr B e =>
    intro A E hE S
    exact TcrisHom.map_surjective_of_rankOneMod hm hr hE (S.compIsoRight e)
  | ext SB _ _ ih₁ ih₂ =>
    intro A E hE S f
    have hPreE : ∀ x : (FLModule.preimageFL S SB).Carrier, p ^ n • x = 0 :=
      fun x => Subtype.ext (hE x.1)
    obtain ⟨f₁, hf₁⟩ := ih₁ hPreE (FLModule.preimage_sse_left S SB) f
    obtain ⟨g, hg⟩ := ih₂ hE (FLModule.preimage_sse_right S SB) f₁
    refine ⟨g, ?_⟩
    ext a
    have h1 := congrArg (fun h : TcrisHom A _ => h.toLinearMap a) hf₁
    have h2 := congrArg (fun h : TcrisHom (FLModule.preimageFL S SB) _ =>
      h.toLinearMap ((FLModule.preimage_sse_left S SB).ι.toLinearMap a)) hg
    exact h2.trans h1

/-- **Short-Exactness of `T_cris^*(-, A_cris / p^n)` under Torsion Rank-1 Dévissage:** -/
theorem TcrisHom.shortExact_acrisMod_of_torsionDevissage (n : ℕ)
    {A E B : FLModule.{0, 0} ℤ_[p] (RingHom.id ℤ_[p]) p}
    (hE : ∀ e : E.Carrier, p ^ n • e = 0)
    (S : FLModule.StrictShortExact A E B)
    (hB : FLModule.HasTorsionRankOneDevissage (p := p) n B) :
    Function.Injective (TcrisHom.map (AcrisModPeriodTarget (p := p) n) S.π) ∧
    Set.range (TcrisHom.map (AcrisModPeriodTarget (p := p) n) S.π) =
      {f : TcrisHom E (AcrisModPeriodTarget (p := p) n) |
        TcrisHom.map (AcrisModPeriodTarget (p := p) n) S.ι f = 0} ∧
    Function.Surjective (TcrisHom.map (AcrisModPeriodTarget (p := p) n) S.ι) :=
  ⟨TcrisHom.map_injective_of_strictShortExact (AcrisModPeriodTarget (p := p) n) S,
   TcrisHom.range_eq_ker_of_strictShortExact (AcrisModPeriodTarget (p := p) n) S,
   TcrisHom.map_surjective_acrisMod_of_torsionDevissage n hB hE S⟩

end TorsionRankOne

/-! ### Section 4: Faithfulness of `T_cris^*(-, A_cris / p^n)` on Morphisms -/

section Faithfulness

/-- The ideal `(p) ⊆ ℤ_[p]` is maximal (since `ℤ_[p]` is a DVR with uniformizer `p`). -/
lemma padicInt_span_p_isMaximal : (Ideal.span {(p : ℤ_[p])}).IsMaximal := by
  have : Fact p.Prime := ⟨hp.out⟩
  rw [Ideal.isMaximal_iff]
  constructor
  · intro h1
    rw [Ideal.mem_span_singleton] at h1
    have hnorm := PadicInt.isUnit_iff.mp (isUnit_of_dvd_one h1)
    have hnp : ‖(p : ℤ_[p])‖ = (p : ℝ)⁻¹ := by
      change ‖((p : ℤ_[p]) : ℚ_[p])‖ = (p : ℝ)⁻¹
      simp [Padic.norm_p]
    rw [hnp] at hnorm
    have hlt : ((p : ℝ)⁻¹) < 1 := inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.mpr hp.out.one_lt)
    linarith
  · intro J x hle hx_not hxJ
    have hnot_dvd : ¬ ((p : ℤ_[p]) ∣ x) := fun hd => hx_not (Ideal.mem_span_singleton.mpr hd)
    have hx_unit : IsUnit x := by
      by_contra hnu
      have hlt : ‖x‖ < 1 := lt_of_le_of_ne (PadicInt.norm_le_one x)
        (fun h1 => hnu (PadicInt.isUnit_iff.mpr h1))
      by_cases hx0 : x = 0
      · subst hx0; exact hnot_dvd (dvd_zero _)
      · have hval_pos : 1 ≤ PadicInt.valuation x := by
          have hval_eq : ‖(x : ℚ_[p])‖ = (p : ℝ) ^ (-(PadicInt.valuation x : ℤ)) := by
            rw [← PadicInt.norm_def, PadicInt.norm_eq_zpow_neg_valuation hx0]
          rw [PadicInt.norm_def, hval_eq] at hlt
          by_contra hlt1
          push Not at hlt1
          have hv0 : PadicInt.valuation x = 0 := by omega
          rw [hv0] at hlt
          simp at hlt
        have hnorm_le : ‖(x : ℚ_[p])‖ ≤ (p : ℝ) ^ (-(1 : ℤ)) := by
          rw [← PadicInt.norm_def, PadicInt.norm_eq_zpow_neg_valuation hx0]
          exact zpow_le_zpow_right₀ (Nat.one_le_cast.mpr hp.out.one_lt.le) (by omega)
        have hmem := (PadicInt.norm_le_pow_iff_mem_span_pow x 1).mp (by simpa using hnorm_le)
        exact hnot_dvd (by simpa [pow_one, Ideal.mem_span_singleton] using hmem)
    rcases hx_unit.exists_left_inv with ⟨xinv, hxinv⟩
    rw [← hxinv]
    exact J.mul_mem_left xinv hxJ

/-- **Nonvanishing of `T_cris^*(-, A_cris / p^n)` under `HasRankOneDevissage`:**
if `M` is nontrivial and admits a rank-1 dévissage, then `TcrisHom M (AcrisModPeriodTarget n)`
is nontrivial for every `n ≥ 1`. -/
theorem TcrisHom.nontrivial_of_devissage {n : ℕ} (hn : 1 ≤ n)
    {M : FLModule.{0, 0} ℤ_[p] (RingHom.id ℤ_[p]) p}
    (hM : FLModule.HasRankOneDevissage M)
    (hne : Nontrivial M.Carrier) :
    Nontrivial (TcrisHom M (AcrisModPeriodTarget (p := p) n)) := by
  induction hM with
  | zero B hsub =>
    exact absurd hne (not_nontrivial_iff_subsingleton.mpr hsub)
  | rankOne r hr B f g hfg _ =>
    refine ⟨⟨TcrisHom.map (AcrisModPeriodTarget (p := p) n) f (TcrisHom.rankOneGen n r hr), 0, ?_⟩⟩
    intro h0
    apply TcrisHom.rankOneGen_ne_zero hn r hr
    ext x
    have h1 := congrArg (fun h : TcrisHom B _ => h.toLinearMap (g.toLinearMap x)) h0
    change (TcrisHom.rankOneGen n r hr).toLinearMap (f.toLinearMap (g.toLinearMap x)) = 0 at h1
    rwa [hfg x] at h1
  | @ext B₁ B B₂ SB h₁ h₂ ih₁ ih₂ =>
    by_cases hB₂ : Nontrivial B₂.Carrier
    · obtain ⟨f₁, f₂, hne'⟩ := ih₂ hB₂
      exact ⟨⟨TcrisHom.map _ SB.π f₁, TcrisHom.map _ SB.π f₂,
        fun h => hne' (TcrisHom.map_injective_of_strictShortExact _ SB h)⟩⟩
    · rw [not_nontrivial_iff_subsingleton] at hB₂
      have hB₁ : Nontrivial B₁.Carrier := by
        obtain ⟨x, y, hxy⟩ := hne
        have hker : x - y ∈ LinearMap.ker SB.π.toLinearMap := by
          rw [LinearMap.mem_ker]; exact Subsingleton.elim _ _
        rw [← SB.exact] at hker
        rcases hker with ⟨a, ha⟩
        refine ⟨⟨a, 0, fun ha0 => hxy (sub_eq_zero.mp ?_)⟩⟩
        rw [← ha, ha0, map_zero]
      obtain ⟨f₁, f₂, hne'⟩ := ih₁ hB₁
      have hsurj := TcrisHom.map_surjective_acrisMod_of_devissage n SB h₂
      obtain ⟨g₁, hg₁⟩ := hsurj f₁
      obtain ⟨g₂, hg₂⟩ := hsurj f₂
      exact ⟨⟨g₁, g₂, fun h => hne' (by rw [← hg₁, ← hg₂, h])⟩⟩

/-- **Nonvanishing of `T_cris^*(-, A_cris / p^n)` under `HasTorsionRankOneDevissage n`:**
if `M` is nontrivial, `p^n`-torsion, and admits a torsion rank-1 dévissage, then
`TcrisHom M (AcrisModPeriodTarget n)` is nontrivial. -/
theorem TcrisHom.nontrivial_of_torsionDevissage {n : ℕ}
    {M : FLModule.{0, 0} ℤ_[p] (RingHom.id ℤ_[p]) p}
    (hM : FLModule.HasTorsionRankOneDevissage (p := p) n M)
    (hM_tors : ∀ x : M.Carrier, p ^ n • x = 0)
    (hne : Nontrivial M.Carrier) :
    Nontrivial (TcrisHom M (AcrisModPeriodTarget (p := p) n)) := by
  induction hM with
  | zero B hsub =>
    exact absurd hne (not_nontrivial_iff_subsingleton.mpr hsub)
  | rankOneMod m r hm hr B e =>
    have hm1 : 1 ≤ m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      subst hm0
      obtain ⟨x, y, hxy⟩ := hne
      apply hxy
      apply e.hom_bijective.1
      have hsub : Subsingleton (ZpMod p 0) := by
        constructor
        intro a b
        obtain ⟨a', rfl⟩ := Ideal.Quotient.mk_surjective a
        obtain ⟨b', rfl⟩ := Ideal.Quotient.mk_surjective b
        rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, pow_zero]
        exact one_dvd _
      exact Subsingleton.elim _ _
    refine ⟨⟨TcrisHom.map (AcrisModPeriodTarget (p := p) n) e.hom
      (TcrisHom.rankOneModGen n m r hm hr), 0, ?_⟩⟩
    intro h0
    apply TcrisHom.rankOneModGen_ne_zero hm1 hm r hr
    ext x
    have h1 := congrArg (fun h : TcrisHom B _ => h.toLinearMap (e.inv.toLinearMap x)) h0
    change (TcrisHom.rankOneModGen n m r hm hr).toLinearMap
      (e.hom.toLinearMap (e.inv.toLinearMap x)) = 0 at h1
    have hinv := congrArg (fun f : FLModule.Hom _ _ => f.toLinearMap x) e.hom_inv
    change e.hom.toLinearMap (e.inv.toLinearMap x) = x at hinv
    rwa [hinv] at h1
  | @ext B₁ B B₂ SB h₁ h₂ ih₁ ih₂ =>
    by_cases hB₂ : Nontrivial B₂.Carrier
    · have hB₂_tors : ∀ y : B₂.Carrier, p ^ n • y = 0 := fun y => by
        obtain ⟨e, rfl⟩ := SB.surj y
        rw [← map_nsmul, hM_tors e, map_zero]
      obtain ⟨f₁, f₂, hne'⟩ := ih₂ hB₂_tors hB₂
      exact ⟨⟨TcrisHom.map _ SB.π f₁, TcrisHom.map _ SB.π f₂,
        fun h => hne' (TcrisHom.map_injective_of_strictShortExact _ SB h)⟩⟩
    · rw [not_nontrivial_iff_subsingleton] at hB₂
      have hB₁_tors : ∀ a : B₁.Carrier, p ^ n • a = 0 := fun a => by
        apply SB.inj
        rw [map_nsmul, map_zero, hM_tors]
      have hB₁ : Nontrivial B₁.Carrier := by
        obtain ⟨x, y, hxy⟩ := hne
        have hker : x - y ∈ LinearMap.ker SB.π.toLinearMap := by
          rw [LinearMap.mem_ker]; exact Subsingleton.elim _ _
        rw [← SB.exact] at hker
        rcases hker with ⟨a, ha⟩
        refine ⟨⟨a, 0, fun ha0 => hxy (sub_eq_zero.mp ?_)⟩⟩
        rw [← ha, ha0, map_zero]
      obtain ⟨f₁, f₂, hne'⟩ := ih₁ hB₁_tors hB₁
      have hsurj := TcrisHom.map_surjective_acrisMod_of_torsionDevissage n h₂ hM_tors SB
      obtain ⟨g₁, hg₁⟩ := hsurj f₁
      obtain ⟨g₂, hg₂⟩ := hsurj f₂
      exact ⟨⟨g₁, g₂, fun h => hne' (by rw [← hg₁, ← hg₂, h])⟩⟩

/-- The cokernel `N / im(u)` of a strict morphism `u : FLModule.Hom M N` over `(R, id, p)` as an
`FLModule R id p`. -/
def FLModule.cokerOfStrict {R : Type*} [CommRing R] {q : ℕ}
    {M N : FLModule R (RingHom.id R) q}
    (u : FLModule.Hom M N)
    (hu_strict : ∀ i : ℕ, Submodule.map u.toLinearMap (M.fil i) =
      N.fil i ⊓ LinearMap.range u.toLinearMap) :
    FLModule R (RingHom.id R) q where
  Carrier := N.Carrier ⧸ LinearMap.range u.toLinearMap
  fil i := Submodule.map (LinearMap.range u.toLinearMap).mkQ (N.fil i)
  fil_zero := by
    rw [N.fil_zero, Submodule.map_top, LinearMap.range_eq_top.mpr (Submodule.mkQ_surjective _)]
  fil_top := by rw [N.fil_top, Submodule.map_bot]
  fil_antitone _ _ h := Submodule.map_mono (N.fil_antitone h)
  divFrob i := by
    classical
    have hwell : ∀ {x₁ x₂ : N.Carrier} (hx₁ : x₁ ∈ N.fil i) (hx₂ : x₂ ∈ N.fil i),
        (LinearMap.range u.toLinearMap).mkQ x₁ = (LinearMap.range u.toLinearMap).mkQ x₂ →
        (LinearMap.range u.toLinearMap).mkQ (N.divFrob i ⟨x₁, hx₁⟩) =
          (LinearMap.range u.toLinearMap).mkQ (N.divFrob i ⟨x₂, hx₂⟩) := by
      intro x₁ x₂ hx₁ hx₂ heq
      have hsub : x₁ - x₂ ∈ N.fil i ⊓ LinearMap.range u.toLinearMap :=
        ⟨Submodule.sub_mem _ hx₁ hx₂, (Submodule.Quotient.eq _).mp heq⟩
      rw [← hu_strict i] at hsub
      rcases hsub with ⟨m, hm, hmu⟩
      rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
      have hdiff : N.divFrob i ⟨x₁, hx₁⟩ - N.divFrob i ⟨x₂, hx₂⟩ =
          N.divFrob i ⟨x₁ - x₂, Submodule.sub_mem _ hx₁ hx₂⟩ := (map_sub (N.divFrob i) _ _).symm
      rw [hdiff]
      have hsub_m : (⟨x₁ - x₂, Submodule.sub_mem _ hx₁ hx₂⟩ : N.fil i) =
          ⟨u.toLinearMap m, u.map_fil i ⟨m, hm, rfl⟩⟩ := Subtype.ext hmu.symm
      rw [hsub_m, ← u.comm_divFrob i ⟨m, hm⟩]
      exact ⟨M.divFrob i ⟨m, hm⟩, rfl⟩
    refine
      { toFun := fun y =>
          (LinearMap.range u.toLinearMap).mkQ (N.divFrob i ⟨y.2.choose, y.2.choose_spec.1⟩)
        map_add' := fun y₁ y₂ => by
          have h1 := y₁.2.choose_spec.2
          have h2 := y₂.2.choose_spec.2
          have h12 := (y₁ + y₂).2.choose_spec.2
          have hsum : (LinearMap.range u.toLinearMap).mkQ ((y₁ + y₂).2.choose) =
              (LinearMap.range u.toLinearMap).mkQ (y₁.2.choose + y₂.2.choose) := by
            rw [map_add, h1, h2, h12]; rfl
          rw [hwell (y₁ + y₂).2.choose_spec.1
            (Submodule.add_mem _ y₁.2.choose_spec.1 y₂.2.choose_spec.1) hsum]
          change (LinearMap.range u.toLinearMap).mkQ
              (N.divFrob i (⟨y₁.2.choose, y₁.2.choose_spec.1⟩ + ⟨y₂.2.choose, y₂.2.choose_spec.1⟩)) = _
          rw [map_add, map_add]
        map_smul' := fun c y => by
          have h1 := y.2.choose_spec.2
          have hc := (c • y).2.choose_spec.2
          have hsm : (LinearMap.range u.toLinearMap).mkQ ((c • y).2.choose) =
              (LinearMap.range u.toLinearMap).mkQ (c • y.2.choose) := by
            rw [map_smul, h1, hc]; rfl
          rw [hwell (c • y).2.choose_spec.1 (Submodule.smul_mem _ c y.2.choose_spec.1) hsm]
          change (LinearMap.range u.toLinearMap).mkQ
              (N.divFrob i (c • ⟨y.2.choose, y.2.choose_spec.1⟩)) = _
          rw [map_smul, map_smul]; rfl }
  divFrob_succ i y := by
    classical
    let x1 : N.Carrier := y.2.choose
    have hx1_1 : x1 ∈ N.fil (i + 1) := y.2.choose_spec.1
    have hx1_2 : (LinearMap.range u.toLinearMap).mkQ x1 = y.1 := y.2.choose_spec.2
    let y0 : Submodule.map (LinearMap.range u.toLinearMap).mkQ (N.fil i) :=
      ⟨y.1, Submodule.map_mono (N.fil_antitone (Nat.le_succ i)) y.2⟩
    let x0 : N.Carrier := y0.2.choose
    have hx0_1 : x0 ∈ N.fil i := y0.2.choose_spec.1
    have hx0_2 : (LinearMap.range u.toLinearMap).mkQ x0 = y.1 := y0.2.choose_spec.2
    change (LinearMap.range u.toLinearMap).mkQ (N.divFrob i ⟨x0, hx0_1⟩) =
      q • (LinearMap.range u.toLinearMap).mkQ (N.divFrob (i + 1) ⟨x1, hx1_1⟩)
    have hdiff : x0 - x1 ∈ N.fil i ⊓ LinearMap.range u.toLinearMap :=
      ⟨Submodule.sub_mem _ hx0_1 (N.fil_antitone (Nat.le_succ i) hx1_1),
       (Submodule.Quotient.eq _).mp (hx0_2.trans hx1_2.symm)⟩
    rw [← hu_strict i] at hdiff
    rcases hdiff with ⟨m, hm, hmu⟩
    rw [← map_nsmul, ← N.divFrob_succ i ⟨x1, hx1_1⟩]
    change Submodule.Quotient.mk (N.divFrob i ⟨x0, hx0_1⟩) =
      Submodule.Quotient.mk (N.divFrob i ⟨x1, N.fil_antitone (Nat.le_succ i) hx1_1⟩)
    rw [Submodule.Quotient.eq]
    have hd : N.divFrob i ⟨x0, hx0_1⟩ - N.divFrob i ⟨x1, N.fil_antitone (Nat.le_succ i) hx1_1⟩ =
        N.divFrob i ⟨x0 - x1, Submodule.sub_mem _ hx0_1 (N.fil_antitone (Nat.le_succ i) hx1_1)⟩ :=
      (map_sub (N.divFrob i) _ _).symm
    rw [hd]
    have hsub_m : (⟨x0 - x1, Submodule.sub_mem _ hx0_1 (N.fil_antitone (Nat.le_succ i) hx1_1)⟩ : N.fil i) =
        ⟨u.toLinearMap m, u.map_fil i ⟨m, hm, rfl⟩⟩ := Subtype.ext hmu.symm
    rw [hsub_m, ← u.comm_divFrob i ⟨m, hm⟩]
    exact ⟨M.divFrob i ⟨m, hm⟩, rfl⟩
  span_range_divFrob := by
    classical
    rw [eq_top_iff]
    intro z _
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective (LinearMap.range u.toLinearMap) z
    have hx : x ∈ Submodule.span R (⋃ i : Fin (q - 1), Set.range (N.divFrob i.1)) := by
      rw [N.span_range_divFrob]; trivial
    have hmem : ∀ w ∈ Submodule.span R (⋃ i : Fin (q - 1), Set.range (N.divFrob i.1)),
        (LinearMap.range u.toLinearMap).mkQ w ∈ Submodule.span R
          (⋃ i : Fin (q - 1), Set.range (fun y : ↥(Submodule.map (LinearMap.range u.toLinearMap).mkQ (N.fil i.1)) =>
            (LinearMap.range u.toLinearMap).mkQ (N.divFrob i.1 ⟨y.2.choose, y.2.choose_spec.1⟩))) := by
      intro w hw
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
      · rintro _ ⟨_, ⟨i, rfl⟩, ⟨y, rfl⟩⟩
        let qy : ↥(Submodule.map (LinearMap.range u.toLinearMap).mkQ (N.fil i.1)) :=
          ⟨(LinearMap.range u.toLinearMap).mkQ y.1, ⟨y.1, y.2, rfl⟩⟩
        have heq : (LinearMap.range u.toLinearMap).mkQ (N.divFrob i.1 y) =
            (LinearMap.range u.toLinearMap).mkQ (N.divFrob i.1 ⟨qy.2.choose, qy.2.choose_spec.1⟩) := by
          have hdiff : y.1 - qy.2.choose ∈ N.fil i.1 ⊓ LinearMap.range u.toLinearMap :=
            ⟨Submodule.sub_mem _ y.2 qy.2.choose_spec.1,
             (Submodule.Quotient.eq _).mp qy.2.choose_spec.2.symm⟩
          rw [← hu_strict i.1] at hdiff
          rcases hdiff with ⟨m, hm, hmu⟩
          rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
          have hd : N.divFrob i.1 y - N.divFrob i.1 ⟨qy.2.choose, qy.2.choose_spec.1⟩ =
              N.divFrob i.1 ⟨y.1 - qy.2.choose, Submodule.sub_mem _ y.2 qy.2.choose_spec.1⟩ :=
            (map_sub (N.divFrob i.1) _ _).symm
          rw [hd]
          have hsub_m : (⟨y.1 - qy.2.choose, Submodule.sub_mem _ y.2 qy.2.choose_spec.1⟩ : N.fil i.1) =
              ⟨u.toLinearMap m, u.map_fil i.1 ⟨m, hm, rfl⟩⟩ := Subtype.ext hmu.symm
          rw [hsub_m, ← u.comm_divFrob i.1 ⟨m, hm⟩]
          exact ⟨M.divFrob i.1 ⟨m, hm⟩, rfl⟩
        rw [heq]
        exact Submodule.subset_span (Set.mem_iUnion.mpr ⟨i, ⟨qy, rfl⟩⟩)
      · rw [map_zero]; exact Submodule.zero_mem _
      · intro a b _ _ ha hb; rw [map_add]; exact Submodule.add_mem _ ha hb
      · intro c a _ ha; rw [map_smul]; exact Submodule.smul_mem _ c ha
    exact hmem x hx

/-- The canonical strict short exact sequence `0 → im(u) → N → coker(u) → 0` associated to any
strict morphism `u : FLModule.Hom M N` over `(R, id, q)`. -/
def FLModule.range_coker_strictShortExact {R : Type*} [CommRing R] {q : ℕ}
    {M N : FLModule R (RingHom.id R) q}
    (u : FLModule.Hom M N)
    (hu_strict : ∀ i : ℕ, Submodule.map u.toLinearMap (M.fil i) =
      N.fil i ⊓ LinearMap.range u.toLinearMap) :
    FLModule.StrictShortExact
      (FLModule.rangeOfStrict (σ := RingEquiv.refl R) u hu_strict)
      N
      (FLModule.cokerOfStrict u hu_strict) where
  ι :=
    { toLinearMap := (LinearMap.range u.toLinearMap).subtype
      map_fil := fun i => by rintro _ ⟨x, hx, rfl⟩; exact hx
      comm_divFrob := fun _ _ => rfl }
  π :=
    { toLinearMap := (LinearMap.range u.toLinearMap).mkQ
      map_fil := fun i => by rintro _ ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩
      comm_divFrob := fun i x => by
        classical
        let qx : ↥((FLModule.cokerOfStrict u hu_strict).fil i) :=
          ⟨(LinearMap.range u.toLinearMap).mkQ x.1, ⟨x.1, x.2, rfl⟩⟩
        change (LinearMap.range u.toLinearMap).mkQ (N.divFrob i x) =
          (LinearMap.range u.toLinearMap).mkQ (N.divFrob i ⟨qx.2.choose, qx.2.choose_spec.1⟩)
        have hdiff : x.1 - qx.2.choose ∈ N.fil i ⊓ LinearMap.range u.toLinearMap :=
          ⟨Submodule.sub_mem _ x.2 qx.2.choose_spec.1,
           (Submodule.Quotient.eq _).mp qx.2.choose_spec.2.symm⟩
        rw [← hu_strict i] at hdiff
        rcases hdiff with ⟨m, hm, hmu⟩
        rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
        have hd : N.divFrob i x - N.divFrob i ⟨qx.2.choose, qx.2.choose_spec.1⟩ =
            N.divFrob i ⟨x.1 - qx.2.choose, Submodule.sub_mem _ x.2 qx.2.choose_spec.1⟩ :=
          (map_sub (N.divFrob i) _ _).symm
        rw [hd]
        have hsub_m : (⟨x.1 - qx.2.choose, Submodule.sub_mem _ x.2 qx.2.choose_spec.1⟩ : N.fil i) =
            ⟨u.toLinearMap m, u.map_fil i ⟨m, hm, rfl⟩⟩ := Subtype.ext hmu.symm
        rw [hsub_m, ← u.comm_divFrob i ⟨m, hm⟩]
        exact ⟨M.divFrob i ⟨m, hm⟩, rfl⟩ }
  inj := (LinearMap.range u.toLinearMap).injective_subtype
  surj := Submodule.mkQ_surjective _
  exact := by
    ext x
    change (∃ y : LinearMap.range u.toLinearMap, y.1 = x) ↔
      (LinearMap.range u.toLinearMap).mkQ x = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨fun ⟨y, hy⟩ => hy ▸ y.2, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
  strict_ι := fun i => by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩; exact ⟨hy, ⟨y, rfl⟩⟩
    · rintro ⟨hx, ⟨y, rfl⟩⟩; exact ⟨y, hx, rfl⟩
  strict_π := fun _ => rfl

/-- Zero morphism between Fontaine–Laffaille modules. -/
def FLModule.Hom.zero {R : Type*} [CommRing R] {σ : R →+* R} {q : ℕ}
    (M N : FLModule R σ q) : FLModule.Hom M N where
  toLinearMap := 0
  map_fil _ := by simp
  comm_divFrob i _ := by
    change (0 : N.Carrier) = N.divFrob i 0
    exact (map_zero (N.divFrob i)).symm

/-- Addition of morphisms between Fontaine–Laffaille modules. -/
def FLModule.Hom.add {R : Type*} [CommRing R] {σ : R →+* R} {q : ℕ}
    {M N : FLModule R σ q} (u₁ u₂ : FLModule.Hom M N) : FLModule.Hom M N where
  toLinearMap := u₁.toLinearMap + u₂.toLinearMap
  map_fil i := by
    rintro _ ⟨x, hx, rfl⟩
    exact Submodule.add_mem _ (u₁.map_fil i ⟨x, hx, rfl⟩) (u₂.map_fil i ⟨x, hx, rfl⟩)
  comm_divFrob i x := by
    change u₁.toLinearMap (M.divFrob i x) + u₂.toLinearMap (M.divFrob i x) =
      N.divFrob i (⟨u₁.toLinearMap x.1, u₁.map_fil i ⟨x.1, x.2, rfl⟩⟩ +
        ⟨u₂.toLinearMap x.1, u₂.map_fil i ⟨x.1, x.2, rfl⟩⟩)
    rw [map_add, u₁.comm_divFrob, u₂.comm_divFrob]

/-- Subtraction of morphisms between Fontaine–Laffaille modules. -/
def FLModule.Hom.sub {R : Type*} [CommRing R] {σ : R →+* R} {q : ℕ}
    {M N : FLModule R σ q} (u₁ u₂ : FLModule.Hom M N) : FLModule.Hom M N where
  toLinearMap := u₁.toLinearMap - u₂.toLinearMap
  map_fil i := by
    rintro _ ⟨x, hx, rfl⟩
    exact Submodule.sub_mem _ (u₁.map_fil i ⟨x, hx, rfl⟩) (u₂.map_fil i ⟨x, hx, rfl⟩)
  comm_divFrob i x := by
    change u₁.toLinearMap (M.divFrob i x) - u₂.toLinearMap (M.divFrob i x) =
      N.divFrob i (⟨u₁.toLinearMap x.1, u₁.map_fil i ⟨x.1, x.2, rfl⟩⟩ -
        ⟨u₂.toLinearMap x.1, u₂.map_fil i ⟨x.1, x.2, rfl⟩⟩)
    rw [map_sub, u₁.comm_divFrob, u₂.comm_divFrob]

lemma TcrisHom.map_add_hom {R : Type*} [CommRing R] {σ : R →+* R} {q : ℕ} {G : Type*} [Group G]
    {M N : FLModule R σ q} (P : FLPeriodTarget R σ q G)
    (u₁ u₂ : FLModule.Hom M N) (f : TcrisHom N P) :
    TcrisHom.map P (FLModule.Hom.add u₁ u₂) f =
      TcrisHom.map P u₁ f + TcrisHom.map P u₂ f := by
  ext x
  change f.toLinearMap (u₁.toLinearMap x + u₂.toLinearMap x) =
    f.toLinearMap (u₁.toLinearMap x) + f.toLinearMap (u₂.toLinearMap x)
  exact map_add f.toLinearMap _ _

lemma TcrisHom.map_sub_hom {R : Type*} [CommRing R] {σ : R →+* R} {q : ℕ} {G : Type*} [Group G]
    {M N : FLModule R σ q} (P : FLPeriodTarget R σ q G)
    (u₁ u₂ : FLModule.Hom M N) (f : TcrisHom N P) :
    TcrisHom.map P (FLModule.Hom.sub u₁ u₂) f =
      TcrisHom.map P u₁ f - TcrisHom.map P u₂ f := by
  ext x
  change f.toLinearMap (u₁.toLinearMap x - u₂.toLinearMap x) =
    f.toLinearMap (u₁.toLinearMap x) + -(f.toLinearMap (u₂.toLinearMap x))
  rw [map_sub, sub_eq_add_neg]

/-- **Fontaine–Laffaille Theorem 6.1 (Faithfulness, kernel form):**
Let `u : FLModule.Hom M N` be a morphism of finite-length `p^n`-torsion FL modules over
`(ℤ_[p], id, p)`. If `im(u)` and `N / im(u)` admit a torsion rank-1 dévissage and
`TcrisHom.map (AcrisModPeriodTarget n) u = 0`, then `u = 0`. -/
theorem TcrisHom.eq_zero_of_map_eq_zero_of_pn_torsion (n : ℕ)
    {M N : FLModule.{0, 0} ℤ_[p] (RingHom.id ℤ_[p]) p}
    (hM : IsFiniteLength ℤ_[p] M.Carrier)
    (hN : IsFiniteLength ℤ_[p] N.Carrier)
    (hpnN : ∀ y : N.Carrier, p ^ n • y = 0)
    (u : FLModule.Hom M N)
    (hStrict : ∀ i, Submodule.map u.toLinearMap (M.fil i) = N.fil i ⊓ LinearMap.range u.toLinearMap :=
      letI : (Ideal.span {(p : ℤ_[p])}).IsMaximal := padicInt_span_p_isMaximal
      FLModule.Hom.isStrict_of_pn_torsion (σ := RingEquiv.refl ℤ_[p]) n hM hN hpnN u)
    (hIm : FLModule.HasTorsionRankOneDevissage (p := p) n
      (FLModule.rangeOfStrict (σ := RingEquiv.refl ℤ_[p]) u hStrict))
    (hCoker : FLModule.HasTorsionRankOneDevissage (p := p) n
      (FLModule.cokerOfStrict u hStrict))
    (hzero : TcrisHom.map (AcrisModPeriodTarget (p := p) n) u = 0) :
    u = FLModule.Hom.zero M N := by
  let P := AcrisModPeriodTarget (p := p) n
  let I := FLModule.rangeOfStrict (σ := RingEquiv.refl ℤ_[p]) u hStrict
  let S := FLModule.range_coker_strictShortExact u hStrict
  let πI : FLModule.Hom M I := FLModule.rangeRestrictOfStrict (σ := RingEquiv.refl ℤ_[p]) u hStrict
  have hcomp : FLModule.Hom.comp S.ι πI = u := FLModule.Hom.ext fun _ => rfl
  have hπI_surj : Function.Surjective πI.toLinearMap := fun ⟨_, ⟨x, hx⟩⟩ => ⟨x, Subtype.ext hx⟩
  -- `TcrisHom.map P πI` is injective because `πI` is surjective.
  have hπI_inj : Function.Injective (TcrisHom.map P πI) := by
    intro f₁ f₂ h
    ext y
    rcases hπI_surj y with ⟨x, rfl⟩
    exact congrArg (fun g : TcrisHom M P => g.toLinearMap x) h
  -- `TcrisHom.map P S.ι` is surjective by `shortExact_acrisMod_of_torsionDevissage`.
  have hι_surj : Function.Surjective (TcrisHom.map P S.ι) :=
    (TcrisHom.shortExact_acrisMod_of_torsionDevissage n hpnN S hCoker).2.2
  -- Hence `TcrisHom I P` is subsingleton.
  have hSubI : Subsingleton (TcrisHom I P) := by
    constructor
    intro f₁ f₂
    obtain ⟨g₁, rfl⟩ := hι_surj f₁
    obtain ⟨g₂, rfl⟩ := hι_surj f₂
    apply hπI_inj
    have h1 : TcrisHom.map P πI (TcrisHom.map P S.ι g₁) = TcrisHom.map P u g₁ := by
      ext x; rfl
    have h2 : TcrisHom.map P πI (TcrisHom.map P S.ι g₂) = TcrisHom.map P u g₂ := by
      ext x; rfl
    rw [h1, h2, hzero]
    rfl
  -- By nonvanishing of `TcrisHom I P`, `I.Carrier` must be subsingleton.
  have hI_tors : ∀ y : I.Carrier, p ^ n • y = 0 := fun y => Subtype.ext (hpnN y.1)
  have hSubCarrier : Subsingleton I.Carrier := by
    by_contra hnot
    rw [← not_nontrivial_iff_subsingleton, not_not] at hnot
    exact (not_nontrivial_iff_subsingleton.mpr hSubI)
      (TcrisHom.nontrivial_of_torsionDevissage hIm hI_tors hnot)
  apply FLModule.Hom.ext
  intro x
  have h0 : (⟨u.toLinearMap x, ⟨x, rfl⟩⟩ : I.Carrier) = 0 := hSubCarrier.elim _ _
  exact congrArg Subtype.val h0

/-- **Fontaine–Laffaille Theorem 6.1 (Faithfulness on morphisms):**
`u ↦ TcrisHom.map (AcrisModPeriodTarget n) u` is injective on morphisms of finite-length
`p^n`-torsion FL modules whose difference has image and cokernel admitting a torsion rank-1
dévissage. -/
theorem TcrisHom.map_injective_of_pn_torsion (n : ℕ)
    {M N : FLModule.{0, 0} ℤ_[p] (RingHom.id ℤ_[p]) p}
    (hM : IsFiniteLength ℤ_[p] M.Carrier)
    (hN : IsFiniteLength ℤ_[p] N.Carrier)
    (hpnN : ∀ y : N.Carrier, p ^ n • y = 0)
    (u₁ u₂ : FLModule.Hom M N)
    (hStrict : ∀ i, Submodule.map (FLModule.Hom.sub u₁ u₂).toLinearMap (M.fil i) =
      N.fil i ⊓ LinearMap.range (FLModule.Hom.sub u₁ u₂).toLinearMap :=
      letI : (Ideal.span {(p : ℤ_[p])}).IsMaximal := padicInt_span_p_isMaximal
      FLModule.Hom.isStrict_of_pn_torsion (σ := RingEquiv.refl ℤ_[p]) n hM hN hpnN
        (FLModule.Hom.sub u₁ u₂))
    (hIm : FLModule.HasTorsionRankOneDevissage (p := p) n
      (FLModule.rangeOfStrict (σ := RingEquiv.refl ℤ_[p]) (FLModule.Hom.sub u₁ u₂) hStrict))
    (hCoker : FLModule.HasTorsionRankOneDevissage (p := p) n
      (FLModule.cokerOfStrict (FLModule.Hom.sub u₁ u₂) hStrict))
    (heq : TcrisHom.map (AcrisModPeriodTarget (p := p) n) u₁ =
      TcrisHom.map (AcrisModPeriodTarget (p := p) n) u₂) :
    u₁ = u₂ := by
  have hzero : TcrisHom.map (AcrisModPeriodTarget (p := p) n) (FLModule.Hom.sub u₁ u₂) = 0 := by
    ext f x
    have h1 := congrArg (fun g : TcrisHom N _ →+ TcrisHom M _ => (g f).toLinearMap x) heq
    change f.toLinearMap (u₁.toLinearMap x - u₂.toLinearMap x) = 0
    rw [map_sub]
    exact sub_eq_zero.mpr h1
  have hsub0 := TcrisHom.eq_zero_of_map_eq_zero_of_pn_torsion n hM hN hpnN
    (FLModule.Hom.sub u₁ u₂) hStrict hIm hCoker hzero
  apply FLModule.Hom.ext
  intro x
  have h1 := congrArg (fun g : FLModule.Hom M N => g.toLinearMap x) hsub0
  exact sub_eq_zero.mp h1

end Faithfulness

/-! ### Section 5: Cyclotomic Character Separation & Rank-1 Fullness -/

section RankOneFullness

/-- **Cyclotomic character separation:** for `0 ≤ r, s < p - 1` with `r ≠ s`, there exists
`g ∈ Gp p` such that `χ_cyc(g)^r - χ_cyc(g)^s` is a unit in `ℤ_[p]`. -/
theorem exists_cyclotomicGp_pow_sub_isUnit {r s : ℕ} (hr : r < p - 1) (hs : s < p - 1)
    (hne : r ≠ s) :
    ∃ g : Gp p, IsUnit ((cyclotomicGp g : ℤ_[p]) ^ r - (cyclotomicGp g : ℤ_[p]) ^ s) := by
  have : Fact p.Prime := ⟨hp.out⟩
  obtain ⟨ζ, hζ⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf ζ = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hζ, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient, Nat.totient_prime hp.out]
  let a : ℕ := (ζ.val : ZMod p).val
  have ha_cast : (a : ZMod p) = ζ.val := ZMod.natCast_zmod_val ζ.val
  have ha_cop : p.Coprime a := by
    rw [hp.out.coprime_iff_not_dvd]
    intro hd
    have h0 : (a : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff a p).mpr hd
    rw [ha_cast] at h0
    exact Units.ne_zero ζ h0
  obtain ⟨g, -, hg⟩ := New.Selmer.exists_inertia_cyclotomicGp_eq (p := p) a ha_cop
  refine ⟨g, ?_⟩
  rw [hg]
  by_contra hnu
  have hdvd : (p : ℤ_[p]) ∣ (a : ℤ_[p]) ^ r - (a : ℤ_[p]) ^ s := by
    set d : ℤ_[p] := (a : ℤ_[p]) ^ r - (a : ℤ_[p]) ^ s
    have hlt : ‖d‖ < 1 :=
      lt_of_le_of_ne (PadicInt.norm_le_one d) (fun h1 => hnu (PadicInt.isUnit_iff.mpr h1))
    by_cases h0 : d = 0
    · rw [h0]; exact dvd_zero _
    · have hval_pos : 1 ≤ PadicInt.valuation d := by
        have hval_eq : ‖(d : ℚ_[p])‖ = (p : ℝ) ^ (-(PadicInt.valuation d : ℤ)) := by
          rw [← PadicInt.norm_def, PadicInt.norm_eq_zpow_neg_valuation h0]
        rw [PadicInt.norm_def, hval_eq] at hlt
        by_contra hlt1
        push Not at hlt1
        have hv0 : PadicInt.valuation d = 0 := by omega
        rw [hv0] at hlt
        simp at hlt
      have hnorm_le : ‖(d : ℚ_[p])‖ ≤ (p : ℝ) ^ (-(1 : ℤ)) := by
        rw [← PadicInt.norm_def, PadicInt.norm_eq_zpow_neg_valuation h0]
        exact zpow_le_zpow_right₀ (Nat.one_le_cast.mpr hp.out.one_lt.le) (by omega)
      have hnorm_le' : ‖d‖ ≤ (p : ℝ) ^ (-(1 : ℤ)) := by rwa [PadicInt.norm_def]
      have hmem := (PadicInt.norm_le_pow_iff_mem_span_pow d 1).mp (by simpa using hnorm_le')
      simpa [pow_one, Ideal.mem_span_singleton] using hmem
  have hmod : PadicInt.toZMod ((a : ℤ_[p]) ^ r - (a : ℤ_[p]) ^ s) = 0 := by
    rcases hdvd with ⟨d, hd⟩
    rw [hd, map_mul, map_natCast, ZMod.natCast_self, zero_mul]
  rw [map_sub, map_pow, map_pow, map_natCast, ha_cast, sub_eq_zero] at hmod
  have hζ_eq : ζ ^ r = ζ ^ s := Units.ext (by simpa using hmod)
  have hpow_eq : r = s := by
    have hlt_absurd : ∀ {u v : ℕ}, u < v → v < p - 1 → ζ ^ u = ζ ^ v → False := by
      intro u v huv hv hEq
      have h1 : ζ ^ (v - u) = 1 := by
        apply mul_left_cancel (a := ζ ^ u)
        rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt huv), mul_one, hEq]
      have hdvd_ord : orderOf ζ ∣ v - u := orderOf_dvd_of_pow_eq_one h1
      rw [hord] at hdvd_ord
      have hle := Nat.le_of_dvd (by omega) hdvd_ord
      omega
    rcases lt_trichotomy r s with hlt | heq | hgt
    · exact absurd (hlt_absurd hlt hs hζ_eq) id
    · exact heq
    · exact absurd (hlt_absurd hgt hr hζ_eq.symm) id
  exact hne hpow_eq

/-- Any `Gp p`-equivariant `ℤ_[p]`-linear map from a `χ_cyc^s`-module to a `χ_cyc^r`-module
with `0 ≤ r, s < p - 1` and `r ≠ s` is identically `0`. -/
theorem eq_zero_of_galoisEquivariant_cyclotomic_ne
    {V W : Type*} [AddCommGroup V] [Module ℤ_[p] V] [AddCommGroup W] [Module ℤ_[p] W]
    {r s : ℕ} (hr : r < p - 1) (hs : s < p - 1) (hne : r ≠ s)
    (α : V →ₗ[ℤ_[p]] W)
    (hG : ∀ (g : Gp p) (v : V),
      α (((cyclotomicGp g : ℤ_[p]) ^ s) • v) = ((cyclotomicGp g : ℤ_[p]) ^ r) • α v) :
    α = 0 := by
  obtain ⟨g, hg⟩ := exists_cyclotomicGp_pow_sub_isUnit (p := p) hr hs hne
  rcases hg.exists_left_inv with ⟨uinv, huinv⟩
  ext v
  have h1 : ((cyclotomicGp g : ℤ_[p]) ^ r - (cyclotomicGp g : ℤ_[p]) ^ s) • α v = 0 := by
    rw [sub_smul, ← hG g v, map_smul, sub_self]
  have h2 := congrArg (uinv • ·) h1
  rw [smul_smul, huinv, one_smul, smul_zero] at h2
  exact h2

/-- `TcrisHom.map` as a `ℤ_[p]`-linear map `TcrisHom N P →ₗ[ℤ_[p]] TcrisHom M P`. -/
def TcrisHom.mapLinearZp {M N : FLModule ℤ_[p] (RingHom.id ℤ_[p]) p}
    (P : FLPeriodTarget ℤ_[p] (RingHom.id ℤ_[p]) p (Gp p)) (u : FLModule.Hom M N) :
    TcrisHom N P →ₗ[ℤ_[p]] TcrisHom M P where
  toFun := TcrisHom.map P u
  map_add' := (TcrisHom.map P u).map_add'
  map_smul' c f := by ext x; rfl

/-- Predicate asserting that a `ℤ_[p]`-linear map `TcrisHom N P →ₗ[ℤ_[p]] TcrisHom M P` is
`Gp p`-equivariant. -/
def TcrisHom.IsGaloisEquiv {M N : FLModule ℤ_[p] (RingHom.id ℤ_[p]) p}
    (P : FLPeriodTarget ℤ_[p] (RingHom.id ℤ_[p]) p (Gp p))
    (α : TcrisHom N P →ₗ[ℤ_[p]] TcrisHom M P) : Prop :=
  ∀ (g : Gp p) (f : TcrisHom N P),
    α (TcrisHom.galAction N P g f) = TcrisHom.galAction M P g (α f)

lemma TcrisHom.mapLinear_isGaloisEquiv {M N : FLModule ℤ_[p] (RingHom.id ℤ_[p]) p}
    (P : FLPeriodTarget ℤ_[p] (RingHom.id ℤ_[p]) p (Gp p)) (u : FLModule.Hom M N) :
    TcrisHom.IsGaloisEquiv P (TcrisHom.mapLinearZp P u) :=
  fun g f => TcrisHom.map_galAction P u g f

set_option maxHeartbeats 400000 in
/-- **Rank-1 Full Faithfulness of `T_cris^*(-, A_cris / p^n)`:**
For all `0 ≤ r, s < p - 1` and `m₁, m₂ ≤ n`, every `Gp p`-equivariant `ℤ_[p]`-linear map
`α : TcrisHom (rankOneMod m₂ s hs) (AcrisModPeriodTarget n) →ₗ[ℤ_[p]]
     TcrisHom (rankOneMod m₁ r hr) (AcrisModPeriodTarget n)`
comes from a unique `u : FLModule.Hom (rankOneMod m₁ r hr) (rankOneMod m₂ s hs)`. -/
theorem TcrisHom.full_faithful_rankOneMod {n m₁ m₂ r s : ℕ}
    (hm₁ : m₁ ≤ n) (hm₂ : m₂ ≤ n) (hr : r < p - 1) (hs : s < p - 1)
    (α : TcrisHom (FLModule.rankOneMod (p := p) m₂ s hs) (AcrisModPeriodTarget (p := p) n) →ₗ[ℤ_[p]]
      TcrisHom (FLModule.rankOneMod (p := p) m₁ r hr) (AcrisModPeriodTarget (p := p) n))
    (hG : TcrisHom.IsGaloisEquiv (AcrisModPeriodTarget (p := p) n) α) :
    ∃! u : FLModule.Hom (FLModule.rankOneMod (p := p) m₁ r hr) (FLModule.rankOneMod (p := p) m₂ s hs),
      TcrisHom.mapLinearZp (AcrisModPeriodTarget (p := p) n) u = α := by
  let P := AcrisModPeriodTarget (p := p) n
  let M := FLModule.rankOneMod (p := p) m₁ r hr
  let N := FLModule.rankOneMod (p := p) m₂ s hs
  -- Uniqueness (rank-1 faithfulness directly from `smul_rankOneModGen_eq_zero_iff`):
  have huniq : ∀ u₁ u₂ : FLModule.Hom M N,
      TcrisHom.mapLinearZp P u₁ = TcrisHom.mapLinearZp P u₂ → u₁ = u₂ := by
    intro u₁ u₂ h
    have h1 := congrArg (fun F => (F (TcrisHom.rankOneModGen n m₂ s hm₂ hs)).toLinearMap (1 : ZpMod p m₁)) h
    obtain ⟨c₁, hc₁⟩ := Ideal.Quotient.mk_surjective (I := Ideal.span {(p : ℤ_[p]) ^ m₂})
      (u₁.toLinearMap (1 : ZpMod p m₁))
    obtain ⟨c₂, hc₂⟩ := Ideal.Quotient.mk_surjective (I := Ideal.span {(p : ℤ_[p]) ^ m₂})
      (u₂.toLinearMap (1 : ZpMod p m₁))
    have hval : (c₁ - c₂) • (((p : ℤ_[p]) ^ (n - m₂)) • AcrisMod.mk (p := p) n (Acris.tPrim (p := p) ^ s)) = 0 := by
      rw [sub_smul, sub_eq_zero]
      change (TcrisHom.rankOneModGen n m₂ s hm₂ hs).toLinearMap
          (Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ m₂}) c₁) =
        (TcrisHom.rankOneModGen n m₂ s hm₂ hs).toLinearMap
          (Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ m₂}) c₂)
      rw [hc₁, hc₂]
      exact h1
    rw [smul_smul, mul_comm (c₁ - c₂), AcrisMod.smul_tPrim_pow_eq_zero_iff n hs] at hval
    have hval' : (p : ℤ_[p]) ^ ((n - m₂) + m₂) ∣ (p : ℤ_[p]) ^ (n - m₂) * (c₁ - c₂) := by
      rwa [Nat.sub_add_cancel hm₂]
    have hdvd : (p : ℤ_[p]) ^ m₂ ∣ c₁ - c₂ := zp_pow_dvd_mul_iff.mp hval'
    have h1_eq : u₁.toLinearMap (1 : ZpMod p m₁) = u₂.toLinearMap (1 : ZpMod p m₁) := by
      rw [← hc₁, ← hc₂, Ideal.Quotient.eq, Ideal.mem_span_singleton]
      exact hdvd
    apply FLModule.Hom.ext
    intro x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective (I := Ideal.span {(p : ℤ_[p]) ^ m₁}) x
    have hmk : (Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ m₁}) a : ZpMod p m₁) =
        a • (1 : ZpMod p m₁) := by
      change Ideal.Quotient.mk _ a = Ideal.Quotient.mk _ a * 1; rw [mul_one]
    rw [hmk, map_smul, map_smul, h1_eq]
  -- Existence: split into `r ≠ s` (zero) and `r = s` (scalar multiplication).
  by_cases hrs : r = s
  · subst hrs
    obtain ⟨c', hc'⟩ := TcrisHom.eq_smul_rankOneModGen n m₁ r hm₁ hr
      (α (TcrisHom.rankOneModGen n m₂ r hm₂ hr))
    -- Construct `c : ℤ_[p]` with `p^{m₂} ∣ p^{m₁} * c` and `c • p^{n - m₂} = c' • p^{n - m₁}` (mod `p^n`).
    have hex_c : ∃ c : ℤ_[p], (p : ℤ_[p]) ^ m₂ ∣ (p : ℤ_[p]) ^ m₁ * c ∧
        c • (((p : ℤ_[p]) ^ (n - m₂)) • AcrisMod.mk (p := p) n (Acris.tPrim (p := p) ^ r)) =
          c' • (((p : ℤ_[p]) ^ (n - m₁)) • AcrisMod.mk (p := p) n (Acris.tPrim (p := p) ^ r)) := by
      by_cases hle : m₁ ≤ m₂
      · refine ⟨(p : ℤ_[p]) ^ (m₂ - m₁) * c', ?_, ?_⟩
        · refine ⟨c', ?_⟩
          rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hle]
        · rw [smul_smul, smul_smul]
          congr 1
          have hpow : (p : ℤ_[p]) ^ (m₂ - m₁) * (p : ℤ_[p]) ^ (n - m₂) = (p : ℤ_[p]) ^ (n - m₁) := by
            rw [← pow_add]; congr 1; omega
          calc (p : ℤ_[p]) ^ (m₂ - m₁) * c' * (p : ℤ_[p]) ^ (n - m₂)
              = c' * ((p : ℤ_[p]) ^ (m₂ - m₁) * (p : ℤ_[p]) ^ (n - m₂)) := by ring
            _ = c' * (p : ℤ_[p]) ^ (n - m₁) := by rw [hpow]
      · have hgt : m₂ ≤ m₁ := by omega
        have hpm₂ : ((p : ℤ_[p]) ^ m₂) • α (TcrisHom.rankOneModGen n m₂ r hm₂ hr) = 0 := by
          rw [← map_smul, (TcrisHom.smul_rankOneModGen_eq_zero_iff n m₂ r hm₂ hr _).mpr dvd_rfl, map_zero]
        rw [hc', smul_smul, TcrisHom.smul_rankOneModGen_eq_zero_iff n m₁ r hm₁ hr] at hpm₂
        have hpm₂' : (p : ℤ_[p]) ^ (m₂ + (m₁ - m₂)) ∣ (p : ℤ_[p]) ^ m₂ * c' := by
          rwa [Nat.add_sub_of_le hgt]
        rcases zp_pow_dvd_mul_iff.mp hpm₂' with ⟨c, rfl⟩
        refine ⟨c, ?_, ?_⟩
        · refine ⟨(p : ℤ_[p]) ^ (m₁ - m₂) * c, ?_⟩
          rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hgt]
        · rw [smul_smul, smul_smul]
          congr 1
          have hpow : (p : ℤ_[p]) ^ (m₁ - m₂) * (p : ℤ_[p]) ^ (n - m₁) = (p : ℤ_[p]) ^ (n - m₂) := by
            rw [← pow_add]; congr 1; omega
          calc c * (p : ℤ_[p]) ^ (n - m₂)
              = c * ((p : ℤ_[p]) ^ (m₁ - m₂) * (p : ℤ_[p]) ^ (n - m₁)) := by rw [hpow]
            _ = (p : ℤ_[p]) ^ (m₁ - m₂) * c * (p : ℤ_[p]) ^ (n - m₁) := by ring
    rcases hex_c with ⟨c, hc_dvd, hc_eq⟩
    let uLin : ZpMod p m₁ →ₗ[ℤ_[p]] ZpMod p m₂ :=
      Submodule.liftQ (Ideal.span {(p : ℤ_[p]) ^ m₁})
        { toFun := fun a => Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ m₂}) (a * c)
          map_add' := fun a b => by rw [add_mul, map_add]
          map_smul' := fun d a => by
            change Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ m₂}) (d * a * c) =
              d • Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ m₂}) (a * c)
            rw [mul_assoc, map_mul]
            rfl }
        (by
          intro a ha
          rw [LinearMap.mem_ker]
          rcases Ideal.mem_span_singleton.mp ha with ⟨d, rfl⟩
          change Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ m₂}) ((p : ℤ_[p]) ^ m₁ * d * c) = 0
          rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
          rcases hc_dvd with ⟨e, he⟩
          refine ⟨d * e, ?_⟩
          linear_combination d * he)
    let u : FLModule.Hom M N :=
      { toLinearMap := uLin
        map_fil := fun j => by
          rintro _ ⟨x, hx, rfl⟩
          by_cases hj : j ≤ r
          · simp [N, FLModule.rankOneMod, hj]
          · simp only [M, FLModule.rankOneMod, hj, ↓reduceIte] at hx
            rw [(Submodule.mem_bot ℤ_[p]).mp hx, map_zero]; exact Submodule.zero_mem _
        comm_divFrob := fun j x => by
          by_cases hj : j ≤ r
          · simp only [M, N, FLModule.rankOneMod, hj, dite_true, LinearMap.coe_mk, AddHom.coe_mk]
            exact map_nsmul uLin (p ^ (r - j)) x.1
          · simp [M, N, FLModule.rankOneMod, hj] }
    have hu_eq : TcrisHom.mapLinearZp P u = α := by
      apply LinearMap.ext
      intro f
      obtain ⟨b, rfl⟩ := TcrisHom.eq_smul_rankOneModGen n m₂ r hm₂ hr f
      rw [map_smul, map_smul, hc']
      congr 1
      ext x
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective (I := Ideal.span {(p : ℤ_[p]) ^ m₁}) x
      change (TcrisHom.rankOneModGen n m₂ r hm₂ hr).toLinearMap
          (Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ m₂}) (a * c)) =
        c' • (TcrisHom.rankOneModGen n m₁ r hm₁ hr).toLinearMap
          (Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ m₁}) a)
      rw [TcrisHom.rankOneModGen_apply_mk, TcrisHom.rankOneModGen_apply_mk, mul_smul, hc_eq,
        smul_comm a c']
      rfl
    exact ⟨u, hu_eq, fun u' hu' => huniq u' u (hu'.trans hu_eq.symm)⟩
  · -- `r ≠ s`: `α = 0` by cyclotomic character separation.
    have hα0 : α = 0 := by
      refine eq_zero_of_galoisEquivariant_cyclotomic_ne (p := p) hr hs hrs α fun g f => ?_
      obtain ⟨b, rfl⟩ := TcrisHom.eq_smul_rankOneModGen n m₂ s hm₂ hs f
      have hactN : TcrisHom.galAction N P g (b • TcrisHom.rankOneModGen n m₂ s hm₂ hs) =
          ((cyclotomicGp g : ℤ_[p]) ^ s) • (b • TcrisHom.rankOneModGen n m₂ s hm₂ hs) := by
        ext x
        change P.galAct g (b • (TcrisHom.rankOneModGen n m₂ s hm₂ hs).toLinearMap x) = _
        rw [map_smul]
        have h1 := congrArg (fun h : TcrisHom N P => h.toLinearMap x)
          (TcrisHom.galAction_rankOneModGen n m₂ s hm₂ hs g)
        change P.galAct g ((TcrisHom.rankOneModGen n m₂ s hm₂ hs).toLinearMap x) =
          ((cyclotomicGp g : ℤ_[p]) ^ s) • (TcrisHom.rankOneModGen n m₂ s hm₂ hs).toLinearMap x at h1
        rw [h1, smul_comm]
        rfl
      rw [← hactN, hG g]
      obtain ⟨d, hd⟩ := TcrisHom.eq_smul_rankOneModGen n m₁ r hm₁ hr
        (α (b • TcrisHom.rankOneModGen n m₂ s hm₂ hs))
      rw [hd]
      ext x
      change P.galAct g (d • (TcrisHom.rankOneModGen n m₁ r hm₁ hr).toLinearMap x) = _
      rw [map_smul]
      have h1 := congrArg (fun h : TcrisHom M P => h.toLinearMap x)
        (TcrisHom.galAction_rankOneModGen n m₁ r hm₁ hr g)
      change P.galAct g ((TcrisHom.rankOneModGen n m₁ r hm₁ hr).toLinearMap x) =
        ((cyclotomicGp g : ℤ_[p]) ^ r) • (TcrisHom.rankOneModGen n m₁ r hm₁ hr).toLinearMap x at h1
      rw [h1, smul_comm]
      rfl
    have h0_eq : TcrisHom.mapLinearZp P (FLModule.Hom.zero M N) = α := by
      rw [hα0]; ext f x; change f.toLinearMap 0 = 0; exact map_zero f.toLinearMap
    exact ⟨FLModule.Hom.zero M N, h0_eq, fun u' hu' => huniq u' _ (hu'.trans h0_eq.symm)⟩

end RankOneFullness

/-! ### Section 6: Higher-Rank Fullness via Pullback & `Ext^1` Injectivity -/

section HigherRankFullness

/-- A strict short exact sequence `0 → A → E → B → 0` splits in `FLModule` if `S.π` admits a
morphism section `σ : FLModule.Hom B E`. -/
def FLModule.StrictShortExact.Splits {R : Type*} [CommRing R] {σ : R →+* R} {q : ℕ}
    {A E B : FLModule R σ q} (S : FLModule.StrictShortExact A E B) : Prop :=
  ∃ s : FLModule.Hom B E, FLModule.Hom.comp S.π s = FLModule.Hom.id B

/-- A strict short exact sequence `0 → A → E → B → 0` is Galois-split at level `n` if the
induced map `T_cris^*(S.π) : T_cris^*(B) → T_cris^*(E)` admits a `Gp p`-equivariant
`ℤ_[p]`-linear retraction. -/
def TcrisHom.GaloisSplits (n : ℕ)
    {A E B : FLModule.{0, 0} ℤ_[p] (RingHom.id ℤ_[p]) p}
    (S : FLModule.StrictShortExact A E B) : Prop :=
  ∃ τ : TcrisHom E (AcrisModPeriodTarget (p := p) n) →ₗ[ℤ_[p]]
      TcrisHom B (AcrisModPeriodTarget (p := p) n),
    TcrisHom.IsGaloisEquiv (AcrisModPeriodTarget (p := p) n) τ ∧
    ∀ f : TcrisHom B (AcrisModPeriodTarget (p := p) n),
      τ (TcrisHom.map (AcrisModPeriodTarget (p := p) n) S.π f) = f

/-- `Ext^1` injectivity for a pair `(M, A)` at torsion level `n`: every `p^n`-torsion strict
short exact extension `0 → A → E → M → 0` whose Galois realization splits must split in
`FLModule`. -/
def TcrisHom.Ext1Injective (n : ℕ)
    (M A : FLModule.{0, 0} ℤ_[p] (RingHom.id ℤ_[p]) p) : Prop :=
  ∀ (E : FLModule.{0, 0} ℤ_[p] (RingHom.id ℤ_[p]) p)
    (_hE : ∀ e : E.Carrier, p ^ n • e = 0)
    (S : FLModule.StrictShortExact A E M),
    TcrisHom.GaloisSplits (p := p) n S → S.Splits

/-- Fullness of `T_cris^*(-, A_cris / p^n)` on a pair `(M, N)` of FL modules. -/
def TcrisHom.IsFullOn (n : ℕ)
    (M N : FLModule.{0, 0} ℤ_[p] (RingHom.id ℤ_[p]) p) : Prop :=
  ∀ α : TcrisHom N (AcrisModPeriodTarget (p := p) n) →ₗ[ℤ_[p]]
      TcrisHom M (AcrisModPeriodTarget (p := p) n),
    TcrisHom.IsGaloisEquiv (AcrisModPeriodTarget (p := p) n) α →
    ∃ u : FLModule.Hom M N, TcrisHom.mapLinearZp (AcrisModPeriodTarget (p := p) n) u = α

/-- **Pullback / 5-Lemma Fullness Propagation on the Target:**
Given a strict short exact sequence `S : StrictShortExact A E B` of `p^n`-torsion FL modules
with `HasTorsionRankOneDevissage n B`, if `T_cris^*` is full on `(M, A)` and `(M, B)` and
`Ext1Injective n M A` holds, then `T_cris^*` is full on `(M, E)`. -/
theorem TcrisHom.full_of_strictShortExact_right (n : ℕ)
    {M A E B : FLModule.{0, 0} ℤ_[p] (RingHom.id ℤ_[p]) p}
    (hM_tors : ∀ x : M.Carrier, p ^ n • x = 0)
    (hE_tors : ∀ e : E.Carrier, p ^ n • e = 0)
    (S : FLModule.StrictShortExact A E B)
    (hB : FLModule.HasTorsionRankOneDevissage (p := p) n B)
    (hFullA : TcrisHom.IsFullOn (p := p) n M A)
    (hFullB : TcrisHom.IsFullOn (p := p) n M B)
    (hExt1 : TcrisHom.Ext1Injective (p := p) n M A) :
    TcrisHom.IsFullOn (p := p) n M E := by
  classical
  intro α hαG
  let P := AcrisModPeriodTarget (p := p) n
  obtain ⟨_, hSE_exact, hSE_surj⟩ :=
    TcrisHom.shortExact_acrisMod_of_torsionDevissage n hE_tors S hB
  -- Step 1: Restrict `α` along `T(S.π)` to get `uB : Hom M B` with `T(uB) = α ∘ T(S.π)`.
  let αB : TcrisHom B P →ₗ[ℤ_[p]] TcrisHom M P := α.comp (TcrisHom.mapLinearZp P S.π)
  have hαBG : TcrisHom.IsGaloisEquiv P αB := fun g f => by
    change α (TcrisHom.map P S.π (TcrisHom.galAction B P g f)) = _
    rw [TcrisHom.map_galAction, hαG g]
    rfl
  obtain ⟨uB, huB⟩ := hFullB αB hαBG
  -- Step 2: Form the pullback `E' = E ×_B M` and show `0 → A → E' → M → 0` is Galois-split.
  let E' := FLModule.pullback S uB
  let S' := FLModule.pullback_strictShortExact S uB
  let fst : FLModule.Hom E' E := FLModule.pullbackFst S uB
  have hE'_tors : ∀ z : E'.Carrier, p ^ n • z = 0 := fun z =>
    Subtype.ext (Prod.ext (hE_tors z.1.1) (hM_tors z.1.2))
  have hcomm_pb : FLModule.Hom.comp S.π fst = FLModule.Hom.comp uB S'.π :=
    FLModule.pullback_comm S uB
  have hι_pb : FLModule.Hom.comp fst S'.ι = S.ι := FLModule.Hom.ext fun _ => rfl
  have hS'_inj : Function.Injective (TcrisHom.map P S'.π) :=
    TcrisHom.map_injective_of_strictShortExact P S'
  have hS'_exact : Set.range (TcrisHom.map P S'.π) =
      {h : TcrisHom E' P | TcrisHom.map P S'.ι h = 0} :=
    TcrisHom.range_eq_ker_of_strictShortExact P S'
  -- For every `h : TcrisHom E' P`, there exist `g : TcrisHom E P` and `y : TcrisHom M P` with
  -- `T(S.ι) g = T(S'.ι) h` and `T(S'.π) y = h - T(fst) g`, and `y + α g` is independent of `(g, y)`.
  have hex_gy : ∀ h : TcrisHom E' P,
      ∃ (g : TcrisHom E P) (y : TcrisHom M P),
        TcrisHom.map P S.ι g = TcrisHom.map P S'.ι h ∧
        TcrisHom.map P S'.π y = h - TcrisHom.map P fst g := by
    intro h
    obtain ⟨g, hg⟩ := hSE_surj (TcrisHom.map P S'.ι h)
    have hker : h - TcrisHom.map P fst g ∈ Set.range (TcrisHom.map P S'.π) := by
      rw [hS'_exact]
      change TcrisHom.map P S'.ι (h - TcrisHom.map P fst g) = 0
      rw [map_sub, ← TcrisHom.map_comp, hι_pb, hg, sub_self]
    rcases hker with ⟨y, hy⟩
    exact ⟨g, y, hg, hy⟩
  have hwell_gy : ∀ {h : TcrisHom E' P} {g₁ g₂ : TcrisHom E P} {y₁ y₂ : TcrisHom M P},
      TcrisHom.map P S.ι g₁ = TcrisHom.map P S'.ι h →
      TcrisHom.map P S'.π y₁ = h - TcrisHom.map P fst g₁ →
      TcrisHom.map P S.ι g₂ = TcrisHom.map P S'.ι h →
      TcrisHom.map P S'.π y₂ = h - TcrisHom.map P fst g₂ →
      y₁ + α g₁ = y₂ + α g₂ := by
    intro h g₁ g₂ y₁ y₂ hg₁ hy₁ hg₂ hy₂
    have hdiff_ker : g₁ - g₂ ∈ Set.range (TcrisHom.map P S.π) := by
      rw [hSE_exact]
      change TcrisHom.map P S.ι (g₁ - g₂) = 0
      rw [map_sub, hg₁, hg₂, sub_self]
    rcases hdiff_ker with ⟨z, hz⟩
    have hy_diff : y₂ - y₁ = α (g₁ - g₂) := by
      apply hS'_inj
      rw [map_sub, hy₂, hy₁, ← hz]
      have h1 : (h - TcrisHom.map P fst g₂) - (h - TcrisHom.map P fst g₁) =
          TcrisHom.map P fst (g₁ - g₂) := by rw [map_sub]; abel
      rw [h1, ← hz, ← TcrisHom.map_comp, hcomm_pb, TcrisHom.map_comp]
      have huB_z : TcrisHom.map P uB z = α (TcrisHom.map P S.π z) :=
        congrArg (fun F => F z) huB
      rw [huB_z]
    rw [map_sub] at hy_diff
    have h0 : (y₁ + α g₁) - (y₂ + α g₂) = 0 := by
      calc (y₁ + α g₁) - (y₂ + α g₂) = (α g₁ - α g₂) - (y₂ - y₁) := by abel
        _ = 0 := by rw [hy_diff, sub_self]
    exact sub_eq_zero.mp h0
  let τFun : TcrisHom E' P → TcrisHom M P := fun h =>
    let ex := hex_gy h
    ex.choose_spec.choose + α ex.choose
  have hτ_val : ∀ {h : TcrisHom E' P} {g : TcrisHom E P} {y : TcrisHom M P},
      TcrisHom.map P S.ι g = TcrisHom.map P S'.ι h →
      TcrisHom.map P S'.π y = h - TcrisHom.map P fst g →
      τFun h = y + α g := fun hg hy =>
    hwell_gy (hex_gy _).choose_spec.choose_spec.1 (hex_gy _).choose_spec.choose_spec.2 hg hy
  let τ : TcrisHom E' P →ₗ[ℤ_[p]] TcrisHom M P :=
    { toFun := τFun
      map_add' := fun h₁ h₂ => by
        obtain ⟨g₁, y₁, hg₁, hy₁⟩ := hex_gy h₁
        obtain ⟨g₂, y₂, hg₂, hy₂⟩ := hex_gy h₂
        rw [hτ_val hg₁ hy₁, hτ_val hg₂ hy₂]
        have hg₁₂ : TcrisHom.map P S.ι (g₁ + g₂) = TcrisHom.map P S'.ι (h₁ + h₂) := by
          rw [map_add, map_add, hg₁, hg₂]
        have hy₁₂ : TcrisHom.map P S'.π (y₁ + y₂) = (h₁ + h₂) - TcrisHom.map P fst (g₁ + g₂) := by
          rw [map_add, map_add, hy₁, hy₂]; abel
        rw [hτ_val hg₁₂ hy₁₂, map_add]; abel
      map_smul' := fun c h => by
        obtain ⟨g, y, hg, hy⟩ := hex_gy h
        rw [hτ_val hg hy]
        have hgc : TcrisHom.map P S.ι (c • g) = TcrisHom.map P S'.ι (c • h) := by
          change TcrisHom.mapLinearZp P S.ι (c • g) = TcrisHom.mapLinearZp P S'.ι (c • h)
          rw [map_smul, map_smul]; exact congrArg (c • ·) hg
        have hyc : TcrisHom.map P S'.π (c • y) = c • h - TcrisHom.map P fst (c • g) := by
          change TcrisHom.mapLinearZp P S'.π (c • y) = c • h - TcrisHom.mapLinearZp P fst (c • g)
          rw [map_smul, map_smul, ← smul_sub]
          exact congrArg (c • ·) hy
        simp only [RingHom.id_apply]
        rw [hτ_val hgc hyc, map_smul, smul_add] }
  have hτ_gal : TcrisHom.IsGaloisEquiv P τ := fun gamma h => by
    obtain ⟨g, y, hg, hy⟩ := hex_gy h
    have hgg : TcrisHom.map P S.ι (TcrisHom.galAction E P gamma g) =
        TcrisHom.map P S'.ι (TcrisHom.galAction E' P gamma h) := by
      rw [TcrisHom.map_galAction, TcrisHom.map_galAction, hg]
    have hyg : TcrisHom.map P S'.π (TcrisHom.galAction M P gamma y) =
        TcrisHom.galAction E' P gamma h - TcrisHom.map P fst (TcrisHom.galAction E P gamma g) := by
      rw [TcrisHom.map_galAction, TcrisHom.map_galAction, hy]
      ext x
      change P.galAct gamma (h.toLinearMap x + -((TcrisHom.map P fst g).toLinearMap x)) =
        P.galAct gamma (h.toLinearMap x) + -(P.galAct gamma ((TcrisHom.map P fst g).toLinearMap x))
      rw [map_add, map_neg]
    change τFun (TcrisHom.galAction E' P gamma h) = TcrisHom.galAction M P gamma (τFun h)
    rw [hτ_val hgg hyg, hτ_val hg hy, hαG gamma g]
    ext x; exact (map_add (P.galAct gamma) _ _).symm
  have hτ_sec : ∀ f : TcrisHom M P, τ (TcrisHom.map P S'.π f) = f := fun f => by
    have hg0 : TcrisHom.map P S.ι (0 : TcrisHom E P) = TcrisHom.map P S'.ι (TcrisHom.map P S'.π f) := by
      rw [map_zero]
      have hmem : TcrisHom.map P S'.π f ∈ Set.range (TcrisHom.map P S'.π) := ⟨f, rfl⟩
      rw [hS'_exact] at hmem
      exact hmem.symm
    have hy0 : TcrisHom.map P S'.π f = TcrisHom.map P S'.π f - TcrisHom.map P fst 0 := by
      rw [map_zero, sub_zero]
    change τFun (TcrisHom.map P S'.π f) = f
    rw [hτ_val hg0 hy0, map_zero, add_zero]
  -- Step 3: Split `S'` in `FLModule` via `hExt1`, lift `uB` to `u₁ : Hom M E`, and correct by `A`.
  obtain ⟨σ, hσ⟩ := hExt1 E' hE'_tors S' ⟨τ, hτ_gal, hτ_sec⟩
  let u₁ : FLModule.Hom M E := FLModule.Hom.comp fst σ
  have hπu₁ : FLModule.Hom.comp S.π u₁ = uB := by
    apply FLModule.Hom.ext
    intro x
    have h1 := congrArg (fun f : FLModule.Hom E' B => f.toLinearMap (σ.toLinearMap x)) hcomm_pb
    have h2 := congrArg (fun f : FLModule.Hom M M => f.toLinearMap x) hσ
    exact h1.trans (congrArg uB.toLinearMap h2)
  let β : TcrisHom E P →ₗ[ℤ_[p]] TcrisHom M P := α - TcrisHom.mapLinearZp P u₁
  have hβ_π : ∀ z : TcrisHom B P, β (TcrisHom.map P S.π z) = 0 := fun z => by
    change α (TcrisHom.map P S.π z) - TcrisHom.map P u₁ (TcrisHom.map P S.π z) = 0
    rw [← TcrisHom.map_comp, hπu₁]
    have huB_z : TcrisHom.map P uB z = α (TcrisHom.map P S.π z) := congrArg (fun F => F z) huB
    rw [huB_z, sub_self]
  -- Factor `β` through the surjection `T(S.ι) : T(E) → T(A)` to obtain `γ : T(A) → T(M)`.
  let γFun : TcrisHom A P → TcrisHom M P := fun f => β (hSE_surj f).choose
  have hγ_val : ∀ {f : TcrisHom A P} {g : TcrisHom E P},
      TcrisHom.map P S.ι g = f → γFun f = β g := by
    intro f g hg
    have hdiff : (hSE_surj f).choose - g ∈ Set.range (TcrisHom.map P S.π) := by
      rw [hSE_exact]
      change TcrisHom.map P S.ι ((hSE_surj f).choose - g) = 0
      rw [map_sub, (hSE_surj f).choose_spec, hg, sub_self]
    rcases hdiff with ⟨z, hz⟩
    have h0 : β (hSE_surj f).choose - β g = 0 := by
      rw [← map_sub, ← hz, hβ_π z]
    exact sub_eq_zero.mp h0
  let γ : TcrisHom A P →ₗ[ℤ_[p]] TcrisHom M P :=
    { toFun := γFun
      map_add' := fun f₁ f₂ => by
        obtain ⟨g₁, hg₁⟩ := hSE_surj f₁
        obtain ⟨g₂, hg₂⟩ := hSE_surj f₂
        rw [hγ_val hg₁, hγ_val hg₂, hγ_val (by rw [map_add, hg₁, hg₂] : TcrisHom.map P S.ι (g₁ + g₂) = f₁ + f₂),
          map_add]
      map_smul' := fun c f => by
        obtain ⟨g, hg⟩ := hSE_surj f
        have hcg : TcrisHom.map P S.ι (c • g) = c • f := by
          change TcrisHom.mapLinearZp P S.ι (c • g) = c • f
          rw [map_smul]; exact congrArg (c • ·) hg
        simp only [RingHom.id_apply]
        rw [hγ_val hg, hγ_val hcg, map_smul] }
  have hγG : TcrisHom.IsGaloisEquiv P γ := fun gamma f => by
    obtain ⟨g, hg⟩ := hSE_surj f
    have hgg : TcrisHom.map P S.ι (TcrisHom.galAction E P gamma g) = TcrisHom.galAction A P gamma f := by
      rw [TcrisHom.map_galAction, hg]
    change γFun (TcrisHom.galAction A P gamma f) = TcrisHom.galAction M P gamma (γFun f)
    rw [hγ_val hgg, hγ_val hg]
    change α (TcrisHom.galAction E P gamma g) - TcrisHom.map P u₁ (TcrisHom.galAction E P gamma g) =
      TcrisHom.galAction M P gamma (α g - TcrisHom.map P u₁ g)
    rw [hαG gamma g, TcrisHom.map_galAction]
    ext x
    change P.galAct gamma ((α g).toLinearMap x) + -(P.galAct gamma ((TcrisHom.map P u₁ g).toLinearMap x)) =
      P.galAct gamma ((α g).toLinearMap x + -((TcrisHom.map P u₁ g).toLinearMap x))
    rw [map_add, map_neg]
  obtain ⟨uA, huA⟩ := hFullA γ hγG
  refine ⟨FLModule.Hom.add u₁ (FLModule.Hom.comp S.ι uA), ?_⟩
  apply LinearMap.ext
  intro g
  change TcrisHom.map P (FLModule.Hom.add u₁ (FLModule.Hom.comp S.ι uA)) g = α g
  rw [TcrisHom.map_add_hom, TcrisHom.map_comp P S.ι uA g]
  have huA_g : TcrisHom.map P uA (TcrisHom.map P S.ι g) = γ (TcrisHom.map P S.ι g) :=
    congrArg (fun F => F (TcrisHom.map P S.ι g)) huA
  rw [huA_g, show γ (TcrisHom.map P S.ι g) = β g from hγ_val rfl]
  change TcrisHom.map P u₁ g + (α g - TcrisHom.map P u₁ g) = α g
  abel

/-- **`Ext^1` vanishing for `s < r` on `p`-torsion rank-1 FL modules:**
For `0 ≤ s < r < p - 1`, every `p`-torsion strict short exact sequence
`0 → k(r) → E → k(s) → 0` splits in `FLModule`. -/
theorem FLModule.strictShortExact_splits_of_lt {r s : ℕ} (hsr : s < r) (hr : r < p - 1)
    {E : FLModule.{0, 0} ℤ_[p] (RingHom.id ℤ_[p]) p}
    (hE : ∀ e : E.Carrier, p • e = 0)
    (S : FLModule.StrictShortExact
      (FLModule.rankOneMod (p := p) 1 r hr) E
      (FLModule.rankOneMod (p := p) 1 s (lt_trans hsr hr))) :
    S.Splits := by
  have h1 : (1 : ZpMod p 1) ∈ Submodule.map S.π.toLinearMap (E.fil s) := by
    rw [S.strict_π s]; simp [FLModule.rankOneMod]
  rcases h1 with ⟨e₀, he₀_fil, he₀_π⟩
  have hdiff_ker : E.divFrob s ⟨e₀, he₀_fil⟩ - e₀ ∈ LinearMap.ker S.π.toLinearMap := by
    rw [LinearMap.mem_ker, map_sub, S.π.comm_divFrob s ⟨e₀, he₀_fil⟩]
    have hsub : (⟨S.π.toLinearMap e₀, S.π.map_fil s ⟨e₀, he₀_fil, rfl⟩⟩ :
        (FLModule.rankOneMod (p := p) 1 s (lt_trans hsr hr)).fil s) =
        ⟨(1 : ZpMod p 1), by simp [FLModule.rankOneMod]⟩ := Subtype.ext he₀_π
    rw [hsub]
    have h1f : (FLModule.rankOneMod (p := p) 1 s (lt_trans hsr hr)).divFrob s
        ⟨(1 : ZpMod p 1), by simp [FLModule.rankOneMod]⟩ = (1 : ZpMod p 1) := by
      simp [FLModule.rankOneMod]
    rw [h1f, he₀_π, sub_self]
  rw [← S.exact] at hdiff_ker
  rcases hdiff_ker with ⟨a₀, ha₀⟩
  -- Since `s < r`, `a₀ ∈ k(r).fil s = ⊤` and `k(r).divFrob s a₀ = p^{r - s} • a₀ = 0`.
  have ha₀_fil : a₀ ∈ (FLModule.rankOneMod (p := p) 1 r hr).fil s := by
    simp [FLModule.rankOneMod, Nat.le_of_lt hsr]
  have ha₀_div : (FLModule.rankOneMod (p := p) 1 r hr).divFrob s ⟨a₀, ha₀_fil⟩ = 0 := by
    simp only [FLModule.rankOneMod, Nat.le_of_lt hsr, dite_true, LinearMap.coe_mk, AddHom.coe_mk]
    have hpow : p ^ (r - s) = p ^ (r - s - 1) * p ^ 1 := by
      rw [← pow_add]; congr 1; omega
    rw [hpow, mul_nsmul', FLModule.rankOneMod_pm_torsion 1 r hr a₀, smul_zero]
  let e₁ : E.Carrier := e₀ + S.ι.toLinearMap a₀
  have he₁_fil : e₁ ∈ E.fil s :=
    Submodule.add_mem _ he₀_fil (S.ι.map_fil s ⟨a₀, ha₀_fil, rfl⟩)
  have he₁_π : S.π.toLinearMap e₁ = (1 : ZpMod p 1) := by
    change S.π.toLinearMap (e₀ + S.ι.toLinearMap a₀) = 1
    have hπι : S.π.toLinearMap (S.ι.toLinearMap a₀) = 0 :=
      LinearMap.mem_ker.mp (S.exact ▸ ⟨a₀, rfl⟩)
    rw [map_add, he₀_π, hπι, add_zero]
  have he₁_fix : E.divFrob s ⟨e₁, he₁_fil⟩ = e₁ := by
    have hsub : (⟨e₁, he₁_fil⟩ : E.fil s) =
        ⟨e₀, he₀_fil⟩ + ⟨S.ι.toLinearMap a₀, S.ι.map_fil s ⟨a₀, ha₀_fil, rfl⟩⟩ := rfl
    rw [hsub, map_add, ← S.ι.comm_divFrob s ⟨a₀, ha₀_fil⟩, ha₀_div, map_zero, add_zero]
    change E.divFrob s ⟨e₀, he₀_fil⟩ = e₀ + S.ι.toLinearMap a₀
    rw [ha₀]; abel
  let σLin : ZpMod p 1 →ₗ[ℤ_[p]] E.Carrier :=
    Submodule.liftQ (Ideal.span {(p : ℤ_[p]) ^ 1})
      { toFun := fun a => a • e₁
        map_add' := fun a b => add_smul a b e₁
        map_smul' := fun c a => mul_smul c a e₁ }
      (by
        intro a ha
        rw [LinearMap.mem_ker]
        rcases Ideal.mem_span_singleton.mp ha with ⟨d, rfl⟩
        change ((p : ℤ_[p]) ^ 1 * d) • e₁ = 0
        rw [pow_one, mul_comm, mul_smul, Nat.cast_smul_eq_nsmul, hE e₁, smul_zero])
  have hσ_divFrob_e1 : ∀ (k j : ℕ) (hjk : j + k = s),
      E.divFrob j ⟨e₁, E.fil_antitone (by omega) he₁_fil⟩ = p ^ k • e₁ := by
    intro k
    induction k with
    | zero =>
      intro j hjk
      have hjs : j = s := by omega
      subst hjs
      simpa using he₁_fix
    | succ k ih =>
      intro j hjk
      rw [E.divFrob_succ j ⟨e₁, E.fil_antitone (by omega) he₁_fil⟩,
        ih (j + 1) (by omega), ← mul_nsmul', ← _root_.pow_succ']
  refine ⟨{
    toLinearMap := σLin
    map_fil := fun j => by
      rintro _ ⟨x, hx, rfl⟩
      by_cases hj : j ≤ s
      · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective (I := Ideal.span {(p : ℤ_[p]) ^ 1}) x
        change a • e₁ ∈ E.fil j
        exact Submodule.smul_mem _ a (E.fil_antitone hj he₁_fil)
      · simp only [FLModule.rankOneMod, hj, ↓reduceIte] at hx
        rw [(Submodule.mem_bot ℤ_[p]).mp hx, map_zero]; exact Submodule.zero_mem _
    comm_divFrob := fun j x => by
      by_cases hj : j ≤ s
      · obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (I := Ideal.span {(p : ℤ_[p]) ^ 1}) x.1
        have hx_eq : x = ⟨Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ 1}) a, by
            simp [FLModule.rankOneMod, hj]⟩ := Subtype.ext ha.symm
        rw [hx_eq]
        simp only [FLModule.rankOneMod, hj, dite_true, LinearMap.coe_mk, AddHom.coe_mk]
        rw [map_nsmul]
        change p ^ (s - j) • (a • e₁) = E.divFrob j (a • ⟨e₁, E.fil_antitone hj he₁_fil⟩)
        rw [map_smul, hσ_divFrob_e1 (s - j) j (by omega), smul_comm]
      · have hx0 : x.1 = 0 := by
          have hx := x.2
          simp only [FLModule.rankOneMod, hj, ↓reduceIte] at hx
          exact (Submodule.mem_bot ℤ_[p]).mp hx
        have hx_sub : x = 0 := Subtype.ext hx0
        subst hx_sub
        simp only [FLModule.rankOneMod, hj, dite_false, map_zero]
        exact (map_zero (E.divFrob j)).symm.trans
          (congrArg (E.divFrob j) (Subtype.ext (map_zero σLin).symm))
  }, ?_⟩
  apply FLModule.Hom.ext
  intro x
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective (I := Ideal.span {(p : ℤ_[p]) ^ 1}) x
  change S.π.toLinearMap (a • e₁) = Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ 1}) a
  rw [map_smul, he₁_π]
  change Ideal.Quotient.mk _ a * 1 = _
  rw [mul_one]

/-- `Ext^1` injectivity for `s < r` at level `n = 1`. -/
theorem TcrisHom.ext1Injective_of_lt {r s : ℕ} (hsr : s < r) (hr : r < p - 1) :
    TcrisHom.Ext1Injective (p := p) 1
      (FLModule.rankOneMod (p := p) 1 s (lt_trans hsr hr))
      (FLModule.rankOneMod (p := p) 1 r hr) :=
  fun _ hE S _ => FLModule.strictShortExact_splits_of_lt hsr hr (fun e => by simpa using hE e) S

end HigherRankFullness

end New.Congruences.FontaineLaffaille
