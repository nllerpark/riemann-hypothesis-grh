/-
Copyright (c) 2026 Park Junhu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Park Junhu
-/
import New.Congruences.FontaineLaffaille.ShadowReplacementTest
import New.Congruences.FontaineLaffaille.UnramifiedFLComparison

/-!
# General Coefficient-Ring & Unramified Twisted Cup-Vanishing

Gives a general-`O` analogue of `ShadowReplacementTest.HasFLCupVanishingRealization` and extends the Fontaine–Laffaille
3-step pullback cup-vanishing argument to arbitrary coefficient rings `O : CoeffRing ℓ` and arbitrary unramified
residue degrees `f ≥ 1` (`R_m = W_m(k) ⊗_{ℤ/ℓ^m} (O' / ℓ^m)`):

1. **Section 1 — Local Constancy (without `hloc_W`):**
   - Proves `Ainf.eventually_smul_sub_mem_span` and `Acris.eventually_galAct_sub_mem_pdFil_add_p_pow`:
     for every `x : Acris` and `n : ℕ`, `Acris.galAct g x - x ∈ Acris.pdFil p ⊔ Ideal.span {p^n}`
     for all `g` in a neighborhood of `1` in `Gp p`.
   - Proves `TcrisHom.isLocallyConstant_acrisModZMod` and `TcrisHom.isLocallyConstant_acrisModUnram`:
     for every finitely generated `FLModule` `M` over `(ZMod (p ^ n), id)` or
     `(WittMod p k n, WittMod.frob)`, the `Γ`-action on `TcrisHom M P` is locally
     constant for every `f : TcrisHom M P`.
   - Proves `ThreeStepFLPullbackTower.moduleFinite_W`: `T.W` is finitely generated
     whenever `A, Y, C` are finitely generated, so that `hloc_W` is not needed.

2. **Section 2 — Lubin–Tate Crystalline Twist & Pairing/Cup-Product Invariance:**
   - Constructs `twistLattice Y χ_tw` and `twistPairing P χ_tw`, proving exact invariance of
     `modPairing` and `IsCrystalline` preservation.
   - Uses `LubinTateColemanPeriod.exists_prescribed_weight_crystalline_char_wittFq` to shift
     all labelled Hodge–Tate weights into `[0, ℓ - 2]`.

3. **Section 3 — Projectivity of Graded Pieces over `R_m = W_m(k) ⊗ (O' / ℓ^m)`:**
   - Proves `projective_of_ringEquiv_pi_finite_free` and `gr_projective_of_saturated_splitting`,
     combining `CrystallineEssentialImage.projective_pi_of_finite_free_factors` with
     `FLModule.modPow_gr_free_of_saturated`.

4. **Section 4 — General-`O` & Unramified `R_m` Twisted 3-Step Pullback Cup-Vanishing:**
   - Constructs `GeneralUnramTwistedFLRealization` over `UnramCoeffRing p k m (O' / p^m)` with
     arbitrary unramified `k` and Lubin–Tate twist `χ_tw` (with no `hloc_W` hypothesis).
   - Proves `isCupCoboundary_of_generalUnramTwistedFLRealization` and assembles
     `dualDefect_eq_zero_of_flRealization_generalO`.

5. **Section 5 — Example over General `O : CoeffRing ℓ`.**
-/

noncomputable section

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 600000

namespace New.Congruences.FontaineLaffaille

open New New.Period New.Lift New.Variety Ideal Submodule TensorProduct

/-! ============================================================================================
## Section 1: Local Constancy on Finitely Generated `AcrisMod` Realizations
============================================================================================ -/

section AutoLocalConstancy

variable {p : ℕ} [hp : ThePrime p]

private lemma eventually_coeff_smul_eq_o6 (x : OFlat (p := p)) (g : Gp p) (n : ℕ) :
    ∀ᶠ h : Gp p in nhds g, Perfection.coeff (ModP OC p) p n (h • x) =
      Perfection.coeff (ModP OC p) p n (g • x) := by
  have : Fact p.Prime := ⟨hp.out⟩
  have h_coeff_smul (σ : Gp p) : Perfection.coeff (ModP OC p) p n (σ • x) =
      Ideal.Quotient.mk (Ideal.span {(p : OC (p := p))}) (σ • x.untiltRoot n) := by
    have h1 : σ • x = tiltMap (MulSemiringAction.toRingHom (Gp p) OC σ) x := pow_one _
    rw [h1]
    exact (coeff_tiltMap (MulSemiringAction.toRingHom (Gp p) OC σ) (x.mk_untiltRoot n)).symm
  have h_near : ∀ᶠ h : Gp p in nhds g,
      dist (h • (x.untiltRoot n).val) (g • (x.untiltRoot n).val) < ‖(p : ℂ_[p])‖ :=
    Metric.tendsto_nhds.mp (continuousAt_id.smul_const _) _
      (norm_pos_iff.mpr (Nat.cast_ne_zero.mpr (NeZero.ne p)))
  filter_upwards [h_near] with h h_dist
  rw [h_coeff_smul, h_coeff_smul, Ideal.Quotient.eq]
  simpa [Ideal.mem_span_singleton, New.valRingCp.dvd_iff_norm_le, dist_eq_norm] using h_dist.le

/-- For any nonzero `c : OFlat` and any `a : OFlat`, `c ∣ g • a - a` for all `g` near `1` in
`Gp p`. Proved directly from `eventually_coeff_smul_eq_o6` and the valuation-ring
divisibility totality of `OFlat`. -/
lemma OFlat.eventually_dvd_smul_sub {c : OFlat (p := p)} (hc : c ≠ 0) (a : OFlat (p := p)) :
    ∀ᶠ g : Gp p in nhds 1, c ∣ g • a - a := by
  have : Fact p.Prime := ⟨hp.out⟩
  have hne : ∃ n : ℕ,
      Perfection.coeff (ModP OC p) p n c ≠ Perfection.coeff (ModP OC p) p n 0 := by
    by_contra hall
    push Not at hall
    exact hc (Perfection.ext hall)
  rcases hne with ⟨n, hn⟩
  rw [map_zero] at hn
  have hev := eventually_coeff_smul_eq_o6 (p := p) a 1 n
  filter_upwards [hev] with g hg
  rw [one_smul] at hg
  rcases ValuationRing.dvd_total (R := OFlat (p := p)) c (g • a - a) with hcdvd | hdvd
  · exact hcdvd
  · exfalso
    rcases hdvd with ⟨t, ht⟩
    have hcoeff := congrArg (Perfection.coeff (ModP OC p) p n) ht
    have hm : Perfection.coeff (ModP OC p) p n ((g • a - a) * t) =
        Perfection.coeff (ModP OC p) p n (g • a - a) * Perfection.coeff (ModP OC p) p n t :=
      map_mul (Perfection.coeff (ModP OC p) p n) (g • a - a) t
    have hs : Perfection.coeff (ModP OC p) p n (g • a - a) =
        Perfection.coeff (ModP OC p) p n (g • a) - Perfection.coeff (ModP OC p) p n a :=
      map_sub (Perfection.coeff (ModP OC p) p n) (g • a) a
    rw [hm, hs, hg, sub_self, zero_mul] at hcoeff
    exact hn hcoeff

/-- Lifting congruence by `p`-th powers: in any commutative ring `R`, if `p ∣ X - Y`, then
`p ^ (k + 1) ∣ X ^ (p ^ k) - Y ^ (p ^ k)`. -/
lemma pow_p_pow_sub_pow_p_pow_dvd {R : Type*} [CommRing R] {X Y : R}
    (hXY : (p : R) ∣ X - Y) (k : ℕ) :
    (p : R) ^ (k + 1) ∣ X ^ (p ^ k) - Y ^ (p ^ k) := by
  induction k with
  | zero => simpa using hXY
  | succ k ih =>
    rcases ih with ⟨Z, hZ⟩
    have hX : X ^ (p ^ k) = Y ^ (p ^ k) + (p : R) ^ (k + 1) * Z := eq_add_of_sub_eq' hZ
    rw [pow_succ p k, pow_mul, pow_mul, hX, add_pow]
    have hsum :
        (∑ m ∈ Finset.range (p + 1),
            (Y ^ p ^ k) ^ m * ((p : R) ^ (k + 1) * Z) ^ (p - m) * (p.choose m : R)) -
          (Y ^ p ^ k) ^ p =
        ∑ m ∈ Finset.range p,
          (Y ^ p ^ k) ^ m * ((p : R) ^ (k + 1) * Z) ^ (p - m) * (p.choose m : R) := by
      rw [Finset.sum_range_succ]
      simp
    rw [hsum]
    refine Finset.dvd_sum fun m hm => ?_
    rw [Finset.mem_range] at hm
    by_cases hm0 : m = 0
    · subst hm0
      simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
        mul_pow, ← pow_mul]
      refine dvd_mul_of_dvd_left (pow_dvd_pow (p : R) ?_) _
      have hp2 : 2 ≤ p := hp.out.two_le
      nlinarith
    · have hchoose : (p : R) ∣ (p.choose m : R) :=
        Nat.cast_dvd_cast (hp.out.dvd_choose_self hm0 hm)
      have hsub_pos : 1 ≤ p - m := by omega
      have hpow_dvd : (p : R) ^ (k + 1) ∣ ((p : R) ^ (k + 1) * Z) ^ (p - m) := by
        rw [mul_pow]
        refine dvd_mul_of_dvd_left ?_ _
        rw [← pow_mul]
        exact pow_dvd_pow (p : R) (Nat.le_mul_of_pos_right (k + 1) hsub_pos)
      have hmul_dvd : (p : R) ^ (k + 1) * (p : R) ∣
          ((p : R) ^ (k + 1) * Z) ^ (p - m) * (p.choose m : R) :=
        mul_dvd_mul hpow_dvd hchoose
      rw [pow_succ (p : R) (k + 1), mul_assoc]
      exact dvd_mul_of_dvd_right hmul_dvd _

/-- `WittVector.constantCoeff (xi (p := p)) ≠ 0` in `OFlat`. -/
private lemma constantCoeff_xi_ne_zero :
    WittVector.constantCoeff (xi (p := p)) ≠ 0 := by
  intro h0
  have hmul : WittVector.constantCoeff (xi (p := p)) * WittVector.constantCoeff (tau (p := p)) =
      WittVector.constantCoeff (mu (p := p)) := by
    rw [← map_mul, xi_mul_tau]
  rw [h0, zero_mul] at hmul
  exact constantCoeff_mu_ne_zero hmul.symm

/-- Every element of `OFlat` has a `p^k`-th root. -/
private lemma OFlat.exists_pow_p_pow_eq (c : OFlat (p := p)) (k : ℕ) :
    ∃ c_k : OFlat (p := p), c_k ^ (p ^ k) = c := by
  have : Fact p.Prime := ⟨hp.out⟩
  refine ⟨(frobeniusEquiv (OFlat (p := p)) p).symm^[k] c, ?_⟩
  induction k generalizing c with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply, pow_succ, pow_mul, ih]
    simp

/-- For every `c : OFlat` and `k : ℕ`, `teichmuller p (g • c) - teichmuller p c` lies in
`Ideal.span {xi ^ p, p ^ (k + 1)}` for all `g` near `1` in `Gp p`. -/
private lemma Ainf.eventually_teichmuller_smul_sub_mem_span (c : OFlat (p := p)) (k : ℕ) :
    ∀ᶠ g : Gp p in nhds 1,
      WittVector.teichmuller p (g • c) - WittVector.teichmuller p c ∈
        Ideal.span {(xi (p := p)) ^ p, (p : Ainf (p := p)) ^ (k + 1)} := by
  have : Fact p.Prime := ⟨hp.out⟩
  obtain ⟨c_k, hc_k⟩ := OFlat.exists_pow_p_pow_eq (p := p) c k
  let I : Ideal (Ainf (p := p)) := Ideal.span {(xi (p := p)) ^ p, (p : Ainf (p := p)) ^ (k + 1)}
  have hxi_I : (xi (p := p)) ^ p ∈ I := Ideal.subset_span (by simp)
  have hp_I : (p : Ainf (p := p)) ^ (k + 1) ∈ I := Ideal.subset_span (by simp)
  -- `teichmuller p (constantCoeff xi) ≡ xi (mod p)` in `Ainf`.
  have hteich_xi_mod_p :
      (p : Ainf (p := p)) ∣ WittVector.teichmuller p (WittVector.constantCoeff (xi (p := p))) - xi := by
    rw [Witt.p_dvd_iff]
    change WittVector.constantCoeff
      (WittVector.teichmuller p (WittVector.constantCoeff (xi (p := p))) - xi) = 0
    rw [map_sub]
    change (WittVector.teichmuller p (WittVector.constantCoeff (xi (p := p)))).coeff 0 -
      WittVector.constantCoeff (xi (p := p)) = 0
    rw [WittVector.teichmuller_coeff_zero, sub_self]
  have hteich_xi_pow_mem :
      WittVector.teichmuller p ((WittVector.constantCoeff (xi (p := p))) ^ (p * p ^ k)) ∈ I := by
    have hpow : WittVector.teichmuller p ((WittVector.constantCoeff (xi (p := p))) ^ (p * p ^ k)) =
        (WittVector.teichmuller p (WittVector.constantCoeff (xi (p := p))) ^ p ^ k) ^ p := by
      rw [mul_comm, pow_mul, map_pow, map_pow]
    have hdvd := pow_p_pow_sub_pow_p_pow_dvd (p := p) hteich_xi_mod_p k
    rcases hdvd with ⟨w, hw⟩
    have h1 : WittVector.teichmuller p (WittVector.constantCoeff (xi (p := p))) ^ p ^ k =
        (xi (p := p)) ^ (p ^ k) + (p : Ainf (p := p)) ^ (k + 1) * w := eq_add_of_sub_eq' hw
    have hxi_pk : ((xi (p := p)) ^ (p ^ k)) ^ p =
        (xi (p := p)) ^ p * (xi (p := p)) ^ (p * (p ^ k - 1)) := by
      rw [← pow_mul, ← pow_add, mul_comm (p ^ k) p]
      congr 1
      have hpos : 1 ≤ p ^ k := Nat.one_le_pow k p hp.out.pos
      have : p + p * (p ^ k - 1) = p * (1 + (p ^ k - 1)) := by ring
      rw [this, Nat.add_sub_of_le hpos]
    have hmem_base : ((xi (p := p)) ^ (p ^ k)) ^ p ∈ I := by
      rw [hxi_pk]
      exact Ideal.mul_mem_right _ I hxi_I
    rw [hpow, h1, add_pow]
    refine Submodule.sum_mem I fun m hm => ?_
    rw [Finset.mem_range] at hm
    by_cases hmp : m = p
    · subst hmp
      simpa using hmem_base
    · have hsub_pos : 1 ≤ p - m := by omega
      have hpow_dvd : (p : Ainf (p := p)) ^ (k + 1) ∣ ((p : Ainf (p := p)) ^ (k + 1) * w) ^ (p - m) := by
        rw [mul_pow]
        refine dvd_mul_of_dvd_left ?_ _
        rw [← pow_mul]
        exact pow_dvd_pow _ (Nat.le_mul_of_pos_right (k + 1) hsub_pos)
      rcases hpow_dvd with ⟨u, hu⟩
      rw [hu]
      have hrearr :
          ((xi (p := p)) ^ p ^ k) ^ m * ((p : Ainf (p := p)) ^ (k + 1) * u) * (p.choose m : Ainf (p := p)) =
            (((xi (p := p)) ^ p ^ k) ^ m * u * (p.choose m : Ainf (p := p))) * (p : Ainf (p := p)) ^ (k + 1) := by
        ring
      rw [hrearr]
      exact Ideal.mul_mem_left I _ hp_I
  have hc_xi_ne : (WittVector.constantCoeff (xi (p := p))) ^ (p * p ^ k) ≠ 0 :=
    pow_ne_zero _ (constantCoeff_xi_ne_zero (p := p))
  filter_upwards [OFlat.eventually_dvd_smul_sub hc_xi_ne c_k] with g hg
  rcases hg with ⟨d, hd⟩
  set e_k : OFlat (p := p) := g • c_k - c_k
  have he_k_eq : g • c_k = c_k + e_k := (add_sub_cancel c_k (g • c_k)).symm
  have hmod_p :
      (p : Ainf (p := p)) ∣
        WittVector.teichmuller p (g • c_k) - (WittVector.teichmuller p c_k + WittVector.teichmuller p e_k) := by
    rw [Witt.p_dvd_iff]
    change WittVector.constantCoeff
      (WittVector.teichmuller p (g • c_k) - (WittVector.teichmuller p c_k + WittVector.teichmuller p e_k)) = 0
    rw [map_sub, map_add]
    change (WittVector.teichmuller p (g • c_k)).coeff 0 -
      ((WittVector.teichmuller p c_k).coeff 0 + (WittVector.teichmuller p e_k).coeff 0) = 0
    rw [WittVector.teichmuller_coeff_zero, WittVector.teichmuller_coeff_zero,
      WittVector.teichmuller_coeff_zero, he_k_eq, sub_self]
  have hpow_dvd := pow_p_pow_sub_pow_p_pow_dvd (p := p) hmod_p k
  have hLHS : WittVector.teichmuller p (g • c_k) ^ (p ^ k) = WittVector.teichmuller p (g • c) := by
    rw [← map_pow]
    congr 1
    have hpow_g : (g • c_k) ^ (p ^ k) = g • (c_k ^ (p ^ k)) :=
      (map_pow (MulSemiringAction.toRingHom (Gp p) (OFlat (p := p)) g) c_k (p ^ k)).symm
    rw [hpow_g, hc_k]
  have hbase : WittVector.teichmuller p c_k ^ (p ^ k) = WittVector.teichmuller p c := by
    rw [← map_pow, hc_k]
  have hteich_ek_I : WittVector.teichmuller p e_k ∈ I := by
    have : e_k = (WittVector.constantCoeff (xi (p := p))) ^ (p * p ^ k) * d := hd
    rw [this, map_mul]
    exact Ideal.mul_mem_right _ I hteich_xi_pow_mem
  have hdiff_I :
      (WittVector.teichmuller p c_k + WittVector.teichmuller p e_k) ^ (p ^ k) -
        WittVector.teichmuller p c_k ^ (p ^ k) ∈ I := by
    rw [add_pow]
    have hsplit :
        (∑ m ∈ Finset.range (p ^ k + 1),
            WittVector.teichmuller p c_k ^ m * WittVector.teichmuller p e_k ^ (p ^ k - m) *
              ((p ^ k).choose m : Ainf (p := p))) -
          WittVector.teichmuller p c_k ^ (p ^ k) =
        ∑ m ∈ Finset.range (p ^ k),
          WittVector.teichmuller p c_k ^ m * WittVector.teichmuller p e_k ^ (p ^ k - m) *
            ((p ^ k).choose m : Ainf (p := p)) := by
      rw [Finset.sum_range_succ]
      simp
    rw [hsplit]
    refine Submodule.sum_mem I fun m hm => ?_
    rw [Finset.mem_range] at hm
    have hpos : 1 ≤ p ^ k - m := by omega
    have hpow_I : WittVector.teichmuller p e_k ^ (p ^ k - m) ∈ I := by
      rw [← Nat.sub_add_cancel hpos, pow_succ]
      exact Ideal.mul_mem_left I _ hteich_ek_I
    rw [mul_assoc]
    exact Ideal.mul_mem_left I _ (Ideal.mul_mem_right _ I hpow_I)
  rcases hpow_dvd with ⟨w, hw⟩
  have h1_I :
      WittVector.teichmuller p (g • c) -
        (WittVector.teichmuller p c_k + WittVector.teichmuller p e_k) ^ (p ^ k) ∈ I := by
    rw [← hLHS, hw]
    exact Ideal.mul_mem_right _ I hp_I
  have htot := Submodule.add_mem I h1_I (hbase ▸ hdiff_I)
  convert htot using 1
  ring

set_option maxHeartbeats 1600000 in
/-- For every `a : Ainf` and `n : ℕ`, `g • a - a ∈ Ideal.span {xi ^ p, p ^ n}` for all `g`
near `1` in `Gp p`. -/
theorem Ainf.eventually_smul_sub_mem_span (a : Ainf (p := p)) (n : ℕ) :
    ∀ᶠ g : Gp p in nhds 1,
      g • a - a ∈ Ideal.span {(xi (p := p)) ^ p, (p : Ainf (p := p)) ^ n} := by
  have : Fact p.Prime := ⟨hp.out⟩
  induction n generalizing a with
  | zero =>
    filter_upwards with g
    have h1 : (1 : Ainf (p := p)) ∈ Ideal.span {(xi (p := p)) ^ p, (p : Ainf (p := p)) ^ 0} := by
      rw [pow_zero]
      exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
    rw [Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one]
    trivial
  | succ n ih =>
    have hp_dvd : (p : Ainf (p := p)) ∣ a - WittVector.teichmuller p (a.coeff 0) := by
      rw [Witt.p_dvd_iff]
      change WittVector.constantCoeff (a - WittVector.teichmuller p (a.coeff 0)) = 0
      rw [map_sub]
      change a.coeff 0 - (WittVector.teichmuller p (a.coeff 0)).coeff 0 = 0
      rw [WittVector.teichmuller_coeff_zero, sub_self]
    rcases hp_dvd with ⟨a', ha'⟩
    have ha_eq : a = WittVector.teichmuller p (a.coeff 0) + (p : Ainf (p := p)) * a' :=
      eq_add_of_sub_eq' ha'
    filter_upwards [Ainf.eventually_teichmuller_smul_sub_mem_span (a.coeff 0) n, ih a'] with g hteich ha'g
    have hsmul_teich : g • WittVector.teichmuller p (a.coeff 0) =
        WittVector.teichmuller p (g • a.coeff 0) := by
      have h1 : ((Multiplicative.ofAdd 0, g) : FrobGal (p := p)) •
          WittVector.teichmuller p (a.coeff 0) = g • WittVector.teichmuller p (a.coeff 0) :=
        FrobGal.smul_def 0 g (WittVector.teichmuller p (a.coeff 0))
      have h2 : ((Multiplicative.ofAdd 0, g) : FrobGal (p := p)) • a.coeff 0 = g • a.coeff 0 :=
        FrobGal.smul_def 0 g (a.coeff 0)
      rw [← h1, ← h2]
      exact smul_teichmuller (p := p) (Multiplicative.ofAdd 0, g) (a.coeff 0)
    have hsmul_p : g • ((p : Ainf (p := p)) * a') = (p : Ainf (p := p)) * (g • a') := by
      rw [smul_mul']
      congr 1
      exact map_natCast (MulSemiringAction.toRingHom (Gp p) (Ainf (p := p)) g) p
    have hga : g • a = WittVector.teichmuller p (g • a.coeff 0) + (p : Ainf (p := p)) * (g • a') := by
      calc g • a = g • (WittVector.teichmuller p (a.coeff 0) + (p : Ainf (p := p)) * a') :=
            congrArg (g • ·) ha_eq
        _ = g • WittVector.teichmuller p (a.coeff 0) + g • ((p : Ainf (p := p)) * a') :=
            smul_add g _ _
        _ = WittVector.teichmuller p (g • a.coeff 0) + (p : Ainf (p := p)) * (g • a') := by
            rw [hsmul_teich, hsmul_p]
    have hdecomp : g • a - a =
        (WittVector.teichmuller p (g • a.coeff 0) - WittVector.teichmuller p (a.coeff 0)) +
          (p : Ainf (p := p)) * (g • a' - a') := by
      calc g • a - a
          = (WittVector.teichmuller p (g • a.coeff 0) + (p : Ainf (p := p)) * (g • a')) -
              (WittVector.teichmuller p (a.coeff 0) + (p : Ainf (p := p)) * a') := by
            rw [hga, ← ha_eq]
        _ = (WittVector.teichmuller p (g • a.coeff 0) - WittVector.teichmuller p (a.coeff 0)) +
              ((p : Ainf (p := p)) * (g • a') - (p : Ainf (p := p)) * a') :=
            add_sub_add_comm _ _ _ _
        _ = (WittVector.teichmuller p (g • a.coeff 0) - WittVector.teichmuller p (a.coeff 0)) +
              (p : Ainf (p := p)) * (g • a' - a') := by
            rw [mul_sub]
    rw [hdecomp]
    refine Submodule.add_mem _ hteich ?_
    rcases Ideal.mem_span_pair.mp ha'g with ⟨u, v, huv⟩
    rw [Ideal.mem_span_pair]
    refine ⟨(p : Ainf (p := p)) * u, v, ?_⟩
    rw [← huv, mul_add, mul_assoc, ← mul_assoc (p : Ainf (p := p)) v, mul_comm (p : Ainf (p := p)) v,
      mul_assoc v, ← pow_succ']

/-- **Key Continuity Lemma on `A_cris`:** For every `x : Acris` and every `n : ℕ`,
`Acris.galAct g x - x ∈ Acris.pdFil p ⊔ Ideal.span {p ^ n}` for all `g` near `1` in `Gp p`. -/
theorem Acris.eventually_galAct_sub_mem_pdFil_add_p_pow (x : Acris (p := p)) (n : ℕ) :
    ∀ᶠ g : Gp p in nhds 1,
      Acris.galAct (p := p) g x - x ∈
        Acris.pdFil (p := p) p ⊔ Ideal.span {(p : Acris (p := p)) ^ n} := by
  obtain ⟨a, y, hy_pd, rfl⟩ := Acris.exists_ofAinf_add_mem_pdFil x
  filter_upwards [Ainf.eventually_smul_sub_mem_span (p := p) a n] with g hg
  have hgal_add : Acris.galAct (p := p) g (Acris.ofAinf a + y) - (Acris.ofAinf a + y) =
      Acris.ofAinf (g • a - a) + (Acris.galAct (p := p) g y - y) := by
    have h1 : Acris.galAct (p := p) g (Acris.ofAinf a + y) =
        Acris.ofAinf (g • a) + Acris.galAct (p := p) g y := by
      rw [map_add, Acris.galAct, Acris.act_ofAinf]
      rfl
    rw [h1, map_sub]
    ring
  rw [hgal_add]
  refine Submodule.add_mem _ ?_ (Submodule.mem_sup_left
    (Submodule.sub_mem _ (Acris.galAct_mem_pdFil g p hy_pd) hy_pd))
  have hle : Ideal.span {(xi (p := p)) ^ p, (p : Ainf (p := p)) ^ n} ≤
      (Acris.pdFil (p := p) p ⊔ Ideal.span {(p : Acris (p := p)) ^ n}).comap
        (Acris.ofAinf (p := p)).toRingHom := by
    rw [Ideal.span_le]
    rintro z (rfl | rfl)
    · show Acris.ofAinf ((xi (p := p)) ^ p) ∈
        Acris.pdFil (p := p) p ⊔ Ideal.span {(p : Acris (p := p)) ^ n}
      refine Submodule.mem_sup_left ?_
      rw [map_pow, ← Acris.factorial_mul_pd p (Acris.ofAinf (xi (p := p))) Acris.ofAinf_xi_mem_pdIdeal]
      exact Ideal.mul_mem_left _ _ (Acris.pd_xi_mem_pdFil p)
    · show Acris.ofAinf ((p : Ainf (p := p)) ^ n) ∈
        Acris.pdFil (p := p) p ⊔ Ideal.span {(p : Acris (p := p)) ^ n}
      refine Submodule.mem_sup_right ?_
      rw [map_pow, map_natCast]
      exact Ideal.subset_span rfl
  exact hle hg

set_option maxHeartbeats 2400000 in
/-- Induction step for local constancy on any `AcrisMod n`-valued FL realization
(carrier-cast-free): for any finitely generated `M : FLModule R σ p` and any `R`-linear
filtration/Frobenius-compatible map `f : M.Carrier →+ AcrisMod n` (where `R` acts on `AcrisMod n`
via a `Γ`-fixed ring hom `toMod : R →+* AcrisMod n`), `AcrisMod.galAct n (ψ g) (f x) = f x`
for all `x : M.Carrier` and all `g` in a neighborhood of `1` in `Γ`. -/
private lemma eventually_acrisMod_galAct_eq_of_fg
    {R : Type*} [CommRing R] {σ : R →+* R}
    {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
    (ψ : Γ →* Gp p) (hψ_cont : Continuous ψ)
    (n : ℕ)
    (toMod : R →+* AcrisMod (p := p) n)
    (htoMod_gal : ∀ (g : Γ) (r : R), AcrisMod.galAct (p := p) n (ψ g) (toMod r) = toMod r)
    (M : FLModule R σ p) [hfin : Module.Finite R M.Carrier]
    (f : M.Carrier →+ AcrisMod (p := p) n)
    (hf_smul : ∀ (r : R) (x : M.Carrier), f (r • x) = toMod r * f x)
    (hf_fil : ∀ (r : ℕ), r ≤ p - 1 → ∀ x ∈ M.fil r, f x ∈ AcrisMod.fil (p := p) n r)
    (hf_divFrob : ∀ (r : ℕ) (hr : r ≤ p - 1) (x : M.fil r),
      f (M.divFrob r x) = AcrisMod.divFrob (p := p) n r hr ⟨f x.1, hf_fil r hr x.1 x.2⟩) :
    ∀ᶠ g : Γ in nhds 1, ∀ x : M.Carrier,
      AcrisMod.galAct (p := p) n (ψ g) (f x) = f x := by
  -- Prove by induction on `k ≤ n` that `∀ᶠ g in nhds 1, ∀ x, proj hk (galAct (ψ g) (f x) - f x) = 0`.
  suffices hInd : ∀ (k : ℕ) (hk : k ≤ n),
      ∀ᶠ g : Γ in nhds 1, ∀ x : M.Carrier,
        AcrisMod.proj (p := p) hk (AcrisMod.galAct (p := p) n (ψ g) (f x) - f x) = 0 by
    filter_upwards [hInd n le_rfl] with g hg x
    have h0 := hg x
    rw [AcrisMod.proj_refl] at h0
    exact sub_eq_zero.mp h0
  intro k
  induction k with
  | zero =>
    intro hk
    filter_upwards with g x
    have h10 : (1 : AcrisMod (p := p) 0) = 0 := by
      simpa using AcrisMod.natCast_p_pow_eq_zero (p := p) 0
    set z : AcrisMod (p := p) 0 := AcrisMod.proj (p := p) hk _
    calc z = 1 * z := (one_mul z).symm
      _ = 0 * z := by rw [h10]
      _ = 0 := zero_mul z
  | succ k ih =>
    intro hk
    have hk_le : k ≤ n := Nat.le_of_succ_le hk
    obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := R) (M := M.Carrier)
    have hLift : ∀ s : M.Carrier, ∃ a : Acris (p := p), AcrisMod.mk (p := p) n a = f s :=
      fun s => Ideal.Quotient.mk_surjective (I := Ideal.span {(p : Acris (p := p)) ^ n}) (f s)
    choose xLift hxLift using hLift
    have hcont1 : Filter.Tendsto ψ (nhds (1 : Γ)) (nhds (1 : Gp p)) := by
      have := hψ_cont.tendsto (1 : Γ)
      rwa [map_one] at this
    have hGenEv : ∀ᶠ g : Γ in nhds 1, ∀ s ∈ S,
        Acris.galAct (p := p) (ψ g) (xLift s) - xLift s ∈
          Acris.pdFil (p := p) p ⊔ Ideal.span {(p : Acris (p := p)) ^ (k + 1)} := by
      rw [Filter.eventually_all_finset]
      intro s _
      exact hcont1.eventually (Acris.eventually_galAct_sub_mem_pdFil_add_p_pow (xLift s) (k + 1))
    filter_upwards [ih hk_le, hGenEv] with g hgk hgs
    let δ : M.Carrier → AcrisMod (p := p) n := fun x =>
      AcrisMod.galAct (p := p) n (ψ g) (f x) - f x
    have hδ_zero : δ 0 = 0 := by simp [δ]
    have hδ_add : ∀ x y : M.Carrier, δ (x + y) = δ x + δ y := fun x y => by
      dsimp only [δ]; simp only [map_add]; abel
    have hδ_smul : ∀ (r : R) (x : M.Carrier), δ (r • x) = toMod r * δ x := by
      intro r x
      dsimp only [δ]
      rw [hf_smul r x, map_mul, htoMod_gal g r, mul_sub]
    have hδ_fil : ∀ (r : ℕ), r ≤ p - 1 → ∀ x ∈ M.fil r, δ x ∈ AcrisMod.fil (p := p) n r :=
      fun r hr x hx => Submodule.sub_mem _ (AcrisMod.galAct_mem_fil n (ψ g) r (hf_fil r hr x hx))
        (hf_fil r hr x hx)
    have hδ_divFrob : ∀ (r : ℕ) (hr : r ≤ p - 1) (x : M.fil r),
        δ (M.divFrob r x) = AcrisMod.divFrob (p := p) n r hr ⟨δ x.1, hδ_fil r hr x.1 x.2⟩ := by
      intro r hr x
      change AcrisMod.galAct (p := p) n (ψ g) (f (M.divFrob r x)) - f (M.divFrob r x) = _
      rw [hf_divFrob r hr x, AcrisMod.galAct_divFrob n (ψ g) r hr ⟨f x.1, hf_fil r hr x.1 x.2⟩]
      have hsub : (⟨δ x.1, hδ_fil r hr x.1 x.2⟩ : (AcrisMod.fil (p := p) n r).restrictScalars ℤ_[p]) =
          ⟨AcrisMod.galAct (p := p) n (ψ g) (f x.1),
            AcrisMod.galAct_mem_fil n (ψ g) r (hf_fil r hr x.1 x.2)⟩ -
          ⟨f x.1, hf_fil r hr x.1 x.2⟩ := Subtype.ext rfl
      have hmap := LinearMap.map_sub (AcrisMod.divFrob (p := p) n r hr)
        ⟨AcrisMod.galAct (p := p) n (ψ g) (f x.1),
          AcrisMod.galAct_mem_fil n (ψ g) r (hf_fil r hr x.1 x.2)⟩
        ⟨f x.1, hf_fil r hr x.1 x.2⟩
      exact hmap.symm.trans (congrArg (AcrisMod.divFrob (p := p) n r hr) hsub.symm)
    -- Step A: Every `x : M.Carrier` has `proj hk (δ x) = mk (k + 1) (p^k * u + p^(k+1) * v)` with `u ∈ pdFil p`.
    have hSpan : ∀ x : M.Carrier,
        ∃ (u v : Acris (p := p)), u ∈ Acris.pdFil (p := p) p ∧
          AcrisMod.proj (p := p) hk (δ x) =
            AcrisMod.mk (p := p) (k + 1) ((p : Acris (p := p)) ^ k * u + (p : Acris (p := p)) ^ (k + 1) * v) := by
      intro x
      have hx_mem : x ∈ Submodule.span R (S : Set M.Carrier) := by rw [hS]; trivial
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hx_mem
      · intro s hs
        rcases Submodule.mem_sup.mp (hgs s hs) with ⟨a_pd, ha_pd, b_pow, hb_pow, hsum⟩
        rcases Ideal.mem_span_singleton.mp hb_pow with ⟨b, rfl⟩
        have hδs : δ s = AcrisMod.mk (p := p) n (Acris.galAct (p := p) (ψ g) (xLift s) - xLift s) := by
          dsimp only [δ]
          rw [← hxLift s, AcrisMod.galAct_mk]
          exact (RingHom.map_sub (AcrisMod.mk (p := p) n).toRingHom _ _).symm
        have hpk0 : AcrisMod.mk (p := p) k (Acris.galAct (p := p) (ψ g) (xLift s) - xLift s) = 0 := by
          have h1 : AcrisMod.proj (p := p) hk_le (δ s) = 0 := hgk s
          rw [hδs, AcrisMod.proj_mk] at h1
          exact h1
        have hmem_k : Acris.galAct (p := p) (ψ g) (xLift s) - xLift s ∈
            Ideal.span {(p : Acris (p := p)) ^ k} :=
          Ideal.Quotient.eq_zero_iff_mem.mp hpk0
        rcases Ideal.mem_span_singleton.mp hmem_k with ⟨z, hz⟩
        have hsat_in : (p : Acris (p := p)) ^ k * (z - (p : Acris (p := p)) * b) ∈ Acris.pdFil (p := p) p := by
          have heq : (p : Acris (p := p)) ^ k * (z - (p : Acris (p := p)) * b) = a_pd := by
            have h1 : (p : Acris (p := p)) ^ k * z = a_pd + (p : Acris (p := p)) ^ (k + 1) * b :=
              hz.symm.trans hsum.symm
            rw [mul_sub, ← mul_assoc, ← pow_succ, h1, add_sub_cancel_right]
          rw [heq]
          exact ha_pd
        have hu_pd : z - (p : Acris (p := p)) * b ∈ Acris.pdFil (p := p) p :=
          Acris.pdFil_p_pow_saturated (p := p) le_rfl k hsat_in
        refine ⟨z - (p : Acris (p := p)) * b, b, hu_pd, ?_⟩
        rw [hδs, AcrisMod.proj_mk, hz]
        congr 1
        rw [mul_sub, ← mul_assoc, ← pow_succ, sub_add_cancel]
      · refine ⟨0, 0, Submodule.zero_mem _, ?_⟩
        rw [hδ_zero, map_zero, mul_zero, mul_zero, add_zero, map_zero]
      · rintro x₁ x₂ _ _ ⟨u₁, v₁, hu₁, h₁⟩ ⟨u₂, v₂, hu₂, h₂⟩
        refine ⟨u₁ + u₂, v₁ + v₂, Submodule.add_mem _ hu₁ hu₂, ?_⟩
        rw [hδ_add, map_add, h₁, h₂, ← map_add (AcrisMod.mk (p := p) (k + 1))]
        congr 1
        rw [mul_add, mul_add]
        abel
      · rintro r x₁ _ ⟨u₁, v₁, hu₁, h₁⟩
        obtain ⟨c₀, hc₀⟩ := Ideal.Quotient.mk_surjective (I := Ideal.span {(p : Acris (p := p)) ^ n}) (toMod r)
        have hc₀' : AcrisMod.mk (p := p) n c₀ = toMod r := hc₀
        refine ⟨c₀ * u₁, c₀ * v₁, Ideal.mul_mem_left _ c₀ hu₁, ?_⟩
        rw [hδ_smul r x₁, map_mul, ← hc₀', AcrisMod.proj_mk, h₁,
          ← map_mul (AcrisMod.mk (p := p) (k + 1))]
        congr 1
        rw [mul_add, mul_left_comm c₀, mul_left_comm c₀]
    -- Step B: For every `i < p - 1` and `x ∈ M.fil i`, `proj hk (δ (M.divFrob i x)) = 0`.
    have hDivZero : ∀ (i : Fin (p - 1)) (x : M.fil i.1),
        AcrisMod.proj (p := p) hk (δ (M.divFrob i.1 x)) = 0 := by
      intro i x
      have hi_lt : i.1 < p - 1 := i.2
      have hi_le : i.1 ≤ p - 1 := Nat.le_of_lt hi_lt
      rw [hδ_divFrob i.1 hi_le x, AcrisMod.proj_divFrob]
      obtain ⟨a, ha_pd, ha_eq⟩ := AcrisMod.exists_lift_mem_pdFil n i.1 (hδ_fil i.1 hi_le x.1 x.2)
      obtain ⟨u, v, hu_pd, hux⟩ := hSpan x.1
      have hproj_a : AcrisMod.mk (p := p) (k + 1) a =
          AcrisMod.mk (p := p) (k + 1) ((p : Acris (p := p)) ^ k * u + (p : Acris (p := p)) ^ (k + 1) * v) := by
        rw [← AcrisMod.proj_mk hk, ha_eq, hux]
      have hdiff_mem : a - ((p : Acris (p := p)) ^ k * u + (p : Acris (p := p)) ^ (k + 1) * v) ∈
          Ideal.span {(p : Acris (p := p)) ^ (k + 1)} :=
        Ideal.Quotient.eq.mp hproj_a
      rcases Ideal.mem_span_singleton.mp hdiff_mem with ⟨w, hw⟩
      have ha_decomp : a = (p : Acris (p := p)) ^ k * u + (p : Acris (p := p)) ^ (k + 1) * (v + w) := by
        rw [mul_add, ← add_assoc, ← hw, add_sub_cancel]
      have hu_i : u ∈ Acris.pdFil (p := p) i.1 := Acris.pdFil_antitone (by omega) hu_pd
      have hvw_pd : v + w ∈ Acris.pdFil (p := p) i.1 := by
        apply Acris.pdFil_p_pow_saturated (p := p) (by omega : i.1 ≤ p) (k + 1)
        have : (p : Acris (p := p)) ^ (k + 1) * (v + w) = a - (p : Acris (p := p)) ^ k * u := by
          rw [ha_decomp, add_sub_cancel_left]
        rw [this]
        exact Submodule.sub_mem _ ha_pd (Ideal.mul_mem_left _ _ hu_i)
      have hsub_eq : (⟨AcrisMod.proj (p := p) hk (δ x.1),
          AcrisMod.proj_mem_fil hk i.1 (hδ_fil i.1 hi_le x.1 x.2)⟩ :
            (AcrisMod.fil (p := p) (k + 1) i.1).restrictScalars ℤ_[p]) =
          ⟨AcrisMod.mk (p := p) (k + 1) a, Ideal.mem_map_of_mem _ ha_pd⟩ :=
        Subtype.ext (by dsimp only; rw [← ha_eq, AcrisMod.proj_mk])
      refine (congrArg (AcrisMod.divFrob (p := p) (k + 1) i.1 hi_le) hsub_eq).trans ?_
      refine (AcrisMod.divFrob_mk (p := p) (k + 1) i.1 hi_le ⟨a, ha_pd⟩).trans ?_
      have ha_sub : (⟨a, ha_pd⟩ : Acris.pdFil (p := p) i.1) =
          ((p : ℤ_[p]) ^ k) • (⟨u, hu_i⟩ : Acris.pdFil (p := p) i.1) +
            ((p : ℤ_[p]) ^ (k + 1)) • (⟨v + w, hvw_pd⟩ : Acris.pdFil (p := p) i.1) := by
        apply Subtype.ext
        change a = ((p : ℤ_[p]) ^ k) • u + ((p : ℤ_[p]) ^ (k + 1)) • (v + w)
        simp only [Algebra.smul_def, map_pow, map_natCast]
        exact ha_decomp
      rw [ha_sub, map_add, map_smul, map_smul]
      obtain ⟨q, hq⟩ := Acris.p_dvd_divFrob_of_mem_pdFil_p hi_lt hu_pd
      have hdiv_u : Acris.divFrob i.1 hi_le ⟨u, hu_i⟩ = (p : Acris (p := p)) * q := hq
      rw [hdiv_u]
      simp only [Algebra.smul_def, map_pow, map_natCast]
      have hmul_p : (p : Acris (p := p)) ^ k * ((p : Acris (p := p)) * q) +
          (p : Acris (p := p)) ^ (k + 1) * Acris.divFrob i.1 hi_le ⟨v + w, hvw_pd⟩ =
          (p : Acris (p := p)) ^ (k + 1) * (q + Acris.divFrob i.1 hi_le ⟨v + w, hvw_pd⟩) := by
        rw [← mul_assoc, ← pow_succ, ← mul_add]
      rw [hmul_p]
      show Ideal.Quotient.mk (Ideal.span {(p : Acris (p := p)) ^ (k + 1)}) _ = 0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ⟨_, rfl⟩)
    -- Step C: `⋃ i < p - 1, range (M.divFrob i)` spans `M.Carrier`, so `proj hk (δ x) = 0` for all `x`.
    intro x
    change AcrisMod.proj (p := p) hk (δ x) = 0
    have hx_span : x ∈ Submodule.span R (⋃ i : Fin (p - 1), Set.range (M.divFrob i.1)) := by
      rw [M.span_range_divFrob]; trivial
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx_span
    · rintro _ ⟨_, ⟨i, rfl⟩, ⟨y, rfl⟩⟩
      exact hDivZero i y
    · rw [hδ_zero]
      exact (AcrisMod.proj (p := p) hk).map_zero'
    · intro x₁ x₂ _ _ h₁ h₂
      rw [hδ_add]
      refine ((AcrisMod.proj (p := p) hk).map_add' (δ x₁) (δ x₂)).trans ?_
      change AcrisMod.proj (p := p) hk (δ x₁) + AcrisMod.proj (p := p) hk (δ x₂) = 0
      rw [h₁, h₂, add_zero]
    · intro r x₁ _ h₁
      have hmul := (AcrisMod.proj (p := p) hk).map_mul' (toMod r) (δ x₁)
      change AcrisMod.proj (p := p) hk (toMod r * δ x₁) =
        AcrisMod.proj (p := p) hk (toMod r) * AcrisMod.proj (p := p) hk (δ x₁) at hmul
      rw [hδ_smul r x₁, hmul, h₁, mul_zero]

/-- **Local Constancy over `ZMod (p ^ n)` (`AcrisModPeriodTargetZMod`):**
For every finitely generated `FLModule` `M` over `(ZMod (p ^ n), id)` and every continuous
`ψ : Γ →* Gp p`, the `Γ`-action on `TcrisHom M ((AcrisModPeriodTargetZMod n).compGroupHom ψ)`
is locally constant. -/
theorem TcrisHom.isLocallyConstant_acrisModZMod
    {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    (ψ : Γ →* Gp p) (hψ_cont : Continuous ψ)
    (n : ℕ)
    (M : FLModule (ZMod (p ^ n)) (RingHom.id (ZMod (p ^ n))) p)
    [Module.Finite (ZMod (p ^ n)) M.Carrier]
    (f : TcrisHom M ((AcrisModPeriodTargetZMod (p := p) n).compGroupHom ψ)) :
    IsLocallyConstant (fun g : Γ =>
      TcrisHom.rep M ((AcrisModPeriodTargetZMod (p := p) n).compGroupHom ψ) g f) := by
  refine TcrisHom.isLocallyConstant_of_open_stabilizer f ?_
  have hev := eventually_acrisMod_galAct_eq_of_fg ψ hψ_cont n
    (AcrisMod.fromZMod (p := p) n)
    (fun g r => by rw [AcrisMod.fromZMod_apply, map_natCast])
    M f.toLinearMap.toAddMonoidHom
    (fun r x => f.toLinearMap.map_smul' r x)
    (fun r hr x hx => f.map_fil r hr ⟨x, hx, rfl⟩)
    (fun r hr x => f.comm_divFrob r hr x)
  filter_upwards [hev] with g hg
  exact TcrisHom.ext hg

/-- **Local Constancy over Unramified `(WittMod p k n, WittMod.frob)` (`AcrisModUnramTarget`):**
For every char-`p` ring `k`, every `ι : k →+* OFlat`, every continuous `ψ : Γ →* Gp p` fixing `ι`,
and every finitely generated `FLModule` `M` over `(WittMod p k n, WittMod.frob)`, the `Γ`-action on
`TcrisHom M (AcrisModUnramTarget ι n ψ hfix)` is locally constant. -/
theorem TcrisHom.isLocallyConstant_acrisModUnram
    {k : Type*} [CommRing k] [CharP k p]
    (ι : k →+* OFlat (p := p)) (n : ℕ)
    {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    (ψ : Γ →* Gp p) (hψ_cont : Continuous ψ)
    (hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x)
    (M : FLModule (@WittMod p ⟨hp.out⟩ k _ n) (@WittMod.frob p ⟨hp.out⟩ k _ _ n) p)
    [Module.Finite (@WittMod p ⟨hp.out⟩ k _ n) M.Carrier]
    (f : TcrisHom M (AcrisModUnramTarget (p := p) ι n ψ hfix)) :
    IsLocallyConstant (fun g : Γ =>
      TcrisHom.galAction M (AcrisModUnramTarget (p := p) ι n ψ hfix) g f) := by
  have : Fact p.Prime := ⟨hp.out⟩
  refine TcrisHom.isLocallyConstant_of_open_stabilizer f ?_
  have htoMod_gal : ∀ (g : Γ) (r : WittMod p k n),
      AcrisMod.galAct (p := p) n (ψ g) (AcrisMod.ofWittMod (p := p) ι n r) =
        AcrisMod.ofWittMod (p := p) ι n r := by
    intro g r
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective (I := Ideal.span {(p : WittVector p k) ^ n}) r
    change AcrisMod.galAct (p := p) n (ψ g) (AcrisMod.ofWittMod ι n (WittMod.mk p k n w)) = _
    rw [AcrisMod.ofWittMod_mk, AcrisMod.galAct_mk, Acris.galAct_ofWitt ι (ψ g) (hfix g) w]
    rfl
  have hev := eventually_acrisMod_galAct_eq_of_fg ψ hψ_cont n
    (AcrisMod.ofWittMod (p := p) ι n) htoMod_gal
    M f.toLinearMap.toAddMonoidHom
    (fun r x => f.toLinearMap.map_smul' r x)
    (fun r hr x hx => f.map_fil r hr ⟨x, hx, rfl⟩)
    (fun r hr x => f.comm_divFrob r hr x)
  filter_upwards [hev] with g hg
  exact TcrisHom.ext hg

/-- `Module.Finite` is closed under extensions (short exact sequences of `R`-modules). -/
lemma moduleFinite_of_shortExact {R A E B : Type*} [CommRing R]
    [AddCommGroup A] [Module R A] [AddCommGroup E] [Module R E] [AddCommGroup B] [Module R B]
    (ι : A →ₗ[R] E) (π : E →ₗ[R] B) (hπ : Function.Surjective π)
    (hex : LinearMap.range ι = LinearMap.ker π)
    [Module.Finite R A] [Module.Finite R B] :
    Module.Finite R E := by
  obtain ⟨SA, hSA⟩ := Module.Finite.fg_top (R := R) (M := A)
  obtain ⟨SB, hSB⟩ := Module.Finite.fg_top (R := R) (M := B)
  choose lift hlift using hπ
  classical
  refine ⟨⟨SA.image ι ∪ SB.image lift, ?_⟩⟩
  rw [eq_top_iff]
  intro e _
  have hπe : π e ∈ Submodule.span R (SB : Set B) := by rw [hSB]; trivial
  have hlift_mem : ∃ e₁ ∈ Submodule.span R (SB.image lift : Set E), π e₁ = π e := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hπe
    · intro b hb
      exact ⟨lift b, Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem lift hb)), hlift b⟩
    · exact ⟨0, Submodule.zero_mem _, map_zero π⟩
    · rintro b₁ b₂ _ _ ⟨e₁, he₁, h₁⟩ ⟨e₂, he₂, h₂⟩
      exact ⟨e₁ + e₂, Submodule.add_mem _ he₁ he₂, by rw [map_add, h₁, h₂]⟩
    · rintro r b₁ _ ⟨e₁, he₁, h₁⟩
      exact ⟨r • e₁, Submodule.smul_mem _ r he₁, by rw [map_smul, h₁]⟩
  rcases hlift_mem with ⟨e₁, he₁, hπe₁⟩
  have hker : e - e₁ ∈ LinearMap.ker π := by rw [LinearMap.mem_ker, map_sub, hπe₁, sub_self]
  rw [← hex] at hker
  rcases hker with ⟨a, ha⟩
  have ha_span : a ∈ Submodule.span R (SA : Set A) := by rw [hSA]; trivial
  have hιa_mem : ι a ∈ Submodule.span R (SA.image ι : Set E) := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ ha_span
    · intro a' ha'
      exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem ι ha'))
    · rw [map_zero]; exact Submodule.zero_mem _
    · intro a₁ a₂ _ _ h₁ h₂; rw [map_add]; exact Submodule.add_mem _ h₁ h₂
    · intro r a₁ _ h₁; rw [map_smul]; exact Submodule.smul_mem _ r h₁
  have he_eq : e = ι a + e₁ := by rw [ha, sub_add_cancel]
  rw [he_eq, Finset.coe_union]
  exact Submodule.add_mem _
    (Submodule.span_mono Set.subset_union_left hιa_mem)
    (Submodule.span_mono Set.subset_union_right he₁)

/-- For any `ThreeStepFLPullbackTower` `T`, if `A`, `Y`, `C` are finitely generated over `R`,
then `T.W` is finitely generated over `R`. -/
theorem ThreeStepFLPullbackTower.moduleFinite_W
    {R : Type*} [CommRing R] {σ : R →+* R} {q : ℕ}
    {A E₁ B Y E₂ C : FLModule R σ q}
    {S₁ : FLModule.StrictShortExact A E₁ B}
    {ψ : FLModule.Hom Y B}
    {S₂ : FLModule.StrictShortExact Y E₂ C}
    (T : ThreeStepFLPullbackTower S₁ ψ S₂)
    [Module.Finite R A.Carrier] [Module.Finite R Y.Carrier] [Module.Finite R C.Carrier] :
    Module.Finite R T.W.Carrier := by
  have : Module.Finite R E₂.Carrier :=
    moduleFinite_of_shortExact S₂.ι.toLinearMap S₂.π.toLinearMap S₂.surj S₂.exact
  exact moduleFinite_of_shortExact T.seqRight.ι.toLinearMap T.seqRight.π.toLinearMap
    T.seqRight.surj T.seqRight.exact

attribute [local instance] padicIntZModPowAlgebra

/-- **Local Constancy of `w₀` for any `RepairedFLPullbackRealization` over `ZMod (ℓ ^ P.exponent)`:**
Whenever `R_fl.A`, `R_fl.Y_fl`, `R_fl.C` are finitely generated over `ZMod (ℓ ^ P.exponent)`,
every `w₀` in any `ThreeStepFLPullbackTower` `T` is locally constant. -/
theorem isLocallyConstant_threeStepTower_acrisModZMod
    {ℓ : ℕ} [ThePrime ℓ] {Γ : Type} [Group Γ] [OverGp Γ ℓ] [TopologicalSpace Γ]
    [IsTopologicalGroup Γ] (hcont_toGp : Continuous (toGp : Γ → Gp ℓ))
    {O : CoeffRing ℓ} {Y L : GalLattice O Γ}
    (P : Pairing Y L) {y : Γ → Y.Carrier} {x : Γ → L.Carrier}
    (R_fl : RepairedFLPullbackRealization.{0, 0} (ZMod (ℓ ^ P.exponent)) P y x
      ((AcrisModPeriodTargetZMod (p := ℓ) P.exponent).compGroupHom toGp))
    [Module.Finite (ZMod (ℓ ^ P.exponent)) R_fl.A.Carrier]
    [Module.Finite (ZMod (ℓ ^ P.exponent)) R_fl.Y_fl.Carrier]
    [Module.Finite (ZMod (ℓ ^ P.exponent)) R_fl.C.Carrier]
    (T : ThreeStepFLPullbackTower R_fl.S₁ R_fl.ψ R_fl.S₂)
    (w₀ : TcrisHom T.W ((AcrisModPeriodTargetZMod (p := ℓ) P.exponent).compGroupHom toGp)) :
    IsLocallyConstant (fun g : Γ =>
      TcrisHom.rep T.W ((AcrisModPeriodTargetZMod (p := ℓ) P.exponent).compGroupHom toGp) g w₀) := by
  have : Module.Finite (ZMod (ℓ ^ P.exponent)) T.W.Carrier := T.moduleFinite_W
  exact TcrisHom.isLocallyConstant_acrisModZMod toGp hcont_toGp P.exponent T.W w₀

/-- **Cup-Coboundary without `hloc_W` (`ZMod (ℓ ^ P.exponent)`):**
this is `SemanticRepairs.isCupCoboundary_of_repairedAcrisModZMod` without the hypothesis `hloc_W`,
whenever `R_fl.A, R_fl.Y_fl, R_fl.C` are finitely generated over `ZMod (ℓ ^ P.exponent)`. -/
theorem isCupCoboundary_of_repairedAcrisModZMod_fg
    {ℓ : ℕ} [ThePrime ℓ] {Γ : Type} [Group Γ] [OverGp Γ ℓ] [TopologicalSpace Γ]
    [IsTopologicalGroup Γ] (hcont_toGp : Continuous (toGp : Γ → Gp ℓ))
    {O : CoeffRing ℓ} {Y L : GalLattice O Γ} (P : Pairing Y L)
    {y : Γ → Y.Carrier} {x : Γ → L.Carrier}
    (hy_cocycle : ∀ g h : Γ, y (g * h) = y g + Y.ρ g (y h))
    (hx_cocycle : ∀ g h : Γ, x (g * h) = x g + L.ρ g (x h))
    (hdiag_cont : Continuous (fun g : Γ => zmodPowToUnits P.exponent (P.modPairing (y g) (x g))))
    (R_fl : RepairedFLPullbackRealization.{0, 0} (ZMod (ℓ ^ P.exponent)) P y x
      ((AcrisModPeriodTargetZMod (p := ℓ) P.exponent).compGroupHom toGp))
    [Module.Finite (ZMod (ℓ ^ P.exponent)) R_fl.A.Carrier]
    [Module.Finite (ZMod (ℓ ^ P.exponent)) R_fl.Y_fl.Carrier]
    [Module.Finite (ZMod (ℓ ^ P.exponent)) R_fl.C.Carrier] :
    P.IsCupCoboundary y x :=
  isCupCoboundary_of_repairedAcrisModZMod (p := ℓ) P hy_cocycle hx_cocycle hdiag_cont R_fl
    (fun T w₀ _ => isLocallyConstant_threeStepTower_acrisModZMod hcont_toGp P R_fl T w₀)

end AutoLocalConstancy

/-! ============================================================================================
## Section 2: Lubin–Tate Crystalline Twist & Pairing / Cup-Product Invariance
============================================================================================ -/

section LubinTateTwist

variable {p : ℕ} [hp : ThePrime p] {O Γ : Type} [CommRing O] [Algebra ℤ_[p] O] [Group Γ]

/-- Twist a Galois lattice `Y : GalLattice O Γ` by a character `χ_tw : Γ →* Oˣ`:
same underlying `O`-module `Y.Carrier`, with `Γ` acting by `g • v = (χ_tw g : O) • Y.ρ g v`. -/
abbrev twistLattice (Y : GalLattice O Γ) (χ_tw : Γ →* Oˣ) : GalLattice O Γ :=
  GalLattice.mk Y.Carrier
    { toFun := fun g => (χ_tw g : O) • Y.ρ g
      map_one' := LinearMap.ext fun v => by
        simp
      map_mul' := fun g h => LinearMap.ext fun v => by
        change ((χ_tw (g * h) : O)) • Y.ρ (g * h) v =
          (χ_tw g : O) • Y.ρ g ((χ_tw h : O) • Y.ρ h v)
        rw [map_mul, Units.val_mul, map_mul, Module.End.mul_apply, map_smul, mul_smul] }

@[simp]
lemma twistLattice_rho_apply (Y : GalLattice O Γ) (χ_tw : Γ →* Oˣ) (g : Γ) (v : Y.Carrier) :
    (twistLattice Y χ_tw).ρ g v = (χ_tw g : O) • Y.ρ g v := rfl

/-- Twisting `Y` by `χ_tw` and `L` by `χ_tw⁻¹` leaves `Y ⊗[O] L` identical as a
`Γ`-representation. -/
lemma twistLattice_tensor_rho_eq (Y L : GalLattice O Γ) (χ_tw : Γ →* Oˣ) :
    ((twistLattice Y χ_tw).tensor (twistLattice L χ_tw⁻¹)).ρ = (Y.tensor L).ρ := by
  ext g v l
  change ((χ_tw g : O) • Y.ρ g v) ⊗ₜ[O] (((χ_tw⁻¹ g : O)) • L.ρ g l) =
    (Y.ρ g v) ⊗ₜ[O] (L.ρ g l)
  rw [← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul]
  have hinv : (χ_tw g : O) * (χ_tw⁻¹ g : O) = 1 := by
    change (χ_tw g : O) * ((χ_tw g)⁻¹ : Oˣ) = 1
    exact Units.mul_inv (χ_tw g)
  rw [hinv, one_smul]

variable [OverGp Γ p]

/-- Twisting `Y` by `χ_tw` and `L` by `χ_tw⁻¹` leaves `(Y ⊗[O] L)^∨(1)` identical as a
`Γ`-representation. -/
lemma twistLattice_tensor_tateDual_rho_eq (Y L : GalLattice O Γ) (χ_tw : Γ →* Oˣ) :
    ((twistLattice Y χ_tw).tensor (twistLattice L χ_tw⁻¹)).tateDual.ρ = (Y.tensor L).tateDual.ρ := by
  ext g f v l
  change (actionRep O O χ g)
      (f (((twistLattice Y χ_tw).tensor (twistLattice L χ_tw⁻¹)).ρ g⁻¹ (v ⊗ₜ[O] l))) =
    (actionRep O O χ g) (f ((Y.tensor L).ρ g⁻¹ (v ⊗ₜ[O] l)))
  rw [twistLattice_tensor_rho_eq]

/-- **Pairing Invariance under Lubin–Tate Twist:**
Any `P : Pairing Y L` induces an exact `Pairing (twistLattice Y χ_tw) (twistLattice L χ_tw⁻¹)`
with the same `exponent`, `integralForm`, `toZp`, and `modPairing`. -/
def twistPairing {Y L : GalLattice O Γ} (P : Pairing Y L) (χ_tw : Γ →* Oˣ) :
    Pairing (twistLattice Y χ_tw) (twistLattice L χ_tw⁻¹) where
  exponent := P.exponent
  integralForm := P.integralForm
  toZp := P.toZp
  cocycle :=
    ⟨P.cocycle.val, by
      have heq := twistLattice_tensor_tateDual_rho_eq (p := p) Y L χ_tw
      change P.cocycle.val ∈ crysCocycles ((twistLattice Y χ_tw).tensor (twistLattice L χ_tw⁻¹)).tateDual.ρ
      rw [heq]
      exact P.cocycle.prop⟩
  pow_smul_cocycle g := by
    have heq := twistLattice_tensor_tateDual_rho_eq (p := p) Y L χ_tw
    change p ^ P.exponent • P.cocycle.val g =
      ((twistLattice Y χ_tw).tensor (twistLattice L χ_tw⁻¹)).tateDual.ρ g P.integralForm - P.integralForm
    rw [heq]
    exact P.pow_smul_cocycle g

@[simp]
lemma twistPairing_modPairing {Y L : GalLattice O Γ} (P : Pairing Y L) (χ_tw : Γ →* Oˣ)
    (y : Y.Carrier) (l : L.Carrier) :
    (twistPairing P χ_tw).modPairing y l = P.modPairing y l := rfl

/-- **Twisted Pairing Map Equivariance:**
`toTateDual P : Y(χ_tw) → L^∨(1)(χ_tw)` is `Γ`-equivariant modulo `p ^ P.exponent`. -/
lemma toTateDual_twisted_mod_equivariant {Y L : GalLattice O Γ} (P : Pairing Y L)
    (χ_tw : Γ →* Oˣ) (g : Γ) (y : Y.Carrier) :
    Submodule.Quotient.mk
        (p := LinearMap.range ((p ^ P.exponent : ℕ) •
          (LinearMap.id : L.tateDual.Carrier →ₗ[O] L.tateDual.Carrier)))
        (toTateDual P ((twistLattice Y χ_tw).ρ g y)) =
      Submodule.Quotient.mk
        (p := LinearMap.range ((p ^ P.exponent : ℕ) •
          (LinearMap.id : L.tateDual.Carrier →ₗ[O] L.tateDual.Carrier)))
        ((twistLattice L.tateDual χ_tw).ρ g (toTateDual P y)) := by
  change Submodule.Quotient.mk (toTateDual P ((χ_tw g : O) • Y.ρ g y)) =
    Submodule.Quotient.mk ((χ_tw g : O) • L.tateDual.ρ g (toTateDual P y))
  rw [map_smul, Submodule.Quotient.mk_smul, Submodule.Quotient.mk_smul,
    toTateDual_mod_equivariant P g y]

/-- Helper: bilinear product `(b₁ ⊗ o) ⋆ (b₂ ⊗ w) = (b₁ * b₂) ⊗ (o • w)` on `B_max`-tensors. -/
private def bmaxTwistProdSingle {p : ℕ} [ThePrime p] {O : Type} [CommRing O] [Algebra ℤ_[p] O]
    {M : Type} [AddCommGroup M] [Module O M] [Module ℤ_[p] M] [IsScalarTower ℤ_[p] O M]
    (b₁ : Bmax (p := p)) (o : O) :
    (Bmax (p := p) ⊗[ℤ_[p]] M) →ₗ[Bmax (p := p)] (Bmax (p := p) ⊗[ℤ_[p]] M) :=
  AlgebraTensorModule.lift
    { toFun := fun b₂ =>
        { toFun := fun w => (b₁ * b₂) ⊗ₜ[ℤ_[p]] (o • w)
          map_add' := fun w₁ w₂ => by rw [smul_add, tmul_add]
          map_smul' := fun c w => by
            change (b₁ * b₂) ⊗ₜ[ℤ_[p]] (o • (c • w)) = c • ((b₁ * b₂) ⊗ₜ[ℤ_[p]] (o • w))
            rw [smul_comm o c w, TensorProduct.tmul_smul] }
      map_add' := fun b₂ b₂' => LinearMap.ext fun w => by
        change (b₁ * (b₂ + b₂')) ⊗ₜ[ℤ_[p]] (o • w) =
          (b₁ * b₂) ⊗ₜ[ℤ_[p]] (o • w) + (b₁ * b₂') ⊗ₜ[ℤ_[p]] (o • w)
        rw [mul_add, add_tmul]
      map_smul' := fun c b₂ => LinearMap.ext fun w => by
        change (b₁ * (c * b₂)) ⊗ₜ[ℤ_[p]] (o • w) = c • ((b₁ * b₂) ⊗ₜ[ℤ_[p]] (o • w))
        rw [mul_left_comm, TensorProduct.smul_tmul', smul_eq_mul] }

/-- **Crystallinity Preservation under Twist:**
If `IsCrystalline Y.ρ` and `IsCrystalline (charRep χ_tw)`, then `IsCrystalline (twistLattice Y χ_tw).ρ`. -/
theorem twistLattice_isCrystalline {Y : GalLattice O Γ} {χ_tw : Γ →* Oˣ}
    (hY : IsCrystalline Y.ρ) (hχ : IsCrystalline (charRep χ_tw)) :
    IsCrystalline (twistLattice Y χ_tw).ρ := by
  refine isAdmissible_of_one_tmul_mem_span fun v => ?_
  have hχ_mem : (1 : Bmax (p := p)) ⊗ₜ[ℤ_[p]] (1 : O) ∈
      Submodule.span (Bmax (p := p)) (fixedPeriods (charRep χ_tw) (Bmax (p := p)) ⊤ : Set _) := by
    rw [hχ]; trivial
  have hY_mem : (1 : Bmax (p := p)) ⊗ₜ[ℤ_[p]] v ∈
      Submodule.span (Bmax (p := p)) (fixedPeriods Y.ρ (Bmax (p := p)) ⊤ : Set _) := by
    rw [hY]; trivial
  let prodMap : (Bmax (p := p) ⊗[ℤ_[p]] O) →ₗ[Bmax (p := p)]
      (Bmax (p := p) ⊗[ℤ_[p]] Y.Carrier) →ₗ[Bmax (p := p)]
      (Bmax (p := p) ⊗[ℤ_[p]] Y.Carrier) :=
    AlgebraTensorModule.lift
      { toFun := fun b₁ =>
          { toFun := fun o => bmaxTwistProdSingle (p := p) (M := Y.Carrier) b₁ o
            map_add' := fun o₁ o₂ => LinearMap.ext fun z => by
              induction z using TensorProduct.inductionOn with
              | tmul b₂ w =>
                change (b₁ * b₂) ⊗ₜ[ℤ_[p]] ((o₁ + o₂) • w) =
                  (b₁ * b₂) ⊗ₜ[ℤ_[p]] (o₁ • w) + (b₁ * b₂) ⊗ₜ[ℤ_[p]] (o₂ • w)
                rw [add_smul, tmul_add]
              | add z₁ z₂ hz₁ hz₂ =>
                simp only [map_add, LinearMap.add_apply, hz₁, hz₂]
            map_smul' := fun c o => LinearMap.ext fun z => by
              induction z using TensorProduct.inductionOn with
              | tmul b₂ w =>
                change (b₁ * b₂) ⊗ₜ[ℤ_[p]] ((c • o) • w) =
                  c • ((b₁ * b₂) ⊗ₜ[ℤ_[p]] (o • w))
                rw [smul_assoc, TensorProduct.tmul_smul]
              | add z₁ z₂ hz₁ hz₂ =>
                simp only [map_add, LinearMap.smul_apply, RingHom.id_apply, hz₁, hz₂] }
        map_add' := fun b₁ b₁' => LinearMap.ext fun o => LinearMap.ext fun z => by
          induction z using TensorProduct.inductionOn with
          | tmul b₂ w =>
            change ((b₁ + b₁') * b₂) ⊗ₜ[ℤ_[p]] (o • w) =
              (b₁ * b₂) ⊗ₜ[ℤ_[p]] (o • w) + (b₁' * b₂) ⊗ₜ[ℤ_[p]] (o • w)
            rw [add_mul, add_tmul]
          | add z₁ z₂ hz₁ hz₂ =>
            simp only [map_add, LinearMap.add_apply, hz₁, hz₂]
        map_smul' := fun c b₁ => LinearMap.ext fun o => LinearMap.ext fun z => by
          induction z using TensorProduct.inductionOn with
          | tmul b₂ w =>
            change ((c * b₁) * b₂) ⊗ₜ[ℤ_[p]] (o • w) =
              c • ((b₁ * b₂) ⊗ₜ[ℤ_[p]] (o • w))
            rw [mul_assoc, TensorProduct.smul_tmul', smul_eq_mul]
          | add z₁ z₂ hz₁ hz₂ =>
            simp only [map_add, LinearMap.smul_apply, RingHom.id_apply, hz₁, hz₂] }
  have hprod_tmul : ∀ (b₁ b₂ : Bmax (p := p)) (o : O) (w : Y.Carrier),
      prodMap (b₁ ⊗ₜ[ℤ_[p]] o) (b₂ ⊗ₜ[ℤ_[p]] w) = (b₁ * b₂) ⊗ₜ[ℤ_[p]] (o • w) :=
    fun _ _ _ _ => rfl
  have hprod_eq : ∀ (g : Γ) (z₁ : Bmax (p := p) ⊗[ℤ_[p]] O) (z₂ : Bmax (p := p) ⊗[ℤ_[p]] Y.Carrier),
      tensorAction (Bmax (p := p)) (toGp g) ((twistLattice Y χ_tw).ρ g) (prodMap z₁ z₂) =
        prodMap (tensorAction (Bmax (p := p)) (toGp g) (charRep χ_tw g) z₁)
          (tensorAction (Bmax (p := p)) (toGp g) (Y.ρ g) z₂) := by
    intro g z₁ z₂
    induction z₁ using TensorProduct.inductionOn with
    | add a₁ a₂ ha₁ ha₂ =>
      rw [map_add, LinearMap.add_apply, map_add, map_add, map_add, LinearMap.add_apply, ha₁, ha₂]
    | tmul b₁ o =>
      induction z₂ using TensorProduct.inductionOn with
      | add c₁ c₂ hc₁ hc₂ =>
        rw [map_add, map_add, map_add, map_add, hc₁, hc₂]
      | tmul b₂ w =>
        simp only [hprod_tmul, tensorAction, TensorProduct.map_tmul, DistribSMul.toLinearMap_apply,
          LinearMap.restrictScalars_apply, charRep_apply]
        rw [smul_mul', map_smul, mul_smul, smul_comm (χ_tw g : O) o (Y.ρ g w)]
        rfl
  have hprod_fixed : ∀ z₁ ∈ fixedPeriods (charRep χ_tw) (Bmax (p := p)) ⊤,
      ∀ z₂ ∈ fixedPeriods Y.ρ (Bmax (p := p)) ⊤,
        prodMap z₁ z₂ ∈ fixedPeriods (twistLattice Y χ_tw).ρ (Bmax (p := p)) ⊤ := by
    intro z₁ hz₁ z₂ hz₂
    rw [mem_fixedPeriods_iff, Filter.eventually_top] at hz₁ hz₂ ⊢
    intro g
    rw [hprod_eq, hz₁ g, hz₂ g]
  have hmem_span : ∀ z₁ ∈ Submodule.span (Bmax (p := p)) (fixedPeriods (charRep χ_tw) (Bmax (p := p)) ⊤ : Set _),
      ∀ z₂ ∈ Submodule.span (Bmax (p := p)) (fixedPeriods Y.ρ (Bmax (p := p)) ⊤ : Set _),
        prodMap z₁ z₂ ∈ Submodule.span (Bmax (p := p)) (fixedPeriods (twistLattice Y χ_tw).ρ (Bmax (p := p)) ⊤ : Set _) := by
    intro z₁ hz₁ z₂ hz₂
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hz₁
    · intro x₁ hx₁
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hz₂
      · intro x₂ hx₂
        exact Submodule.subset_span (hprod_fixed x₁ hx₁ x₂ hx₂)
      · rw [map_zero]; exact Submodule.zero_mem _
      · intro u₁ u₂ _ _ h₁ h₂; rw [map_add]; exact Submodule.add_mem _ h₁ h₂
      · intro b u _ hu; rw [map_smul]; exact Submodule.smul_mem _ b hu
    · rw [map_zero, LinearMap.zero_apply]; exact Submodule.zero_mem _
    · intro u₁ u₂ _ _ h₁ h₂; rw [map_add, LinearMap.add_apply]; exact Submodule.add_mem _ h₁ h₂
    · intro b u _ hu; rw [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ b hu
  have hres := hmem_span _ hχ_mem _ hY_mem
  rw [hprod_tmul, one_mul, one_smul] at hres
  exact hres

/-- **Lubin–Tate Crystalline Twist Character into `O' : CoeffRing p` (`f ≥ 1`):**
Given an embedding `ιW : WittFq f →ₐ[ℤ_[p]] O'` and any prescribed integer weights
`a : Fin f.val → ℤ`, invokes `LubinTateColemanPeriod.exists_prescribed_weight_crystalline_char_wittFq`
to construct a crystalline character `χ_tw : Γ →* O'ˣ` whose underlying `WittFq f`-character has
labelled Hodge–Tate weight `{a j}` at each embedding `wittFqEmbAt f j`. -/
theorem exists_lubinTate_twist_char_into_coeffRing
    {O' : Type} [CommRing O'] [Algebra ℤ_[p] O']
    (f : ℕ+) (hfix : ∀ (g : Γ) (r : WittFq f), toGp g • wittFqEmb f r = wittFqEmb f r)
    (ιW : WittFq f →ₐ[ℤ_[p]] O')
    (a : Fin f.val → ℤ) :
    ∃ (χ_witt : Γ →* (WittFq f)ˣ),
      let χ_tw : Γ →* O'ˣ := (Units.map ιW.toRingHom.toMonoidHom).comp χ_witt
      IsCrystalline (charRep χ_witt) ∧
      IsCrystalline (charRep χ_tw) ∧
      ∀ j : Fin f.val, HasJumps (charRep χ_witt) (wittFqEmbAt f j) {a j} := by
  obtain ⟨χ_witt, hcris_witt, hjumps⟩ :=
    exists_prescribed_weight_crystalline_char_wittFq (p := p) f hfix a
  refine ⟨χ_witt, hcris_witt, ?_, hjumps⟩
  let χ_tw : Γ →* O'ˣ := (Units.map ιW.toRingHom.toMonoidHom).comp χ_witt
  refine isAdmissible_of_one_tmul_mem_span fun o' => ?_
  let ι : WittFq f →ₗ[ℤ_[p]] O' :=
    { toFun := fun w => o' * ιW w
      map_add' := fun w₁ w₂ => by rw [map_add, mul_add]
      map_smul' := fun c w => by
        change o' * ιW (c • w) = c • (o' * ιW w)
        rw [map_smul, mul_smul_comm] }
  have hι_eq : ∀ (g : Γ) (w : WittFq f), ι (charRep χ_witt g w) = charRep χ_tw g (ι w) := by
    intro g w
    change o' * ιW ((χ_witt g : WittFq f) * w) = ιW (χ_witt g : WittFq f) * (o' * ιW w)
    rw [map_mul, mul_left_comm]
  have hmem := hcris_witt.periodTensorMap_mem_span_fixedPeriods (Filter.Eventually.of_forall hι_eq)
    ((1 : Bmax (p := p)) ⊗ₜ[ℤ_[p]] (1 : WittFq f))
  simpa [periodTensorMap, ι, χ_tw] using hmem

end LubinTateTwist

/-! ============================================================================================
## Section 3: Projectivity of Graded Pieces over `R_m = W_m(k) ⊗ (O' / p^m)`
============================================================================================ -/

section UnramProjectivity

/-- **Projectivity Transfer along Ring-Product Splitting (`R ≃+* ∏_i A i`):**
If `R ≃+* ((i : ι) → A i)` for a finite index type `ι`, and an `R`-module `M` splits compatibly
as `M ≃+ ((i : ι) → N i)` where each `N i` is finite free over `A i`, then `M` is
projective over `R` (no projectivity is assumed). -/
theorem projective_of_ringEquiv_pi_finite_free
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R : Type*} [CommRing R]
    (A : ι → Type*) [∀ i, CommRing (A i)]
    (N : ι → Type*) [∀ i, AddCommGroup (N i)] [∀ i, Module (A i) (N i)]
    (eR : R ≃+* ((i : ι) → A i))
    (M : Type*) [AddCommGroup M] [Module R M]
    (eM : M ≃+ ((i : ι) → N i))
    (heM : ∀ (r : R) (x : M) (i : ι), eM (r • x) i = eR r i • eM x i)
    (hfree : ∀ i : ι, Module.Finite (A i) (N i) ∧ Module.Free (A i) (N i)) :
    Module.Projective R M := by
  classical
  -- Extract an explicit `Fin (d i)`-basis of each `N i` over `A i`.
  have hbasis : ∀ i : ι, ∃ d : ℕ, Nonempty (Module.Basis (Fin d) (A i) (N i)) := by
    intro i
    by_cases hnt : Nontrivial (A i)
    · have : Module.Finite (A i) (N i) := (hfree i).1
      have : Module.Free (A i) (N i) := (hfree i).2
      let idx := Module.Free.ChooseBasisIndex (A i) (N i)
      let b0 : Module.Basis idx (A i) (N i) := Module.Free.chooseBasis (A i) (N i)
      have : Finite idx := Module.Finite.finite_basis b0
      let _ : Fintype idx := Fintype.ofFinite idx
      exact ⟨Fintype.card idx, ⟨b0.reindex (Fintype.equivFin idx)⟩⟩
    · rw [not_nontrivial_iff_subsingleton] at hnt
      have : Subsingleton (N i) := Module.subsingleton (A i) (N i)
      exact ⟨0, ⟨Module.Basis.mk (v := Fin.elim0) (linearIndependent_empty_type) (fun x _ => by
        rw [Subsingleton.elim x 0]
        exact Submodule.zero_mem (Submodule.span (A i) (Set.range (Fin.elim0 : Fin 0 → N i))))⟩⟩
  choose d hb using hbasis
  let b : ∀ i : ι, Module.Basis (Fin (d i)) (A i) (N i) := fun i => (hb i).some
  -- `∏_i N i` is projective over `∏_i A i` by `projective_pi_of_finite_free_factors`.
  have hproj_pi : Module.Projective ((i : ι) → A i) ((i : ι) → N i) :=
    projective_pi_of_finite_free_factors A N d b
  -- Transport `M` into a direct summand of a free `R`-module via `eR` and `eM`.
  let D : ℕ := Finset.univ.sup d
  have hd : ∀ i : ι, d i ≤ D := fun i => Finset.le_sup (Finset.mem_univ i)
  let ιMap : M →ₗ[R] (Fin D → R) :=
    { toFun := fun x k => eR.symm (fun i => if hk : k.1 < d i then (b i).repr (eM x i) ⟨k.1, hk⟩ else 0)
      map_add' := fun x y => by
        funext k
        change eR.symm (fun i => if hk : k.1 < d i then (b i).repr (eM (x + y) i) ⟨k.1, hk⟩ else 0) =
          eR.symm (fun i => if hk : k.1 < d i then (b i).repr (eM x i) ⟨k.1, hk⟩ else 0) +
          eR.symm (fun i => if hk : k.1 < d i then (b i).repr (eM y i) ⟨k.1, hk⟩ else 0)
        rw [← map_add]
        congr 1; funext i
        change (if hk : k.1 < d i then (b i).repr (eM (x + y) i) ⟨k.1, hk⟩ else 0) =
          (if hk : k.1 < d i then (b i).repr (eM x i) ⟨k.1, hk⟩ else 0) +
            (if hk : k.1 < d i then (b i).repr (eM y i) ⟨k.1, hk⟩ else 0)
        by_cases hk : k.1 < d i <;> simp [hk, map_add]
      map_smul' := fun r x => by
        funext k
        change eR.symm (fun i => if hk : k.1 < d i then (b i).repr (eM (r • x) i) ⟨k.1, hk⟩ else 0) =
          r * eR.symm (fun i => if hk : k.1 < d i then (b i).repr (eM x i) ⟨k.1, hk⟩ else 0)
        apply eR.injective
        rw [map_mul, eR.apply_symm_apply, eR.apply_symm_apply]
        funext i
        change (if hk : k.1 < d i then (b i).repr (eM (r • x) i) ⟨k.1, hk⟩ else 0) =
          eR r i * (if hk : k.1 < d i then (b i).repr (eM x i) ⟨k.1, hk⟩ else 0)
        by_cases hk : k.1 < d i <;> simp [hk, heM, map_smul, smul_eq_mul] }
  let πMap : (Fin D → R) →ₗ[R] M :=
    { toFun := fun f => eM.symm (fun i => ∑ j : Fin (d i), eR (f ⟨j.1, Nat.lt_of_lt_of_le j.2 (hd i)⟩) i • b i j)
      map_add' := fun f g => by
        apply eM.injective
        rw [map_add, eM.apply_symm_apply, eM.apply_symm_apply, eM.apply_symm_apply]
        funext i
        change ∑ j : Fin (d i), eR (f ⟨j.1, _⟩ + g ⟨j.1, _⟩) i • b i j =
          (∑ j : Fin (d i), eR (f ⟨j.1, _⟩) i • b i j) + ∑ j : Fin (d i), eR (g ⟨j.1, _⟩) i • b i j
        simp only [map_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r f => by
        apply eM.injective
        rw [eM.apply_symm_apply]
        funext i
        rw [heM, eM.apply_symm_apply]
        change ∑ j : Fin (d i), eR (r * f ⟨j.1, _⟩) i • b i j =
          eR r i • ∑ j : Fin (d i), eR (f ⟨j.1, _⟩) i • b i j
        simp only [map_mul, Pi.mul_apply, mul_smul, Finset.smul_sum] }
  have hsec : πMap.comp ιMap = LinearMap.id := by
    ext x
    apply eM.injective
    rw [LinearMap.comp_apply, LinearMap.id_apply]
    change eM (eM.symm _) = eM x
    rw [eM.apply_symm_apply]
    funext i
    simp only [ιMap, LinearMap.coe_mk, AddHom.coe_mk, eR.apply_symm_apply]
    have hsum : ∑ j : Fin (d i),
        (if hk : j.1 < d i then (b i).repr (eM x i) ⟨j.1, hk⟩ else 0) • b i j =
        ∑ j : Fin (d i), (b i).repr (eM x i) j • b i j :=
      Finset.sum_congr rfl fun j _ => by simp [j.2]
    rw [hsum, (b i).sum_repr]
  exact Module.Projective.of_split ιMap πMap hsec

/-- **Projectivity of Graded Pieces over `R_m = UnramCoeffRing p k m (O' / p^m)`:**
If `R_m = W_m(k) ⊗_{ℤ/p^m} (O' / p^m)` splits via `eR : R_m ≃+* (ι → O' / p^m)` (e.g. from
`UnramifiedFLComparison.wittTensorProdHom`) and the graded piece `M.gr i` splits compatibly into
the mod-`p^m` graded pieces `(M_sat j).modPow hsat_p m |>.gr i` of finite saturated `O'`-linear
FL modules over the PID `O'`, then `Module.Projective R_m (M.gr i)` holds. -/
theorem FLModule.gr_projective_of_unram_saturated_splitting
    {p : ℕ} [hp : ThePrime p] {k : Type*} [CommRing k] [CharP k p]
    {O' : Type*} [CommRing O'] [IsDomain O'] [IsPrincipalIdealRing O']
    (hp_ne : (p : O') ≠ 0) (m : ℕ)
    [Algebra (ZMod (p ^ m)) (O' ⧸ Ideal.span {(p : O') ^ m})]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (eR : @UnramCoeffRing p ⟨hp.out⟩ k _ m (O' ⧸ Ideal.span {(p : O') ^ m}) _ _ ≃+*
      (ι → (O' ⧸ Ideal.span {(p : O') ^ m})))
    (M : FLModule (@UnramCoeffRing p ⟨hp.out⟩ k _ m (O' ⧸ Ideal.span {(p : O') ^ m}) _ _)
      (@UnramCoeffRing.frob p ⟨hp.out⟩ k _ _ m (O' ⧸ Ideal.span {(p : O') ^ m}) _ _) p)
    (i : ℕ)
    (M_sat : ι → FLModule O' (RingHom.id O') p)
    [∀ j, Module.Finite O' (M_sat j).Carrier]
    (hsat : ∀ j, (M_sat j).toFilteredModule.IsSaturated)
    (eGr : M.gr i ≃+ ((j : ι) →
      ((M_sat j).modPow (fun r x hx => hsat j r (p : O') x hp_ne hx) m).gr i))
    (heGr : ∀ (r : @UnramCoeffRing p ⟨hp.out⟩ k _ m (O' ⧸ Ideal.span {(p : O') ^ m}) _ _)
      (x : M.gr i) (j : ι), eGr (r • x) j = eR r j • eGr x j) :
    Module.Projective (@UnramCoeffRing p ⟨hp.out⟩ k _ m (O' ⧸ Ideal.span {(p : O') ^ m}) _ _)
      (M.gr i) := by
  have : Fact p.Prime := ⟨hp.out⟩
  let A_m := O' ⧸ Ideal.span {(p : O') ^ m}
  refine projective_of_ringEquiv_pi_finite_free (fun _ : ι => A_m)
    (fun j => ((M_sat j).modPow (fun r x hx => hsat j r (p : O') x hp_ne hx) m).gr i)
    eR (M.gr i) eGr heGr (fun j => ?_)
  refine ⟨?_, (M_sat j).modPow_gr_free_of_saturated (hsat j) hp_ne m i⟩
  let I : Ideal O' := Ideal.span {(p : O') ^ m}
  let Mj_m := (M_sat j).modPow (fun r x hx => hsat j r (p : O') x hp_ne hx) m
  have hfinO' : Module.Finite O' ((M_sat j).Carrier ⧸ (I • (⊤ : Submodule O' (M_sat j).Carrier))) :=
    Module.Finite.of_surjective (Submodule.mkQ (I • (⊤ : Submodule O' (M_sat j).Carrier)))
      (Submodule.mkQ_surjective _)
  have : Module.Finite A_m Mj_m.Carrier := by
    let Q := (M_sat j).Carrier ⧸ (I • (⊤ : Submodule O' (M_sat j).Carrier))
    have hfinQ : Module.Finite A_m Q := by
      obtain ⟨S, hS⟩ := hfinO'.fg_top
      refine ⟨⟨S, ?_⟩⟩
      rw [eq_top_iff]
      intro x _
      have hx : x ∈ Submodule.span O' (S : Set Q) := by rw [hS]; trivial
      refine Submodule.span_induction
        (p := fun y _ => y ∈ Submodule.span A_m (S : Set Q)) ?_ ?_ ?_ ?_ hx
      · intro s hs; exact Submodule.subset_span hs
      · exact Submodule.zero_mem _
      · intro a b _ _ ha hb; exact Submodule.add_mem _ ha hb
      · intro a b _ hb; exact Submodule.smul_mem _ (Ideal.Quotient.mk I a) hb
    exact hfinQ
  have : IsNoetherianRing A_m := isNoetherianRing_of_surjective O' A_m (Ideal.Quotient.mk I)
    Ideal.Quotient.mk_surjective
  have : Module.Finite A_m (Mj_m.fil i) :=
    Module.Finite.of_injective (Mj_m.fil i).subtype Subtype.val_injective
  exact Module.Finite.of_surjective _ (Submodule.mkQ_surjective _)

end UnramProjectivity

/-! ============================================================================================
## Section 4: General `O' / ℓ^m` & Unramified `R_m = W_m(k) ⊗ (O' / ℓ^m)` Twisted Cup-Vanishing
============================================================================================ -/

section GeneralUnramCupVanishing

variable {p : ℕ} [hp : ThePrime p]

/-- Canonical ring homomorphism `ZMod (p ^ m) →+* O' ⧸ Ideal.span {(p : O') ^ m}` for any
commutative ring `O'`. -/
def coeffQuotFromZMod (O' : Type*) [CommRing O'] (m : ℕ) :
    ZMod (p ^ m) →+* (O' ⧸ Ideal.span {(p : O') ^ m}) :=
  have : NeZero (p ^ m) := ⟨pow_ne_zero m hp.out.ne_zero⟩
  have hchar : ((p ^ m : ℕ) : O' ⧸ Ideal.span {(p : O') ^ m}) = 0 := by
    rw [Nat.cast_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  { toFun := fun c => (c.val : O' ⧸ Ideal.span {(p : O') ^ m})
    map_one' := by
      by_cases h1 : p ^ m = 1
      · have hm0 : m = 0 := by
          rcases m with _ | m
          · rfl
          · have : 1 < p ^ (m + 1) := one_lt_pow₀ hp.out.one_lt (Nat.succ_ne_zero m)
            omega
        subst hm0
        have h10 : (1 : O' ⧸ Ideal.span {(p : O') ^ 0}) = 0 := by simpa using hchar
        have hval0 : (1 : ZMod (p ^ 0)).val = 0 := by rw [pow_zero]; rfl
        rw [hval0, Nat.cast_zero, h10]
      · have : Fact (1 < p ^ m) := ⟨Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨NeZero.ne _, h1⟩⟩
        simp [ZMod.val_one]
    map_mul' := fun a b => by
      have hdiv := (Nat.div_add_mod (a.val * b.val) (p ^ m)).symm
      have hcast := congrArg (Nat.cast : ℕ → O' ⧸ Ideal.span {(p : O') ^ m}) hdiv
      rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul, hchar, zero_mul, zero_add] at hcast
      simpa [ZMod.val_mul] using hcast.symm
    map_zero' := by simp
    map_add' := fun a b => by
      have hdiv := (Nat.div_add_mod (a.val + b.val) (p ^ m)).symm
      have hcast := congrArg (Nat.cast : ℕ → O' ⧸ Ideal.span {(p : O') ^ m}) hdiv
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, hchar, zero_mul, zero_add] at hcast
      simpa [ZMod.val_add] using hcast.symm }

/-- Canonical `ZMod (p ^ m)`-algebra structure on `O' ⧸ Ideal.span {(p : O') ^ m}`. -/
@[instance_reducible]
def coeffQuotAlgebraZMod (O' : Type*) [CommRing O'] (m : ℕ) :
    Algebra (ZMod (p ^ m)) (O' ⧸ Ideal.span {(p : O') ^ m}) :=
  (coeffQuotFromZMod (p := p) O' m).toAlgebra

/-- The induced `ℤ_[p]`-linear map `O' / p^m →ₗ[ℤ_[p]] QuotSpan (p ^ m)` from `P.toZp : O' →ₗ[ℤ_[p]] ℤ_[p]`. -/
def pairingToZpMod {O' Γ : Type} [CommRing O'] [Algebra ℤ_[p] O'] [Group Γ] [OverGp Γ p]
    {Y L : GalLattice O' Γ} (P : Pairing Y L) :
    (O' ⧸ Ideal.span {(p : O') ^ P.exponent}) →ₗ[ℤ_[p]] QuotSpan ((p : ℤ_[p]) ^ P.exponent) :=
  let I : Ideal O' := Ideal.span {(p : O') ^ P.exponent}
  Submodule.liftQ (I.restrictScalars ℤ_[p])
    ((Submodule.mkQ (Ideal.span {(p : ℤ_[p]) ^ P.exponent})).comp P.toZp)
    (fun a ha => by
      rcases Ideal.mem_span_singleton.mp ha with ⟨c, rfl⟩
      rw [LinearMap.mem_ker, LinearMap.comp_apply]
      have hmul : (p : O') ^ P.exponent * c = ((p : ℤ_[p]) ^ P.exponent) • c := by
        rw [Algebra.smul_def, map_pow, map_natCast]
      rw [hmul, map_smul, map_smul]
      change ((p : ℤ_[p]) ^ P.exponent) •
        Submodule.Quotient.mk (p := Ideal.span {(p : ℤ_[p]) ^ P.exponent}) (P.toZp c) = 0
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl))

@[simp]
lemma pairingToZpMod_mk {O' Γ : Type} [CommRing O'] [Algebra ℤ_[p] O'] [Group Γ] [OverGp Γ p]
    {Y L : GalLattice O' Γ} (P : Pairing Y L) (a : O') :
    pairingToZpMod P (Ideal.Quotient.mk (Ideal.span {(p : O') ^ P.exponent}) a) =
      Submodule.mkQ (Ideal.span {(p : ℤ_[p]) ^ P.exponent}) (P.toZp a) := rfl

attribute [local instance] coeffQuotAlgebraZMod

set_option maxHeartbeats 2400000 in
/-- **General Coefficient-Ring & Unramified Twisted 3-Step FL Realization (`O' / p^m` &
`R_m = W_m(k) ⊗ (O' / p^m)`):**
Generalises `RepairedFLPullbackRealization` to:
- arbitrary `O' : CoeffRing p` (`O'_m = O' / p^m`),
- arbitrary unramified residue field `k` (`R_m = UnramCoeffRing p k m O'_m`, `σ = WittMod.frob ⊗ id`),
- arbitrary Lubin–Tate crystalline twist character `χ_tw : Γ →* O'ˣ`,
- no `hloc_W` local-constancy hypothesis (local constancy follows from Section 1). -/
structure GeneralUnramTwistedFLRealization.{v}
    {Γ : Type} [Group Γ] [OverGp Γ p] [TopologicalSpace Γ]
    {O' : CoeffRing p} {Y L : GalLattice O' Γ}
    (P_pair : Pairing Y L) (y : Γ → Y.Carrier) (x : Γ → L.Carrier)
    (k : Type) [CommRing k] [CharP k p] (hperf : Function.Surjective (frobenius k p))
    (ι : k →+* OFlat (p := p))
    (hfix : ∀ (g : Γ) (a : k), toGp g • ι a = ι a)
    (χ_tw : Γ →* (O' : Type)ˣ) where
  A : FLModule.{0, v}
        (@UnramCoeffRing p ⟨hp.out⟩ k _ P_pair.exponent ((O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ P_pair.exponent}) _ _)
        (@UnramCoeffRing.frob p ⟨hp.out⟩ k _ _ P_pair.exponent ((O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ P_pair.exponent}) _ _) p
  E₁ : FLModule.{0, v}
         (@UnramCoeffRing p ⟨hp.out⟩ k _ P_pair.exponent ((O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ P_pair.exponent}) _ _)
         (@UnramCoeffRing.frob p ⟨hp.out⟩ k _ _ P_pair.exponent ((O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ P_pair.exponent}) _ _) p
  B : FLModule.{0, v}
        (@UnramCoeffRing p ⟨hp.out⟩ k _ P_pair.exponent ((O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ P_pair.exponent}) _ _)
        (@UnramCoeffRing.frob p ⟨hp.out⟩ k _ _ P_pair.exponent ((O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ P_pair.exponent}) _ _) p
  Y_fl : FLModule.{0, v}
           (@UnramCoeffRing p ⟨hp.out⟩ k _ P_pair.exponent ((O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ P_pair.exponent}) _ _)
           (@UnramCoeffRing.frob p ⟨hp.out⟩ k _ _ P_pair.exponent ((O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ P_pair.exponent}) _ _) p
  E₂ : FLModule.{0, v}
         (@UnramCoeffRing p ⟨hp.out⟩ k _ P_pair.exponent ((O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ P_pair.exponent}) _ _)
         (@UnramCoeffRing.frob p ⟨hp.out⟩ k _ _ P_pair.exponent ((O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ P_pair.exponent}) _ _) p
  C : FLModule.{0, v}
        (@UnramCoeffRing p ⟨hp.out⟩ k _ P_pair.exponent ((O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ P_pair.exponent}) _ _)
        (@UnramCoeffRing.frob p ⟨hp.out⟩ k _ _ P_pair.exponent ((O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ P_pair.exponent}) _ _) p
  S₁ : FLModule.StrictShortExact A E₁ B
  ψ : FLModule.Hom Y_fl B
  S₂ : FLModule.StrictShortExact Y_fl E₂ C
  /-- Projective graded pieces over `R_m = W_m(k) ⊗ (O' / p^m)` (obtained from
  Section 3's `FLModule.gr_projective_of_unram_saturated_splitting`). -/
  hprojY : ∀ i : ℕ, i < p - 1 →
    Module.Projective
      (@UnramCoeffRing p ⟨hp.out⟩ k _ P_pair.exponent ((O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ P_pair.exponent}) _ _)
      (Y_fl.gr i)
  hprojC : ∀ i : ℕ, i < p - 1 →
    Module.Projective
      (@UnramCoeffRing p ⟨hp.out⟩ k _ P_pair.exponent ((O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ P_pair.exponent}) _ _)
      (C.gr i)
  /-- Finite generation over `W_m(k)` (giving local constancy of `T.W` via Section 1). -/
  hfinA : Module.Finite (@WittMod p ⟨hp.out⟩ k _ P_pair.exponent)
    (@FLModule.toWittFL p ⟨hp.out⟩ k _ _ P_pair.exponent ((O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ P_pair.exponent}) _ _ hperf A).Carrier
  hfinY : Module.Finite (@WittMod p ⟨hp.out⟩ k _ P_pair.exponent)
    (@FLModule.toWittFL p ⟨hp.out⟩ k _ _ P_pair.exponent ((O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ P_pair.exponent}) _ _ hperf Y_fl).Carrier
  hfinC : Module.Finite (@WittMod p ⟨hp.out⟩ k _ P_pair.exponent)
    (@FLModule.toWittFL p ⟨hp.out⟩ k _ _ P_pair.exponent ((O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ P_pair.exponent}) _ _ hperf C).Carrier
  /-- Unit-Frobenius rank-1 dévissage on `C.toWittFL` over `W_m(k)`. -/
  hC_dev : FLModule.HasRankOneUnitDevissage
    (@FLModule.toWittFL p ⟨hp.out⟩ k _ _ P_pair.exponent ((O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ P_pair.exponent}) _ _ hperf C)
  /-- Twisted `O'/p^m`-linear realization `O'/p^m(1)(χ_tw) ≃ T_cris^*(C.toWittFL, A_cris/p^m)`. -/
  eC : letI : Module ((O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ P_pair.exponent})
         (TcrisHom (@FLModule.toWittFL p ⟨hp.out⟩ k _ _ P_pair.exponent ((O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ P_pair.exponent}) _ _ hperf C)
           (AcrisModUnramTarget (p := p) ι P_pair.exponent toGp hfix)) :=
         @TcrisHom.moduleCoeffWitt p ⟨hp.out⟩ k _ _ P_pair.exponent ((O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ P_pair.exponent}) _ _ Γ _ hperf C
           (AcrisModUnramTarget (p := p) ι P_pair.exponent toGp hfix)
       ((O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ P_pair.exponent}) ≃ₗ[(O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ P_pair.exponent}]
         TcrisHom (@FLModule.toWittFL p ⟨hp.out⟩ k _ _ P_pair.exponent ((O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ P_pair.exponent}) _ _ hperf C)
           (AcrisModUnramTarget (p := p) ι P_pair.exponent toGp hfix)
  eC_equivariant : ∀ (g : Γ) (a : (O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ P_pair.exponent}),
    TcrisHom.galAction _ (AcrisModUnramTarget (p := p) ι P_pair.exponent toGp hfix) g (eC a) =
      eC ((cyclotomicGp (toGp g)).val •
        (Ideal.Quotient.mk (Ideal.span {(p : (O' : Type)) ^ P_pair.exponent}) (χ_tw g : (O' : Type)) * a))
  /-- Twisted realization of `Y(χ_tw)` and its lift `sE₂ : Y → T_cris^*(E₂.toWittFL)`. -/
  qY : Y.Carrier →+
    TcrisHom (@FLModule.toWittFL p ⟨hp.out⟩ k _ _ P_pair.exponent ((O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ P_pair.exponent}) _ _ hperf Y_fl)
      (AcrisModUnramTarget (p := p) ι P_pair.exponent toGp hfix)
  sE₂ : Y.Carrier →+
    TcrisHom (@FLModule.toWittFL p ⟨hp.out⟩ k _ _ P_pair.exponent ((O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ P_pair.exponent}) _ _ hperf E₂)
      (AcrisModUnramTarget (p := p) ι P_pair.exponent toGp hfix)
  sE₂_proj : ∀ b : Y.Carrier,
    TcrisHom.map (AcrisModUnramTarget (p := p) ι P_pair.exponent toGp hfix)
      (S₂.ι.restrictScalars (@UnramCoeffRing.includeLeft p ⟨hp.out⟩ k _ P_pair.exponent _ _ _)
        (@UnramCoeffRing.frob_includeLeft p ⟨hp.out⟩ k _ _ P_pair.exponent _ _ _)
        (@UnramCoeffRing.frob_surjective p ⟨hp.out⟩ k _ _ P_pair.exponent _ _ _ hperf)) (sE₂ b) = qY b
  sE₂_cocycle :
    letI : Module ((O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ P_pair.exponent})
        (TcrisHom (@FLModule.toWittFL p ⟨hp.out⟩ k _ _ P_pair.exponent ((O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ P_pair.exponent}) _ _ hperf E₂)
          (AcrisModUnramTarget (p := p) ι P_pair.exponent toGp hfix)) :=
      @TcrisHom.moduleCoeffWitt p ⟨hp.out⟩ k _ _ P_pair.exponent ((O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ P_pair.exponent}) _ _ Γ _ hperf E₂
        (AcrisModUnramTarget (p := p) ι P_pair.exponent toGp hfix)
    ∀ (g : Γ) (b : Y.Carrier),
      Ideal.Quotient.mk (Ideal.span {(p : (O' : Type)) ^ P_pair.exponent}) (χ_tw⁻¹ g : (O' : Type)) •
          TcrisHom.galAction _ (AcrisModUnramTarget (p := p) ι P_pair.exponent toGp hfix) g (sE₂ b) -
        sE₂ (Y.ρ g b) =
      TcrisHom.map (AcrisModUnramTarget (p := p) ι P_pair.exponent toGp hfix)
        (S₂.π.restrictScalars (@UnramCoeffRing.includeLeft p ⟨hp.out⟩ k _ P_pair.exponent _ _ _)
          (@UnramCoeffRing.frob_includeLeft p ⟨hp.out⟩ k _ _ P_pair.exponent _ _ _)
          (@UnramCoeffRing.frob_surjective p ⟨hp.out⟩ k _ _ P_pair.exponent _ _ _ hperf))
        (eC (Ideal.Quotient.mk (Ideal.span {(p : (O' : Type)) ^ P_pair.exponent})
          (P_pair.integralForm (Y.ρ g b ⊗ₜ[O'] x g))))
  /-- Twisted lift `w₁ ∈ T_cris^*((E₁ ×_B Y_fl).toWittFL)` realizing the twisted extension `V_y(χ_tw)`. -/
  w₁ : TcrisHom (@FLModule.toWittFL p ⟨hp.out⟩ k _ _ P_pair.exponent ((O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ P_pair.exponent}) _ _ hperf (FLModule.pullback S₁ ψ))
    (AcrisModUnramTarget (p := p) ι P_pair.exponent toGp hfix)
  w₁_coboundary :
    letI : Module ((O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ P_pair.exponent})
        (TcrisHom (@FLModule.toWittFL p ⟨hp.out⟩ k _ _ P_pair.exponent ((O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ P_pair.exponent}) _ _ hperf (FLModule.pullback S₁ ψ))
          (AcrisModUnramTarget (p := p) ι P_pair.exponent toGp hfix)) :=
      @TcrisHom.moduleCoeffWitt p ⟨hp.out⟩ k _ _ P_pair.exponent ((O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ P_pair.exponent}) _ _ Γ _ hperf
        (FLModule.pullback S₁ ψ) (AcrisModUnramTarget (p := p) ι P_pair.exponent toGp hfix)
    ∀ g : Γ,
      Ideal.Quotient.mk (Ideal.span {(p : (O' : Type)) ^ P_pair.exponent}) (χ_tw⁻¹ g : (O' : Type)) •
          TcrisHom.galAction _ (AcrisModUnramTarget (p := p) ι P_pair.exponent toGp hfix) g w₁ - w₁ =
        TcrisHom.map (AcrisModUnramTarget (p := p) ι P_pair.exponent toGp hfix)
          ((FLModule.pullback_strictShortExact S₁ ψ).π.restrictScalars
            (@UnramCoeffRing.includeLeft p ⟨hp.out⟩ k _ P_pair.exponent _ _ _)
            (@UnramCoeffRing.frob_includeLeft p ⟨hp.out⟩ k _ _ P_pair.exponent _ _ _)
            (@UnramCoeffRing.frob_surjective p ⟨hp.out⟩ k _ _ P_pair.exponent _ _ _ hperf))
          (qY (y g))
  /-- Local constancy of `g ↦ sE₂ (y g)`. -/
  sE₂_y_locallyConstant : IsLocallyConstant (fun g : Γ => sE₂ (y g))

/-- Helper: `TcrisHom.galAction` commutes with the `A`-module action `TcrisHom.moduleCoeffWitt`. -/
private lemma TcrisHom.galAction_smulCoeffWitt
    {k : Type*} [CommRing k] [CharP k p] (n : ℕ)
    {A : Type*} [CommRing A] [Algebra (ZMod (p ^ n)) A]
    (hperf : Function.Surjective (frobenius k p))
    {Γ : Type*} [Group Γ]
    (M : FLModule (@UnramCoeffRing p ⟨hp.out⟩ k _ n A _ _)
      (@UnramCoeffRing.frob p ⟨hp.out⟩ k _ _ n A _ _) p)
    (P : FLPeriodTarget (@WittMod p ⟨hp.out⟩ k _ n) (@WittMod.frob p ⟨hp.out⟩ k _ _ n) p Γ)
    (g : Γ) (a : A)
    (t : TcrisHom (M.toWittFL p k n A hperf) P) :
    letI : Module A (TcrisHom (M.toWittFL p k n A hperf) P) :=
      TcrisHom.moduleCoeffWitt p k n A hperf M P
    TcrisHom.galAction (M.toWittFL p k n A hperf) P g (a • t) =
      a • TcrisHom.galAction (M.toWittFL p k n A hperf) P g t := by
  have : Fact p.Prime := ⟨hp.out⟩
  ext x; rfl

/-- Helper: `TcrisHom.map P (u.restrictScalars ...)` is `A`-linear for `TcrisHom.moduleCoeffWitt`. -/
private lemma TcrisHom.map_restrictScalars_smulCoeffWitt
    {k : Type*} [CommRing k] [CharP k p] (n : ℕ)
    {A : Type*} [CommRing A] [Algebra (ZMod (p ^ n)) A]
    (hperf : Function.Surjective (frobenius k p))
    {Γ : Type*} [Group Γ]
    {M N : FLModule (@UnramCoeffRing p ⟨hp.out⟩ k _ n A _ _)
      (@UnramCoeffRing.frob p ⟨hp.out⟩ k _ _ n A _ _) p}
    (P : FLPeriodTarget (@WittMod p ⟨hp.out⟩ k _ n) (@WittMod.frob p ⟨hp.out⟩ k _ _ n) p Γ)
    (u : FLModule.Hom M N) (a : A)
    (t : TcrisHom (N.toWittFL p k n A hperf) P) :
    letI : Module A (TcrisHom (M.toWittFL p k n A hperf) P) :=
      TcrisHom.moduleCoeffWitt p k n A hperf M P
    letI : Module A (TcrisHom (N.toWittFL p k n A hperf) P) :=
      TcrisHom.moduleCoeffWitt p k n A hperf N P
    TcrisHom.map P (u.restrictScalars (UnramCoeffRing.includeLeft p k n A)
      (UnramCoeffRing.frob_includeLeft p k n A)
      (UnramCoeffRing.frob_surjective p k n A hperf)) (a • t) =
    a • TcrisHom.map P (u.restrictScalars (UnramCoeffRing.includeLeft p k n A)
      (UnramCoeffRing.frob_includeLeft p k n A)
      (UnramCoeffRing.frob_surjective p k n A hperf)) t := by
  have : Fact p.Prime := ⟨hp.out⟩
  ext x
  let x' : M.Carrier := x
  change t.toLinearMap (UnramCoeffRing.includeRight p k n A a • u.toLinearMap x') =
    t.toLinearMap (u.toLinearMap (UnramCoeffRing.includeRight p k n A a • x'))
  rw [map_smul]

private lemma isLocallyConstant_twistChar_modPow.{v}
    {Γ : Type} [Group Γ] [OverGp Γ p] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    (hcont_toGp : Continuous (toGp : Γ → Gp p))
    {O' : CoeffRing p} {Y L : GalLattice O' Γ}
    (P_pair : Pairing Y L) {y : Γ → Y.Carrier} {x : Γ → L.Carrier}
    {k : Type} [CommRing k] [CharP k p] (hperf : Function.Surjective (frobenius k p))
    (ι : k →+* OFlat (p := p))
    (hfix : ∀ (g : Γ) (a : k), toGp g • ι a = ι a)
    (χ_tw : Γ →* (O' : Type)ˣ)
    (R_fl : GeneralUnramTwistedFLRealization.{v} (p := p) P_pair y x k hperf ι hfix χ_tw) :
    IsLocallyConstant (fun g : Γ =>
      Ideal.Quotient.mk (Ideal.span {(p : (O' : Type)) ^ P_pair.exponent}) (χ_tw⁻¹ g : (O' : Type))) := by
  have : Fact p.Prime := ⟨hp.out⟩
  let m := P_pair.exponent
  let O'_m := (O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ m}
  let mkO : (O' : Type) →+* O'_m := Ideal.Quotient.mk (Ideal.span {(p : (O' : Type)) ^ m})
  let _ : Algebra (ZMod (p ^ m)) O'_m := coeffQuotAlgebraZMod (p := p) O' m
  let P_unram := AcrisModUnramTarget (p := p) ι m toGp hfix
  have : Module.Finite (WittMod p k m) (R_fl.C.toWittFL p k m O'_m hperf).Carrier := R_fl.hfinC
  have hchi_loc : IsLocallyConstant (fun g : Γ => mkO (χ_tw g : (O' : Type))) := by
    have heC1_loc : IsLocallyConstant (fun g : Γ =>
        TcrisHom.galAction (R_fl.C.toWittFL p k m O'_m hperf) P_unram g (R_fl.eC 1)) :=
      TcrisHom.isLocallyConstant_acrisModUnram ι m toGp hcont_toGp hfix
        (R_fl.C.toWittFL p k m O'_m hperf) (R_fl.eC 1)
    have hcont_cyc : Continuous (fun g : Γ => (cyclotomicGp (toGp g) : ℤ_[p])) :=
      Units.continuous_val.comp ((continuous_cyclotomicChar p).comp hcont_toGp)
    rw [IsLocallyConstant.iff_eventually_eq] at heC1_loc ⊢
    intro g
    have hpos : (0 : ℝ) < (p : ℝ) ^ (-(m : ℤ)) := by
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.out.pos
      positivity
    have hnhds : ∀ᶠ g' : Γ in nhds g,
        ‖(cyclotomicGp (toGp g') : ℤ_[p]) - (cyclotomicGp (toGp g) : ℤ_[p])‖ < (p : ℝ) ^ (-(m : ℤ)) := by
      have hball : Metric.ball (cyclotomicGp (toGp g) : ℤ_[p]) ((p : ℝ) ^ (-(m : ℤ))) ∈
          nhds (cyclotomicGp (toGp g) : ℤ_[p]) := Metric.ball_mem_nhds _ hpos
      filter_upwards [(hcont_cyc.tendsto g).eventually hball] with g' hg'
      simpa [Metric.mem_ball, dist_eq_norm] using hg'
    filter_upwards [heC1_loc g, hnhds] with g' hg' hcy'
    have hact_eq : (cyclotomicGp (toGp g')).val • mkO (χ_tw g' : (O' : Type)) =
        (cyclotomicGp (toGp g)).val • mkO (χ_tw g : (O' : Type)) := by
      apply R_fl.eC.injective
      have h1 := R_fl.eC_equivariant g' 1
      have h2 := R_fl.eC_equivariant g 1
      rw [mul_one] at h1 h2
      rw [← h1, ← h2, hg']
    have hmem_p := (PadicInt.norm_le_pow_iff_mem_span_pow
      ((cyclotomicGp (toGp g') : ℤ_[p]) - (cyclotomicGp (toGp g) : ℤ_[p])) m).mp hcy'.le
    rw [Ideal.mem_span_singleton] at hmem_p
    rcases hmem_p with ⟨d, hd⟩
    have hcyc_act_eq : (cyclotomicGp (toGp g')).val • mkO (χ_tw g' : (O' : Type)) =
        (cyclotomicGp (toGp g)).val • mkO (χ_tw g' : (O' : Type)) := by
      apply sub_eq_zero.mp
      rw [← sub_smul, hd]
      change ((p : ℤ_[p]) ^ m * d) • mkO (χ_tw g' : (O' : Type)) = 0
      rw [mul_comm, mul_smul]
      have hkill : ∀ a : O'_m, ((p : ℤ_[p]) ^ m) • a = 0 := fun a => by
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
        have hsm : ((p : ℤ_[p]) ^ m) • Ideal.Quotient.mk (Ideal.span {(p : (O' : Type)) ^ m}) b =
            Ideal.Quotient.mk (Ideal.span {(p : (O' : Type)) ^ m}) ((p : (O' : Type)) ^ m * b) := by
          rw [← map_natCast (algebraMap ℤ_[p] (O' : Type)), ← map_pow, ← Algebra.smul_def]
          rfl
        rw [hsm]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right b _ (Ideal.subset_span rfl))
      rw [hkill, smul_zero]
    rw [hcyc_act_eq] at hact_eq
    have hinv := congrArg (((cyclotomicGp (toGp g))⁻¹ : ℤ_[p]ˣ).val • ·) hact_eq
    simpa [smul_smul, ← Units.val_mul, inv_mul_cancel] using hinv
  have hfun : (fun g : Γ => mkO (χ_tw⁻¹ g : (O' : Type))) =
      (fun g : Γ => mkO (χ_tw g⁻¹ : (O' : Type))) := by
    funext g
    congr 1
    change (((χ_tw g)⁻¹ : (O' : Type)ˣ) : (O' : Type)) = (χ_tw g⁻¹ : (O' : Type))
    rw [map_inv]
  rw [hfun]
  exact hchi_loc.comp_continuous continuous_inv

private lemma isCupCoboundary_of_yoneda_O_cochain
    {Γ : Type} [Group Γ] [OverGp Γ p] [TopologicalSpace Γ]
    {O' : CoeffRing p} {Y L : GalLattice O' Γ}
    (P_pair : Pairing Y L) {y : Γ → Y.Carrier} {x : Γ → L.Carrier}
    (hy_cocycle : ∀ g h : Γ, y (g * h) = y g + Y.ρ g (y h))
    (hx_cocycle : ∀ g h : Γ, x (g * h) = x g + L.ρ g (x h))
    (hdiag_cont : Continuous (fun g : Γ => zmodPowToUnits P_pair.exponent (P_pair.modPairing (y g) (x g))))
    (c_O : Γ → (O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ P_pair.exponent})
    (hc_O_loc : IsLocallyConstant c_O)
    (hyoneda_O : ∀ g h : Γ,
      Ideal.Quotient.mk (Ideal.span {(p : (O' : Type)) ^ P_pair.exponent})
          (P_pair.integralForm (Y.ρ g (y h) ⊗ₜ[O'] x g)) =
        c_O (g * h) - c_O g - (cyclotomicGp (toGp g)).val • c_O h) :
    P_pair.IsCupCoboundary y x := by
  let c : Γ → QuotSpan ((p : ℤ_[p]) ^ P_pair.exponent) := fun g => pairingToZpMod P_pair (c_O g)
  have hc_mul : ∀ g h : Γ,
      c (g * h) = c g + (cyclotomicGp (toGp g)).val • c h + P_pair.modPairing (Y.ρ g (y h)) (x g) := by
    intro g h
    have hproj := congrArg (pairingToZpMod P_pair) (hyoneda_O g h)
    rw [pairingToZpMod_mk, map_sub, map_sub, map_smul] at hproj
    have hmp : Submodule.mkQ (Ideal.span {(p : ℤ_[p]) ^ P_pair.exponent})
        (P_pair.toZp (P_pair.integralForm (Y.ρ g (y h) ⊗ₜ[O'] x g))) =
        P_pair.modPairing (Y.ρ g (y h)) (x g) := rfl
    rw [hmp] at hproj
    change P_pair.modPairing (Y.ρ g (y h)) (x g) = c (g * h) - c g - (cyclotomicGp (toGp g)).val • c h at hproj
    rw [hproj]
    abel
  let aBlk : Γ → (Y.Carrier →ₗ[ℤ_[p]] QuotSpan ((p : ℤ_[p]) ^ P_pair.exponent)) :=
    fun g => P_pair.modPairing.flip (x g)
  let bBlk : Γ → (ℤ_[p] →ₗ[ℤ_[p]] Y.Carrier) := fun g => LinearMap.smulRight LinearMap.id (y g)
  let wBlk : Γ → (ℤ_[p] →ₗ[ℤ_[p]] QuotSpan ((p : ℤ_[p]) ^ P_pair.exponent)) :=
    fun g => LinearMap.smulRight LinearMap.id (c g)
  let rep : UpperTriangular3StepRep (cyclotomicQuotRep (p := p) (Γ := Γ) P_pair.exponent)
      (galLatticeZpRep Y) (Representation.trivial ℤ_[p] Γ ℤ_[p]) :=
    UpperTriangular3StepRep.ofNormalizedBlocks aBlk bBlk wBlk
      (fun g h => LinearMap.ext fun v => by
        change P_pair.modPairing v (x (g * h)) =
          P_pair.modPairing v (x g) + (cyclotomicGp (toGp g)).val • P_pair.modPairing (Y.ρ g⁻¹ v) (x h)
        rw [hx_cocycle g h, (P_pair.modPairing v).map_add, ← modPairing_equivariant P_pair g (Y.ρ g⁻¹ v) (x h)]
        have hinv : Y.ρ g (Y.ρ g⁻¹ v) = v := by
          rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
        rw [hinv])
      (fun g h => LinearMap.ext fun r => by
        change r • y (g * h) = r • y g + (galLatticeZpRep Y g) (r • y h)
        rw [hy_cocycle g h, smul_add, (galLatticeZpRep Y g).map_smul r (y h)]
        rfl)
      (fun g h => LinearMap.ext fun r => by
        change r • c (g * h) =
          r • c g + (cyclotomicGp (toGp g)).val • (r • c h) +
            P_pair.modPairing ((galLatticeZpRep Y g) (r • y h)) (x g)
        rw [hc_mul g h, smul_add, smul_add, smul_comm r (cyclotomicGp (toGp g)).val (c h),
          (galLatticeZpRep Y g).map_smul r (y h), P_pair.modPairing.map_smul r (galLatticeZpRep Y g (y h)),
          LinearMap.smul_apply]
        rfl)
  let μ : (ℤ_[p] →ₗ[ℤ_[p]] QuotSpan ((p : ℤ_[p]) ^ P_pair.exponent)) →ₗ[ℤ_[p]]
      QuotSpan ((p : ℤ_[p]) ^ P_pair.exponent) :=
    LinearMap.applyₗ (1 : ℤ_[p])
  refine rep.isCupCoboundary_of_equivariant_factoring_swap P_pair hy_cocycle hx_cocycle hdiag_cont
    μ (fun g f => rfl) (fun g h => ?_) ?_
  · change (rep.aBlock g) ((galLatticeZpRep Y g) ((rep.bBlock h) 1)) = P_pair.modPairing (Y.ρ g (y h)) (x g)
    rw [UpperTriangular3StepRep.ofNormalizedBlocks_aBlock, UpperTriangular3StepRep.ofNormalizedBlocks_bBlock]
    simp [aBlk, bBlk, galLatticeZpRep]
  · have hfun : (fun g : Γ => zmodPowToUnits P_pair.exponent (μ (rep.wBlock g))) =
        fun g : Γ => zmodPowToUnits P_pair.exponent (c g) := by
      funext g
      rw [UpperTriangular3StepRep.ofNormalizedBlocks_wBlock]
      simp [μ, wBlk]
    rw [hfun]
    exact (hc_O_loc.comp (fun a => zmodPowToUnits P_pair.exponent (pairingToZpMod P_pair a))).continuous

private lemma yoneda_O_identity_of_cocycle_data
    {Γ : Type} [Group Γ] [OverGp Γ p]
    {O' : CoeffRing p} {Y L : GalLattice O' Γ}
    (P_pair : Pairing Y L) {y : Γ → Y.Carrier} {x : Γ → L.Carrier}
    (hy_cocycle : ∀ g h : Γ, y (g * h) = y g + Y.ρ g (y h))
    {W : Type*} [AddCommGroup W]
    (ρW_fn : Γ → W → W)
    (hρW_add : ∀ g w₁ w₂, ρW_fn g (w₁ + w₂) = ρW_fn g w₁ + ρW_fn g w₂)
    (hρW_sub : ∀ g w₁ w₂, ρW_fn g (w₁ - w₂) = ρW_fn g w₁ - ρW_fn g w₂)
    (hρW_mul : ∀ g h w, ρW_fn (g * h) w = ρW_fn g (ρW_fn h w))
    (ιC : ((O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ P_pair.exponent}) →+ W)
    (hιC_inj : Function.Injective ιC)
    (hιC_equiv : ∀ (g : Γ) (a : (O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ P_pair.exponent}),
      ρW_fn g (ιC a) = ιC ((cyclotomicGp (toGp g)).val • a))
    (sB : Y.Carrier →+ W)
    (hsB_cocycle : ∀ (g : Γ) (b : Y.Carrier),
      ρW_fn g (sB b) - sB (Y.ρ g b) =
        ιC (Ideal.Quotient.mk (Ideal.span {(p : (O' : Type)) ^ P_pair.exponent})
          (P_pair.integralForm (Y.ρ g b ⊗ₜ[O'] x g))))
    (w₀ : W)
    (c_O : Γ → (O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ P_pair.exponent})
    (hw₀_cob : ∀ g : Γ, ρW_fn g w₀ - w₀ = sB (y g) + ιC (c_O g)) :
    ∀ g h : Γ,
      Ideal.Quotient.mk (Ideal.span {(p : (O' : Type)) ^ P_pair.exponent})
          (P_pair.integralForm (Y.ρ g (y h) ⊗ₜ[O'] x g)) =
        c_O (g * h) - c_O g - (cyclotomicGp (toGp g)).val • c_O h := by
  intro g h
  apply hιC_inj
  have h1 : ρW_fn (g * h) w₀ - w₀ = sB (y g) + sB (Y.ρ g (y h)) + ιC (c_O (g * h)) := by
    rw [hw₀_cob (g * h), hy_cocycle g h, map_add sB]
  have h2 : ρW_fn (g * h) w₀ - w₀ =
      sB (y g) + ρW_fn g (sB (y h)) + ιC (c_O g) + ιC ((cyclotomicGp (toGp g)).val • c_O h) := by
    have hstep := congrArg (ρW_fn g) (hw₀_cob h)
    rw [hρW_sub, hρW_add, ← hρW_mul, hιC_equiv] at hstep
    calc ρW_fn (g * h) w₀ - w₀
        = (ρW_fn (g * h) w₀ - ρW_fn g w₀) + (ρW_fn g w₀ - w₀) := by abel
      _ = (ρW_fn g (sB (y h)) + ιC ((cyclotomicGp (toGp g)).val • c_O h)) +
          (sB (y g) + ιC (c_O g)) := by rw [hstep, hw₀_cob g]
      _ = sB (y g) + ρW_fn g (sB (y h)) + ιC (c_O g) + ιC ((cyclotomicGp (toGp g)).val • c_O h) := by
          abel
  have hdiff : ρW_fn g (sB (y h)) - sB (Y.ρ g (y h)) =
      ιC (c_O (g * h)) - ιC (c_O g) - ιC ((cyclotomicGp (toGp g)).val • c_O h) := by
    have heq := h1.symm.trans h2
    calc ρW_fn g (sB (y h)) - sB (Y.ρ g (y h))
        = (sB (y g) + ρW_fn g (sB (y h)) + ιC (c_O g) + ιC ((cyclotomicGp (toGp g)).val • c_O h)) -
          sB (y g) - sB (Y.ρ g (y h)) - ιC (c_O g) - ιC ((cyclotomicGp (toGp g)).val • c_O h) := by abel
      _ = (sB (y g) + sB (Y.ρ g (y h)) + ιC (c_O (g * h))) -
          sB (y g) - sB (Y.ρ g (y h)) - ιC (c_O g) - ιC ((cyclotomicGp (toGp g)).val • c_O h) := by rw [← heq]
      _ = ιC (c_O (g * h)) - ιC (c_O g) - ιC ((cyclotomicGp (toGp g)).val • c_O h) := by abel
  rw [hsB_cocycle g (y h)] at hdiff
  rw [map_sub ιC, map_sub ιC]
  exact hdiff

set_option maxHeartbeats 3200000 in
/-- **Main General-`O'` & Unramified Twisted Cup-Vanishing Theorem (no `hloc_W`):**
Given a `GeneralUnramTwistedFLRealization` over `R_m = W_m(k) ⊗ (O' / p^m)` with an arbitrary
Lubin–Tate twist `χ_tw : Γ →* O'ˣ` and continuous `toGp : Γ → Gp p`:
1. Constructs the 3-step pullback tower `T : ThreeStepFLPullbackTower` over `R_m`,
2. Restricts scalars to `WittMod p k m` and lifts `w₁` to `w₀` via
   `AcrisModUnramTarget.fundExactSurjUnit`,
3. Proves local constancy of `g ↦ TcrisHom.galAction _ P_unram g w₀` and
   `g ↦ (χ_tw⁻¹ g mod p^m)` via Section 1 (`TcrisHom.isLocallyConstant_acrisModUnram`),
4. Untwists by `χ_tw⁻¹`, extracts the Yoneda identity in `O' / p^m`, projects via `P_pair.toZp`
   to `QuotSpan (p ^ m)`, and proves `P_pair.IsCupCoboundary y x` via
   `ExplicitCochainVerification.UpperTriangular3StepRep.isCupCoboundary_of_equivariant_factoring_swap`. -/
theorem isCupCoboundary_of_generalUnramTwistedFLRealization.{v}
    {Γ : Type} [Group Γ] [OverGp Γ p] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    (hcont_toGp : Continuous (toGp : Γ → Gp p))
    {O' : CoeffRing p} {Y L : GalLattice O' Γ}
    (P_pair : Pairing Y L) {y : Γ → Y.Carrier} {x : Γ → L.Carrier}
    (hy_cocycle : ∀ g h : Γ, y (g * h) = y g + Y.ρ g (y h))
    (hx_cocycle : ∀ g h : Γ, x (g * h) = x g + L.ρ g (x h))
    (hdiag_cont : Continuous (fun g : Γ => zmodPowToUnits P_pair.exponent (P_pair.modPairing (y g) (x g))))
    {k : Type} [CommRing k] [CharP k p] (hperf : Function.Surjective (frobenius k p))
    (ι : k →+* OFlat (p := p))
    (hfix : ∀ (g : Γ) (a : k), toGp g • ι a = ι a)
    (χ_tw : Γ →* (O' : Type)ˣ)
    (R_fl : GeneralUnramTwistedFLRealization.{v} (p := p) P_pair y x k hperf ι hfix χ_tw) :
    P_pair.IsCupCoboundary y x := by
  have : Fact p.Prime := ⟨hp.out⟩
  let m := P_pair.exponent
  let O'_m := (O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ m}
  let mkO : (O' : Type) →+* O'_m := Ideal.Quotient.mk (Ideal.span {(p : (O' : Type)) ^ m})
  let _ : Algebra (ZMod (p ^ m)) O'_m := coeffQuotAlgebraZMod (p := p) O' m
  let P_unram := AcrisModUnramTarget (p := p) ι m toGp hfix
  let fInc := UnramCoeffRing.includeLeft p k m O'_m
  let hfInc := UnramCoeffRing.frob_includeLeft p k m O'_m
  let hσSurj := UnramCoeffRing.frob_surjective p k m O'_m hperf
  -- Step 1: Build the 3-step pullback tower `T` over `R_m = UnramCoeffRing p k m O'_m`.
  obtain ⟨T⟩ := exists_threeStepFLPullbackTower R_fl.S₁ R_fl.ψ R_fl.S₂ R_fl.hprojY R_fl.hprojC
  -- Step 2: Restrict `T.seqLeft` to `WittMod p k m` and lift `R_fl.w₁` to `w₀` using
  -- `AcrisModUnramTarget.fundExactSurjUnit`.
  let seqLeftW := T.seqLeft.restrictScalars fInc hfInc hσSurj
  obtain ⟨hL_inj, hL_exact, hL_surj⟩ :=
    TcrisHom.shortExact_of_unitDevissage P_unram
      (AcrisModUnramTarget.fundExactSurjUnit (p := p) ι m toGp hfix) seqLeftW R_fl.hC_dev
  obtain ⟨w₀, hw₀⟩ := hL_surj R_fl.w₁
  -- Canonical `O'_m`-module structures on `TcrisHom (M.toWittFL ...) P_unram`.
  let modW : Module O'_m (TcrisHom (T.W.toWittFL p k m O'_m hperf) P_unram) :=
    TcrisHom.moduleCoeffWitt p k m O'_m hperf T.W P_unram
  let modE₂ : Module O'_m (TcrisHom (R_fl.E₂.toWittFL p k m O'_m hperf) P_unram) :=
    TcrisHom.moduleCoeffWitt p k m O'_m hperf R_fl.E₂ P_unram
  let modC : Module O'_m (TcrisHom (R_fl.C.toWittFL p k m O'_m hperf) P_unram) :=
    TcrisHom.moduleCoeffWitt p k m O'_m hperf R_fl.C P_unram
  let modPB : Module O'_m (TcrisHom ((FLModule.pullback R_fl.S₁ R_fl.ψ).toWittFL p k m O'_m hperf) P_unram) :=
    TcrisHom.moduleCoeffWitt p k m O'_m hperf (FLModule.pullback R_fl.S₁ R_fl.ψ) P_unram
  -- Step 3: Local constancy of `w₀` and `g ↦ mkO (χ_tw⁻¹ g)` via Section 1.
  have : Module.Finite (WittMod p k m) (R_fl.A.toWittFL p k m O'_m hperf).Carrier := R_fl.hfinA
  have : Module.Finite (WittMod p k m) (R_fl.Y_fl.toWittFL p k m O'_m hperf).Carrier := R_fl.hfinY
  have : Module.Finite (WittMod p k m) (R_fl.C.toWittFL p k m O'_m hperf).Carrier := R_fl.hfinC
  have : Module.Finite (WittMod p k m) (R_fl.E₂.toWittFL p k m O'_m hperf).Carrier :=
    moduleFinite_of_shortExact
      (R_fl.S₂.ι.restrictScalars fInc hfInc hσSurj).toLinearMap
      (R_fl.S₂.π.restrictScalars fInc hfInc hσSurj).toLinearMap
      R_fl.S₂.surj (R_fl.S₂.restrictScalars fInc hfInc hσSurj).exact
  have : Module.Finite (WittMod p k m) (T.W.toWittFL p k m O'_m hperf).Carrier :=
    moduleFinite_of_shortExact
      (T.seqRight.ι.restrictScalars fInc hfInc hσSurj).toLinearMap
      (T.seqRight.π.restrictScalars fInc hfInc hσSurj).toLinearMap
      T.seqRight.surj (T.seqRight.restrictScalars fInc hfInc hσSurj).exact
  have hw₀_loc : IsLocallyConstant (fun g : Γ =>
      TcrisHom.galAction (T.W.toWittFL p k m O'_m hperf) P_unram g w₀) :=
    TcrisHom.isLocallyConstant_acrisModUnram ι m toGp hcont_toGp hfix
      (T.W.toWittFL p k m O'_m hperf) w₀
  have hchiInv_loc : IsLocallyConstant (fun g : Γ => mkO (χ_tw⁻¹ g : (O' : Type))) :=
    isLocallyConstant_twistChar_modPow hcont_toGp P_pair hperf ι hfix χ_tw R_fl
  -- Step 4: Untwisted `Γ`-action on `TcrisHom (T.W.toWittFL ...) P_unram` and Yoneda extraction.
  let ρW_fn : Γ → TcrisHom (T.W.toWittFL p k m O'_m hperf) P_unram →
      TcrisHom (T.W.toWittFL p k m O'_m hperf) P_unram :=
    fun g w => mkO (χ_tw⁻¹ g : (O' : Type)) •
      TcrisHom.galAction (T.W.toWittFL p k m O'_m hperf) P_unram g w
  have hρW_add : ∀ g w₁ w₂, ρW_fn g (w₁ + w₂) = ρW_fn g w₁ + ρW_fn g w₂ := by
    intro g w₁ w₂
    dsimp only [ρW_fn]
    rw [TcrisHom.galAction_add, smul_add]
  have hρW_sub : ∀ g w₁ w₂, ρW_fn g (w₁ - w₂) = ρW_fn g w₁ - ρW_fn g w₂ := by
    intro g w₁ w₂
    dsimp only [ρW_fn]
    rw [TcrisHom.galAction_sub, smul_sub]
  have hρW_mul : ∀ g h w, ρW_fn (g * h) w = ρW_fn g (ρW_fn h w) := by
    intro g h w
    dsimp only [ρW_fn]
    rw [TcrisHom.galAction_smulCoeffWitt, smul_smul, ← map_mul, ← Units.val_mul, ← map_mul,
      TcrisHom.galAction_mul]
  let ιC : O'_m →+ TcrisHom (T.W.toWittFL p k m O'_m hperf) P_unram :=
    (TcrisHom.map P_unram (T.seqLeft.π.restrictScalars fInc hfInc hσSurj)).comp R_fl.eC.toAddMonoidHom
  have hιC_inj : Function.Injective ιC := hL_inj.comp R_fl.eC.injective
  have hιC_equiv : ∀ (g : Γ) (a : O'_m),
      ρW_fn g (ιC a) = ιC ((cyclotomicGp (toGp g)).val • a) := by
    intro g a
    have h1 : TcrisHom.galAction (T.W.toWittFL p k m O'_m hperf) P_unram g
        (TcrisHom.map P_unram (T.seqLeft.π.restrictScalars fInc hfInc hσSurj) (R_fl.eC a)) =
        TcrisHom.map P_unram (T.seqLeft.π.restrictScalars fInc hfInc hσSurj)
          (TcrisHom.galAction (R_fl.C.toWittFL p k m O'_m hperf) P_unram g (R_fl.eC a)) :=
      (TcrisHom.map_galAction P_unram (T.seqLeft.π.restrictScalars fInc hfInc hσSurj) g (R_fl.eC a)).symm
    have h2 : mkO (χ_tw⁻¹ g : (O' : Type)) •
        TcrisHom.map P_unram (T.seqLeft.π.restrictScalars fInc hfInc hσSurj)
          (R_fl.eC ((cyclotomicGp (toGp g)).val • (mkO (χ_tw g : (O' : Type)) * a))) =
        TcrisHom.map P_unram (T.seqLeft.π.restrictScalars fInc hfInc hσSurj)
          (mkO (χ_tw⁻¹ g : (O' : Type)) •
            R_fl.eC ((cyclotomicGp (toGp g)).val • (mkO (χ_tw g : (O' : Type)) * a))) :=
      (TcrisHom.map_restrictScalars_smulCoeffWitt (p := p) m hperf P_unram T.seqLeft.π _ _).symm
    have hmul_smul : mkO (χ_tw⁻¹ g : (O' : Type)) •
        ((cyclotomicGp (toGp g)).val • (mkO (χ_tw g : (O' : Type)) * a)) =
        (cyclotomicGp (toGp g)).val • a := by
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
      change mkO ((χ_tw⁻¹ g : (O' : Type)) * ((cyclotomicGp (toGp g)).val • ((χ_tw g : (O' : Type)) * b))) =
        mkO ((cyclotomicGp (toGp g)).val • b)
      congr 1
      rw [mul_smul_comm, ← mul_assoc]
      have hmul1 : (χ_tw⁻¹ g : (O' : Type)) * (χ_tw g : (O' : Type)) = 1 := Units.inv_mul (χ_tw g)
      rw [hmul1, one_mul]
    have heC_smul : mkO (χ_tw⁻¹ g : (O' : Type)) •
        R_fl.eC ((cyclotomicGp (toGp g)).val • (mkO (χ_tw g : (O' : Type)) * a)) =
        R_fl.eC (mkO (χ_tw⁻¹ g : (O' : Type)) •
          ((cyclotomicGp (toGp g)).val • (mkO (χ_tw g : (O' : Type)) * a))) :=
      (R_fl.eC.map_smul (mkO (χ_tw⁻¹ g : (O' : Type)))
        ((cyclotomicGp (toGp g)).val • (mkO (χ_tw g : (O' : Type)) * a))).symm
    calc ρW_fn g (ιC a)
        = mkO (χ_tw⁻¹ g : (O' : Type)) •
            TcrisHom.map P_unram (T.seqLeft.π.restrictScalars fInc hfInc hσSurj)
              (TcrisHom.galAction (R_fl.C.toWittFL p k m O'_m hperf) P_unram g (R_fl.eC a)) :=
            congrArg (mkO (χ_tw⁻¹ g : (O' : Type)) • ·) h1
      _ = TcrisHom.map P_unram (T.seqLeft.π.restrictScalars fInc hfInc hσSurj)
            (mkO (χ_tw⁻¹ g : (O' : Type)) •
              R_fl.eC ((cyclotomicGp (toGp g)).val • (mkO (χ_tw g : (O' : Type)) * a))) := by
            rw [R_fl.eC_equivariant g a, h2]
      _ = ιC ((cyclotomicGp (toGp g)).val • a) := by
            exact congrArg (TcrisHom.map P_unram (T.seqLeft.π.restrictScalars fInc hfInc hσSurj))
              (heC_smul.trans (congrArg R_fl.eC hmul_smul))
  let sB : Y.Carrier →+ TcrisHom (T.W.toWittFL p k m O'_m hperf) P_unram :=
    (TcrisHom.map P_unram (T.seqRight.π.restrictScalars fInc hfInc hσSurj)).comp R_fl.sE₂
  have hsB_cocycle : ∀ (g : Γ) (b : Y.Carrier),
      ρW_fn g (sB b) - sB (Y.ρ g b) =
        ιC (mkO (P_pair.integralForm (Y.ρ g b ⊗ₜ[O'] x g))) := by
    intro g b
    have h1 : TcrisHom.galAction (T.W.toWittFL p k m O'_m hperf) P_unram g
        (TcrisHom.map P_unram (T.seqRight.π.restrictScalars fInc hfInc hσSurj) (R_fl.sE₂ b)) =
        TcrisHom.map P_unram (T.seqRight.π.restrictScalars fInc hfInc hσSurj)
          (TcrisHom.galAction (R_fl.E₂.toWittFL p k m O'_m hperf) P_unram g (R_fl.sE₂ b)) :=
      (TcrisHom.map_galAction P_unram (T.seqRight.π.restrictScalars fInc hfInc hσSurj) g (R_fl.sE₂ b)).symm
    have h2 : mkO (χ_tw⁻¹ g : (O' : Type)) •
        TcrisHom.map P_unram (T.seqRight.π.restrictScalars fInc hfInc hσSurj)
          (TcrisHom.galAction (R_fl.E₂.toWittFL p k m O'_m hperf) P_unram g (R_fl.sE₂ b)) =
        TcrisHom.map P_unram (T.seqRight.π.restrictScalars fInc hfInc hσSurj)
          (mkO (χ_tw⁻¹ g : (O' : Type)) •
            TcrisHom.galAction (R_fl.E₂.toWittFL p k m O'_m hperf) P_unram g (R_fl.sE₂ b)) :=
      (TcrisHom.map_restrictScalars_smulCoeffWitt (p := p) m hperf P_unram T.seqRight.π _ _).symm
    calc ρW_fn g (sB b) - sB (Y.ρ g b)
        = TcrisHom.map P_unram (T.seqRight.π.restrictScalars fInc hfInc hσSurj)
            (mkO (χ_tw⁻¹ g : (O' : Type)) •
              TcrisHom.galAction (R_fl.E₂.toWittFL p k m O'_m hperf) P_unram g (R_fl.sE₂ b) -
              R_fl.sE₂ (Y.ρ g b)) := by
            dsimp only [ρW_fn, sB]
            change mkO (χ_tw⁻¹ g : (O' : Type)) •
                TcrisHom.galAction (T.W.toWittFL p k m O'_m hperf) P_unram g
                  (TcrisHom.map P_unram (T.seqRight.π.restrictScalars fInc hfInc hσSurj) (R_fl.sE₂ b)) -
                TcrisHom.map P_unram (T.seqRight.π.restrictScalars fInc hfInc hσSurj) (R_fl.sE₂ (Y.ρ g b)) = _
            rw [h1, h2, ← map_sub (TcrisHom.map P_unram (T.seqRight.π.restrictScalars fInc hfInc hσSurj))]
      _ = TcrisHom.map P_unram (T.seqRight.π.restrictScalars fInc hfInc hσSurj)
            (TcrisHom.map P_unram (R_fl.S₂.π.restrictScalars fInc hfInc hσSurj)
              (R_fl.eC (mkO (P_pair.integralForm (Y.ρ g b ⊗ₜ[O'] x g))))) :=
            congrArg (TcrisHom.map P_unram (T.seqRight.π.restrictScalars fInc hfInc hσSurj))
              (R_fl.sE₂_cocycle g b)
      _ = ιC (mkO (P_pair.integralForm (Y.ρ g b ⊗ₜ[O'] x g))) :=
            TcrisHom.ext fun v =>
              congrArg (R_fl.eC (mkO (P_pair.integralForm (Y.ρ g b ⊗ₜ[O'] x g)))).toLinearMap
                (congrArg (fun u : FLModule.Hom T.W R_fl.C => u.toLinearMap v) T.comm_π)
  -- Extract the 1-cochain `c_O : Γ → O'_m` from `ρW_fn g w₀ - w₀ - sB (y g) ∈ range (map seqLeft.π)`.
  have hmem_range : ∀ g : Γ,
      ρW_fn g w₀ - w₀ - sB (y g) ∈ Set.range (TcrisHom.map P_unram seqLeftW.π) := by
    intro g
    refine (Set.ext_iff.mp hL_exact (ρW_fn g w₀ - w₀ - sB (y g))).mpr ?_
    change TcrisHom.map P_unram seqLeftW.ι (ρW_fn g w₀ - w₀ - sB (y g)) = 0
    rw [map_sub, map_sub]
    have h1 : TcrisHom.map P_unram seqLeftW.ι (ρW_fn g w₀) =
        mkO (χ_tw⁻¹ g : (O' : Type)) •
          TcrisHom.galAction ((FLModule.pullback R_fl.S₁ R_fl.ψ).toWittFL p k m O'_m hperf) P_unram g R_fl.w₁ := by
      have hm1 := TcrisHom.map_restrictScalars_smulCoeffWitt (p := p) m hperf P_unram T.seqLeft.ι
        (mkO (χ_tw⁻¹ g : (O' : Type))) (TcrisHom.galAction (T.W.toWittFL p k m O'_m hperf) P_unram g w₀)
      have hm2 := TcrisHom.map_galAction P_unram seqLeftW.ι g w₀
      exact hm1.trans (congrArg (mkO (χ_tw⁻¹ g : (O' : Type)) • ·) (hm2.trans (congrArg _ hw₀)))
    have h2 : TcrisHom.map P_unram seqLeftW.ι (sB (y g)) =
        TcrisHom.map P_unram ((FLModule.pullback_strictShortExact R_fl.S₁ R_fl.ψ).π.restrictScalars fInc hfInc hσSurj)
          (R_fl.qY (y g)) := by
      refine TcrisHom.ext fun v => ?_
      have hv : T.seqRight.π.toLinearMap (T.seqLeft.ι.toLinearMap v) =
          R_fl.S₂.ι.toLinearMap ((FLModule.pullback_strictShortExact R_fl.S₁ R_fl.ψ).π.toLinearMap v) :=
        congrArg (fun u : FLModule.Hom (FLModule.pullback R_fl.S₁ R_fl.ψ) R_fl.E₂ => u.toLinearMap v) T.comm_mid
      have hsE2 := congrArg (fun φ : TcrisHom (R_fl.Y_fl.toWittFL p k m O'_m hperf) P_unram =>
        φ.toLinearMap ((FLModule.pullback_strictShortExact R_fl.S₁ R_fl.ψ).π.toLinearMap v)) (R_fl.sE₂_proj (y g))
      exact (congrArg (R_fl.sE₂ (y g)).toLinearMap hv).trans hsE2
    have hdiff_eq : TcrisHom.map P_unram seqLeftW.ι (ρW_fn g w₀) -
        TcrisHom.map P_unram seqLeftW.ι w₀ =
        TcrisHom.map P_unram ((FLModule.pullback_strictShortExact R_fl.S₁ R_fl.ψ).π.restrictScalars fInc hfInc hσSurj)
          (R_fl.qY (y g)) :=
      (congrArg₂ (· - ·) h1 hw₀).trans (R_fl.w₁_coboundary g)
    exact (congrArg₂ (· - ·) hdiff_eq h2).trans (sub_self _)
  choose u hu using hmem_range
  let c_O : Γ → O'_m := fun g => R_fl.eC.symm (u g)
  have hc_O_eq : ∀ g : Γ, ιC (c_O g) = ρW_fn g w₀ - w₀ - sB (y g) := fun g =>
    (congrArg (TcrisHom.map P_unram seqLeftW.π) (R_fl.eC.apply_symm_apply (u g))).trans (hu g)
  have hw₀_cob : ∀ g : Γ, ρW_fn g w₀ - w₀ = sB (y g) + ιC (c_O g) := fun g => by
    rw [hc_O_eq g]; abel
  -- Local constancy of `c_O`.
  have hc_O_loc : IsLocallyConstant c_O := by
    have hρw₀_loc : IsLocallyConstant (fun g : Γ => ρW_fn g w₀) :=
      IsLocallyConstant.comp₂ hchiInv_loc hw₀_loc (fun a w => a • w)
    have hsBy_loc : IsLocallyConstant (fun g : Γ => sB (y g)) := by
      have hloc := R_fl.sE₂_y_locallyConstant
      rw [IsLocallyConstant.iff_eventually_eq] at hloc ⊢
      intro g
      filter_upwards [hloc g] with g' hg'
      exact congrArg (TcrisHom.map P_unram (T.seqRight.π.restrictScalars fInc hfInc hσSurj)) hg'
    have hδ_loc : IsLocallyConstant (fun g : Γ => ρW_fn g w₀ - w₀ - sB (y g)) :=
      (hρw₀_loc.sub (IsLocallyConstant.const w₀)).sub hsBy_loc
    rw [IsLocallyConstant.iff_eventually_eq] at hδ_loc ⊢
    intro g
    filter_upwards [hδ_loc g] with g' hg'
    exact hιC_inj ((hc_O_eq g').trans (hg'.trans (hc_O_eq g).symm))
  -- Step 5: Yoneda connecting identity in `O'_m` and projection along `pairingToZpMod P_pair`.
  have hyoneda_O := yoneda_O_identity_of_cocycle_data P_pair hy_cocycle ρW_fn
    hρW_add hρW_sub hρW_mul ιC hιC_inj hιC_equiv sB hsB_cocycle w₀ c_O hw₀_cob
  exact isCupCoboundary_of_yoneda_O_cochain P_pair hy_cocycle hx_cocycle hdiag_cont c_O hc_O_loc hyoneda_O

/-- **General-`O` Twisted Unramified Cup-Vanishing Witness:**
The analogue of `ShadowReplacementTest.HasFLCupVanishingRealization` for the general-`O`, arbitrary-`f`,
Lubin–Tate-twisted unramified realization `GeneralUnramTwistedFLRealization`, without `hloc_W`. -/
def HasGeneralUnramTwistedFLRealization {ℓ : ℕ} [ThePrime ℓ] {Γ : Type} [Group Γ] [OverGp Γ ℓ]
    [TopologicalSpace Γ] {O : CoeffRing ℓ} {Y L : GalLattice O Γ}
    (P : Pairing Y L) (y : Γ → Y.Carrier) (x : Γ → L.Carrier) : Prop :=
  ∃ (O' : CoeffRing ℓ) (hle : O ≤ O')
    (k : Type) (_ : CommRing k) (_ : CharP k ℓ)
    (hperf : Function.Surjective (frobenius k ℓ))
    (ι : k →+* OFlat (p := ℓ))
    (hfix : ∀ (g : Γ) (a : k), toGp g • ι a = ι a)
    (χ_tw : Γ →* (O' : Type)ˣ),
    letI : Algebra O O' := (Subalgebra.inclusion hle).toAlgebra
    letI : IsScalarTower ℤ_[ℓ] O O' := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    ∀ (r : O' →ₗ[O] O) (_ : r 1 = 1),
      Nonempty (GeneralUnramTwistedFLRealization.{0} (p := ℓ)
        (baseChangePairingOfRetraction (p := ℓ) O' r P)
        (baseChangeCocycle (p := ℓ) O' y) (baseChangeCocycle (p := ℓ) O' x)
        k hperf ι hfix χ_tw)

/-- Helper: `IsOpenEmbedding toGp` implies `IsTopologicalGroup Γ`. -/
private lemma isTopologicalGroup_of_openEmb {ℓ : ℕ} [ThePrime ℓ]
    {Γ : Type} [Group Γ] [OverGp Γ ℓ] [TopologicalSpace Γ]
    (h_open : Topology.IsOpenEmbedding (toGp : Γ → Gp ℓ)) :
    IsTopologicalGroup Γ where
  continuous_mul := by
    rw [h_open.isInducing.continuous_iff]
    have hcomp : (⇑(toGp : Γ →* Gp ℓ) ∘ fun q : Γ × Γ => q.1 * q.2) =
        (fun q : Gp ℓ × Gp ℓ => q.1 * q.2) ∘ Prod.map toGp toGp := by
      funext q; simp [map_mul]
    rw [hcomp]
    exact continuous_mul.comp (h_open.continuous.prodMap h_open.continuous)
  continuous_inv := by
    rw [h_open.isInducing.continuous_iff]
    have hcomp : (⇑(toGp : Γ →* Gp ℓ) ∘ fun g : Γ => g⁻¹) = (fun x : Gp ℓ => x⁻¹) ∘ toGp := by
      funext g; simp [map_inv]
    rw [hcomp]
    exact continuous_inv.comp h_open.continuous

/-- **General-`O` Cup-Coboundary Theorem (Coefficient Descent + Unramified Twisted FL):**
From `HasGeneralUnramTwistedFLRealization P y x` (with no `hloc_W`, arbitrary `O : CoeffRing ℓ`,
arbitrary unramified residue degree `f ≥ 1`, and arbitrary Lubin–Tate twist `χ_tw`), proves
`P.IsCupCoboundary y x`. -/
theorem isCupCoboundary_of_generalO_fl {ℓ : ℕ} [ThePrime ℓ] {Γ : Type} [Group Γ] [OverGp Γ ℓ]
    [TopologicalSpace Γ] {O : CoeffRing ℓ}
    (h_open : Topology.IsOpenEmbedding (toGp : Γ → Gp ℓ))
    {Y L : GalLattice O Γ}
    (hY_pc : IsPotentiallyCrystalline Y.ρ) (hL_pc : IsPotentiallyCrystalline L.ρ)
    (P : Pairing Y L) {y : Γ → Y.Carrier} {x : Γ → L.Carrier}
    (hy : y ∈ crysCocycles Y.ρ) (hx : x ∈ crysCocycles L.ρ)
    (h_fl : HasGeneralUnramTwistedFLRealization P y x) :
    P.IsCupCoboundary y x := by
  let _ : IsTopologicalGroup Γ := isTopologicalGroup_of_openEmb h_open
  rcases h_fl with ⟨O', hle, k, _, _, hperf, ι, hfix, χ_tw, hR⟩
  let _ : Algebra O O' := (Subalgebra.inclusion hle).toAlgebra
  let _ : IsScalarTower ℤ_[ℓ] O O' := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  obtain ⟨r, hr1⟩ := CoeffRing.exists_retraction_of_le (p := ℓ) hle
  obtain ⟨R_fl⟩ := hR r hr1
  have hy'_cocycle : ∀ g h : Γ,
      baseChangeCocycle (p := ℓ) O' y (g * h) =
        baseChangeCocycle (p := ℓ) O' y g +
          (baseChangeLattice (p := ℓ) O' Y).ρ g (baseChangeCocycle (p := ℓ) O' y h) := by
    intro g h
    change (1 : (O' : Type)) ⊗ₜ[O] y (g * h) =
      (1 : (O' : Type)) ⊗ₜ[O] y g + (baseChangeLattice (p := ℓ) O' Y).ρ g ((1 : (O' : Type)) ⊗ₜ[O] y h)
    rw [crysCocycles_isCocycle hy g h, TensorProduct.tmul_add, baseChangeLattice_rho_tmul]
  have hx'_cocycle : ∀ g h : Γ,
      baseChangeCocycle (p := ℓ) O' x (g * h) =
        baseChangeCocycle (p := ℓ) O' x g +
          (baseChangeLattice (p := ℓ) O' L).ρ g (baseChangeCocycle (p := ℓ) O' x h) := by
    intro g h
    change (1 : (O' : Type)) ⊗ₜ[O] x (g * h) =
      (1 : (O' : Type)) ⊗ₜ[O] x g + (baseChangeLattice (p := ℓ) O' L).ρ g ((1 : (O' : Type)) ⊗ₜ[O] x h)
    rw [crysCocycles_isCocycle hx g h, TensorProduct.tmul_add, baseChangeLattice_rho_tmul]
  have hdiag_cont : Continuous (fun g : Γ =>
      zmodPowToUnits (baseChangePairingOfRetraction (p := ℓ) O' r P).exponent
        ((baseChangePairingOfRetraction (p := ℓ) O' r P).modPairing
          (baseChangeCocycle (p := ℓ) O' y g)
          (baseChangeCocycle (p := ℓ) O' x g))) := by
    have hfun : (fun g : Γ =>
        zmodPowToUnits (baseChangePairingOfRetraction (p := ℓ) O' r P).exponent
          ((baseChangePairingOfRetraction (p := ℓ) O' r P).modPairing
            (baseChangeCocycle (p := ℓ) O' y g)
            (baseChangeCocycle (p := ℓ) O' x g))) =
        (fun g : Γ => zmodPowToUnits P.exponent (P.modPairing (y g) (x g))) := by
      funext g
      change zmodPowToUnits P.exponent
        ((baseChangePairingOfRetraction (p := ℓ) O' r P).modPairing
          ((1 : (O' : Type)) ⊗ₜ[O] y g) ((1 : (O' : Type)) ⊗ₜ[O] x g)) = _
      rw [baseChangePairingOfRetraction_modPairing (p := ℓ) r hr1 P]
    rw [hfun]
    exact crysCocycles_modPairing_diag_continuous (p := ℓ) h_open hY_pc hL_pc P hy hx
  have hcup' : (baseChangePairingOfRetraction (p := ℓ) O' r P).IsCupCoboundary
      (baseChangeCocycle (p := ℓ) O' y) (baseChangeCocycle (p := ℓ) O' x) :=
    isCupCoboundary_of_generalUnramTwistedFLRealization (p := ℓ) h_open.continuous
      (baseChangePairingOfRetraction (p := ℓ) O' r P)
      hy'_cocycle hx'_cocycle hdiag_cont hperf ι hfix χ_tw R_fl
  exact isCupCoboundary_descent_of_retraction (p := ℓ) r hr1 P y x hcup'

open scoped Classical in
/-- **General-`O` Cup-Vanishing Theorem (`dualDefect_eq_zero_of_flRealization_generalO`):**
Proves `dualDefect (InClass ⊤ ⊥ U) L = 0` for arbitrary `O : CoeffRing ℓ`, arbitrary finite
rank `d ≥ 1`, and arbitrary unramified residue degree `f ≥ 1`, reducing cup-vanishing solely
to `HasGeneralUnramTwistedFLRealization` (with no `hloc_W`, no `ZMod`-only restriction,
and no untwisted weight-range restriction). -/
theorem dualDefect_eq_zero_of_flRealization_generalO {ℓ : ℕ} [ThePrime ℓ] [Γ : GroupOverGp ℓ]
    [TopologicalSpace Γ] {O : CoeffRing ℓ} {L : GalLattice O Γ}
    {Q m h μ G b δ η W : ℕ}
    {th : (O →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) → Prop} {ε : (O →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) → ℤˣ}
    {U U' : (O →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) → Finset ℤ}
    (h_sizes : ShadowCrystallineSizes Q m h G b δ η W)
    (_h_seven : 7 ≤ ℓ)
    (h_open : Topology.IsOpenEmbedding Γ.overGp.toGp)
    (hL : InClass ⊤ ⊥ U' L)
    (_hU : ∀ g : O →ₐ[ℤ_[ℓ]] ℂ_[ℓ], ShadowFitsWindows η (-ε g) ((if th g then b else G) + δ) W (U g))
    (_hU' : ∀ g : O →ₐ[ℤ_[ℓ]] ℂ_[ℓ], ShadowFitsWindows η (ε g) ((if th g then b else G) + δ) W (U' g))
    (_h_jumps : ShadowHasFewLowJumps L h μ η U U' ∨ ∀ g : O →ₐ[ℤ_[ℓ]] ℂ_[ℓ], U' g ⊆ Finset.Icc (-η : ℤ) 0)
    (h_loss : 2 * b < ℓ)
    (h_fl : b + δ + W + 2 * η + 1 ≤ ℓ - 2 →
      ∀ (Y : GalLattice O Γ) (P : Pairing Y L),
        InClass ⊤ ⊥ U Y →
        ∀ y ∈ crysCocycles Y.ρ, ∀ x ∈ crysCocycles L.ρ,
          HasGeneralUnramTwistedFLRealization P y x) :
    dualDefect (InClass ⊤ ⊥ U) L = 0 := by
  have hspread : b + δ + W + 2 * η + 1 ≤ ℓ - 2 :=
    shadow_weight_spread_le_sub_two h_sizes h_loss
  rw [dualDefect_eq_zero_iff]
  intro x hx Y P hY y hy
  exact isCupCoboundary_of_generalO_fl h_open hY.isPotentiallyCrystalline
    hL.isPotentiallyCrystalline P hy hx (h_fl hspread Y P hY y hy x hx)

end GeneralUnramCupVanishing

/-! ============================================================================================
## Section 5: Example over General `O : CoeffRing ℓ`
============================================================================================ -/

section ConcreteRegression

/-- **Example over General `O : CoeffRing ℓ`:**
For any odd prime `ℓ > 2`, any `O : CoeffRing ℓ`, and any `Γ` with `IsOpenEmbedding toGp`:
1. Constructs nontrivial rank-1 lattices `Y = O(1)` (`actionRep O O χ`) and `L = O` (trivial)
   with a nonzero pairing `P : Pairing Y L` (`P.exponent = 1`, `P.modPairing 1 1 ≠ 0` when
   `P.toZp 1 = 1`),
2. Shows that `twistPairing P χ_tw` has the same nonzero `modPairing` for an arbitrary
   nontrivial twist character `χ_tw : Γ →* Oˣ`,
3. Shows local constancy on the nontrivial `FLModule.rankOneUnit` over
   `(ZMod ℓ, id)` via `TcrisHom.isLocallyConstant_acrisModZMod`, and
4. Applies `isCupCoboundary_of_generalO_fl` / `UpperTriangular3StepRep` to a nontrivial
   coboundary pair `(y, x)` over `O`. -/
theorem regression_generalO_twisted_pairing_and_local_constancy
    {ℓ : ℕ} [hp : ThePrime ℓ] (hℓ2 : 2 < ℓ)
    {Γ : Type} [Group Γ] [OverGp Γ ℓ] [TopologicalSpace Γ]
    (h_open : Topology.IsOpenEmbedding (toGp : Γ → Gp ℓ))
    (O : CoeffRing ℓ) (toZp : (O : Type) →ₗ[ℤ_[ℓ]] ℤ_[ℓ]) (htoZp1 : toZp 1 = 1)
    (χ_tw : Γ →* (O : Type)ˣ) :
    let Y : GalLattice O Γ := GalLattice.mk O (actionRep O O χ)
    let L : GalLattice O Γ := GalLattice.mk O (Representation.trivial O Γ O)
    ∃ (P : Pairing Y L),
      P.exponent = 1 ∧
      P.modPairing (1 : Y.Carrier) (1 : L.Carrier) ≠ 0 ∧
      (twistPairing P χ_tw).modPairing (1 : Y.Carrier) (1 : L.Carrier) =
        P.modPairing (1 : Y.Carrier) (1 : L.Carrier) ∧
      (∀ (y₀ : Y.Carrier) (l₀ : L.Carrier),
        let y : Γ → Y.Carrier := fun g => Y.ρ g y₀ - y₀
        let x : Γ → L.Carrier := fun g => L.ρ g l₀ - l₀
        P.IsCupCoboundary y x) ∧
      (∀ (f : TcrisHom
          (FLModule.rankOneUnit (ZMod (ℓ ^ 1)) (RingHom.id (ZMod (ℓ ^ 1))) ℓ 1 (by omega) (-1))
          ((AcrisModPeriodTargetZMod (p := ℓ) 1).compGroupHom toGp)),
        IsLocallyConstant (fun g : Γ =>
          TcrisHom.rep _ ((AcrisModPeriodTargetZMod (p := ℓ) 1).compGroupHom toGp) g f)) := by
  let _ : IsTopologicalGroup Γ := isTopologicalGroup_of_openEmb h_open
  let Y : GalLattice O Γ := GalLattice.mk O (actionRep O O χ)
  let L : GalLattice O Γ := GalLattice.mk O (Representation.trivial O Γ O)
  let mulForm : (Y.tensor L).tateDual.Carrier :=
    TensorProduct.lift
      { toFun := fun a => LinearMap.mulLeft O a
        map_add' := fun a b => LinearMap.ext fun c => add_mul a b c
        map_smul' := fun r a => LinearMap.ext fun c => mul_assoc r a c }
  have hmul_inv : ∀ g : Γ, (Y.tensor L).tateDual.ρ g mulForm = mulForm := by
    intro g
    apply TensorProduct.ext'
    intro a b
    change (actionRep O O χ g) (mulForm ((Y.tensor L).ρ g⁻¹ (a ⊗ₜ[O] b))) = a * b
    change (χ g : ℤ_[ℓ]) • (((χ g⁻¹ : ℤ_[ℓ]) • a) * b) = a * b
    rw [smul_mul_assoc, smul_smul, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one,
      Units.val_one, one_smul]
  let P : Pairing Y L :=
    { exponent := 1
      integralForm := mulForm
      toZp := toZp
      cocycle := ⟨0, Submodule.zero_mem _⟩
      pow_smul_cocycle := fun g => by
        rw [hmul_inv g, sub_self]
        exact smul_zero _ }
  refine ⟨P, rfl, ?_, rfl, ?_, ?_⟩
  · -- `P.modPairing 1 1 ≠ 0` because `P.toZp (1 * 1) = 1 ∉ (ℓ : ℤ_[ℓ])`.
    intro h0
    have hmem : (1 : ℤ_[ℓ]) ∈ Ideal.span {(ℓ : ℤ_[ℓ]) ^ 1} := by
      have h1 : P.modPairing (1 : Y.Carrier) (1 : L.Carrier) =
          Submodule.mkQ (Ideal.span {(ℓ : ℤ_[ℓ]) ^ 1}) (1 : ℤ_[ℓ]) := by
        change Submodule.mkQ (Ideal.span {(ℓ : ℤ_[ℓ]) ^ 1}) (toZp ((1 : (O : Type)) * (1 : (O : Type)))) = _
        rw [mul_one, htoZp1]
      rw [h1] at h0
      exact (Submodule.Quotient.mk_eq_zero _).mp h0
    rw [pow_one, Ideal.mem_span_singleton] at hmem
    have hunit : IsUnit (ℓ : ℤ_[ℓ]) := isUnit_of_dvd_one hmem
    have hnorm : ‖(ℓ : ℤ_[ℓ])‖ = 1 := PadicInt.isUnit_iff.mp hunit
    have hnorm_p : ‖(ℓ : ℤ_[ℓ])‖ = (ℓ : ℝ)⁻¹ := by
      change ‖(ℓ : ℚ_[ℓ])‖ = (ℓ : ℝ)⁻¹
      have : Fact ℓ.Prime := ⟨hp.out⟩
      exact Padic.norm_p
    rw [hnorm_p] at hnorm
    have hℓ1 : (1 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hp.out.one_lt
    have hinv_lt : (ℓ : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hℓ1
    linarith
  · -- Coboundary cup-vanishing via `ExplicitCochainVerification.isCupCoboundary_iff_of_coboundary_equiv`.
    intro y₀ l₀
    have htriv : P.IsCupCoboundary (fun _ : Γ => (0 : Y.Carrier)) (fun _ : Γ => (0 : L.Carrier)) := by
      refine ⟨fun _ => 0, continuous_const, fun g h => ?_⟩
      simp [P]
    have hη_cont : Continuous (fun g : Γ =>
        zmodPowToUnits P.exponent
          (P.modPairing y₀ (L.ρ g l₀ - l₀) - P.modPairing (0 : Y.Carrier) (L.ρ g l₀))) := by
      have h0 : (fun g : Γ =>
          zmodPowToUnits P.exponent
            (P.modPairing y₀ (L.ρ g l₀ - l₀) - P.modPairing (0 : Y.Carrier) (L.ρ g l₀))) =
          fun _ => 0 := by
        funext g
        change zmodPowToUnits P.exponent (P.modPairing y₀ (l₀ - l₀) - P.modPairing 0 l₀) = 0
        simp
      rw [h0]
      exact continuous_const
    exact (isCupCoboundary_iff_of_coboundary_equiv P y₀ l₀
      (fun _ _ => by simp) (fun _ _ => by simp)
      (fun g => by change Y.ρ g y₀ - y₀ = 0 + (Y.ρ g y₀ - y₀); rw [zero_add])
      (fun g => by change L.ρ g l₀ - l₀ = 0 + (L.ρ g l₀ - l₀); rw [zero_add]) hη_cont).mp htriv
  · -- Local constancy on nontrivial `FLModule.rankOneUnit` over `ZMod ℓ`.
    intro f
    exact TcrisHom.isLocallyConstant_acrisModZMod toGp h_open.continuous 1 _ f

end ConcreteRegression

end New.Congruences.FontaineLaffaille
