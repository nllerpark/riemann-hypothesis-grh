/-
Copyright (c) 2026 Park Junhu.
SPDX-License-Identifier: Apache-2.0
-/
import New.Congruences.FontaineLaffaille.CyclicTameExt

/-!
# Ratios of leading coefficients in the tilt

The divided Frobenius and the Galois action of `A_cris / p` are read on the constant
coefficients of presentations `ofAinf (ξ ^ r * B) + y`, which live in the tilt and are well
defined modulo `ξ₀ ^ p`. This file studies the ratio of two such coefficients that carry one
common Galois character.

* `IsDivFrobUnit u` says that the unit `u` of the tilt computes the divided Frobenius on
  constant coefficients; `IsDivFrobUnit.exists_unit_smul` is its Galois equivariance,
  `g • u ≡ u * γ ^ p` modulo `ξ₀ ^ p` where `g • ξ₀ = γ * ξ₀`.
* `tiltNorm_smul_frobLift_sub_le`: the Frobenius lift `u ^ r * B ^ p` of an eigenvector known
  modulo `ξ₀ ^ p` is an eigenvector with a much smaller relative error.
* `false_of_tiltNorm_eq_pow_of_smul_sub_le`: no element of the tilt of norm `‖p‖ ^ a`,
  `0 < a ≤ p - 2`, is invariant modulo `ξ₀ ^ p` under the Galois group of a finite unramified
  extension.
* `AcrisMod.false_of_leadingNormEq_of_pred_same_character`: the tame same-character obstruction
  at a node of unequal weights, with the common character given one node earlier. It needs no
  bound on the weights beyond `p - 2`.
* `tiltNorm_ratio_pow_le_of_dvd`, `tiltNorm_frobenius_relation_lt_one`,
  `tiltNorm_smul_ratio_sub_lt_one` and `exists_residue_eq_of_pow_card_eq` treat a node of equal
  weights: the ratio of the two leading coefficients is integral, satisfies the Frobenius
  relation and is Galois invariant modulo the maximal ideal, and its residue lies in the finite
  residue field as soon as a Frobenius lift fixes it.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000

namespace New.Congruences.FontaineLaffaille

open New New.Period New.Variety Ideal Submodule Module Nat Polynomial

variable {p : ℕ} [hp : ThePrime p]

local notation "ξ₀" => WittVector.constantCoeff (xi (p := p))

local notation "ϖ" => ‖(p : ℂ_[p])‖

/-! ### Complements on the norm of the tilt -/

private lemma norm_p_Cp_eq_inv_tr : ϖ = (p : ℝ)⁻¹ := by
  have : Fact p.Prime := ⟨hp.out⟩
  have h1 : ‖(p : ℚ_[p])‖ = ‖(p : ℂ_[p])‖ := by
    simpa using (norm_algebraMap' ℂ_[p] (p : ℚ_[p])).symm
  rw [← h1, Padic.norm_p]

private lemma norm_p_Cp_pos_tr : 0 < ϖ := by
  rw [norm_p_Cp_eq_inv_tr]
  exact inv_pos.mpr (Nat.cast_pos.mpr hp.out.pos)

private lemma norm_p_Cp_lt_one_tr : ϖ < 1 := by
  rw [norm_p_Cp_eq_inv_tr]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)

/-- The norm of `p` in `ℂ_p` is positive. -/
lemma norm_p_Cp_pos_tilt : 0 < ϖ := norm_p_Cp_pos_tr

private lemma untilt_smul_oflat_tr (g : Gp p) (x : OFlat (p := p)) :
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

/-- The norm of the tilt is Galois invariant. -/
lemma tiltNorm_smul (g : Gp p) (x : OFlat (p := p)) : tiltNorm (g • x) = tiltNorm x := by
  unfold tiltNorm
  rw [untilt_smul_oflat_tr]
  exact norm_smul_Cp g _

lemma tiltNorm_xi_pow (n : ℕ) : tiltNorm (ξ₀ ^ n) = ϖ ^ n := by
  rw [tiltNorm_pow, tiltNorm_xi]

lemma tiltNorm_le_pow_iff_dvd {y : OFlat (p := p)} {n : ℕ} :
    tiltNorm y ≤ ϖ ^ n ↔ ξ₀ ^ n ∣ y := by
  rw [← tiltNorm_xi_pow]
  exact tiltNorm_le_iff_dvd

lemma tiltNorm_sub_comm (x y : OFlat (p := p)) : tiltNorm (x - y) = tiltNorm (y - x) := by
  rw [← tiltNorm_neg, neg_sub]

lemma tiltNorm_sub_le_max (x y : OFlat (p := p)) :
    tiltNorm (x - y) ≤ max (tiltNorm x) (tiltNorm y) := by
  have h := tiltNorm_add_le_max x (-y)
  rwa [tiltNorm_neg, ← sub_eq_add_neg] at h

lemma residue_eq_zero_of_tiltNorm_lt_one {x : OFlat (p := p)} (h : tiltNorm x < 1) :
    IsLocalRing.residue (OFlat (p := p)) x = 0 := by
  rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  rw [tiltNorm_of_isUnit hu] at h
  exact lt_irrefl _ h

private lemma norm_p_pow_lt_mul_tr {m : ℕ} (hm : m < p - 1) {ν : ℝ} (hν : ϖ < ν) :
    ϖ ^ p < ϖ ^ m * ν := by
  have hπ_pos := norm_p_Cp_pos_tr (p := p)
  have hπ_lt := norm_p_Cp_lt_one_tr (p := p)
  calc ϖ ^ p ≤ ϖ ^ (m + 1) := pow_le_pow_of_le_one hπ_pos.le hπ_lt.le (by omega)
    _ = ϖ ^ m * ϖ := pow_succ _ _
    _ < ϖ ^ m * ν := mul_lt_mul_of_pos_left hν (pow_pos hπ_pos _)

/-! ### The unit of the divided Frobenius -/

/-- A unit `u` of the tilt computes the divided Frobenius of `A_cris / p` on constant
coefficients: whenever the divided Frobenius of weight `r < p - 1` maps the class of
`ofAinf (ξ ^ r * B) + y` to the class of `ofAinf W + z`, with `y` and `z` in the `p`-th divided
power step, one has `u ^ r * B₀ ^ p ≡ W₀` modulo `ξ₀ ^ p`. -/
def IsDivFrobUnit (u : OFlat (p := p)) : Prop :=
  IsUnit u ∧
    ∀ (r : ℕ) (hr : r < p - 1) (B W : Ainf (p := p)) (y z : Acris (p := p))
      (_hy : y ∈ Acris.pdFil (p := p) p) (_hz : z ∈ Acris.pdFil (p := p) p)
      (hη : AcrisMod.mk (p := p) 1 (Acris.ofAinf (xi (p := p) ^ r * B) + y) ∈
        AcrisMod.fil (p := p) 1 r),
      AcrisMod.divFrob (p := p) 1 r (Nat.le_of_lt hr) ⟨_, hη⟩ =
          AcrisMod.mk 1 (Acris.ofAinf W + z) →
      ξ₀ ^ p ∣ u ^ r * (WittVector.constantCoeff B) ^ p - WittVector.constantCoeff W

lemma exists_isDivFrobUnit : ∃ u : OFlat (p := p), IsDivFrobUnit u :=
  exists_unit_constantCoeff_divFrob_congr

private lemma constantCoeff_teichmuller_tr (x : OFlat (p := p)) :
    haveI : Fact p.Prime := ⟨hp.out⟩
    WittVector.constantCoeff (WittVector.teichmuller p x) = x := by
  have : Fact p.Prime := ⟨hp.out⟩
  rw [WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero]

private lemma teich_mul_mk_tr (q : OFlat (p := p)) (a : Ainf (p := p)) (y : Acris (p := p)) :
    haveI : Fact p.Prime := ⟨hp.out⟩
    AcrisMod.teich q * AcrisMod.mk 1 (Acris.ofAinf a + y) =
      AcrisMod.mk 1 (Acris.ofAinf (WittVector.teichmuller p q * a) +
        Acris.ofAinf (WittVector.teichmuller p q) * y) := by
  have : Fact p.Prime := ⟨hp.out⟩
  unfold AcrisMod.teich
  rw [← map_mul, map_mul Acris.ofAinf, mul_add]

/-- A divided Frobenius relation with Teichmüller coefficients, read in the tilt. -/
lemma IsDivFrobUnit.dvd_of_divFrob_eq {u : OFlat (p := p)} (hu : IsDivFrobUnit u)
    {r r' s' : ℕ} (hr : r < p - 1) {η η' t' : AcrisMod (p := p) 1}
    (hη : η ∈ AcrisMod.fil (p := p) 1 r)
    {B B' b' : Ainf (p := p)} {y y' yt' : Acris (p := p)}
    (hy : y ∈ Acris.pdFil (p := p) p) (hy' : y' ∈ Acris.pdFil (p := p) p)
    (hyt' : yt' ∈ Acris.pdFil (p := p) p)
    (e : η = AcrisMod.mk 1 (Acris.ofAinf (xi (p := p) ^ r * B) + y))
    (e' : η' = AcrisMod.mk 1 (Acris.ofAinf (xi (p := p) ^ r' * B') + y'))
    (et' : t' = AcrisMod.mk 1 (Acris.ofAinf (xi (p := p) ^ s' * b') + yt'))
    {q c : OFlat (p := p)}
    (hdiv : AcrisMod.divFrob (p := p) 1 r (Nat.le_of_lt hr) ⟨η, hη⟩ =
      AcrisMod.teich q * η' + AcrisMod.teich c * t') :
    ξ₀ ^ p ∣ u ^ r * (WittVector.constantCoeff B) ^ p -
      (q * (ξ₀ ^ r' * WittVector.constantCoeff B') +
        c * (ξ₀ ^ s' * WittVector.constantCoeff b')) := by
  have : Fact p.Prime := ⟨hp.out⟩
  subst e e' et'
  have hW : AcrisMod.teich q * AcrisMod.mk 1 (Acris.ofAinf (xi (p := p) ^ r' * B') + y') +
      AcrisMod.teich c * AcrisMod.mk 1 (Acris.ofAinf (xi (p := p) ^ s' * b') + yt') =
      AcrisMod.mk 1 (Acris.ofAinf (WittVector.teichmuller p q * (xi (p := p) ^ r' * B') +
          WittVector.teichmuller p c * (xi (p := p) ^ s' * b')) +
        (Acris.ofAinf (WittVector.teichmuller p q) * y' +
          Acris.ofAinf (WittVector.teichmuller p c) * yt')) := by
    rw [teich_mul_mk_tr, teich_mul_mk_tr, ← map_add]
    congr 1
    rw [map_add]; ring
  have h1 := hu.2 r hr B _ y _ hy
    (Submodule.add_mem _ (Ideal.mul_mem_left _ _ hy') (Ideal.mul_mem_left _ _ hyt')) hη
    (hdiv.trans hW)
  simp only [map_add, map_mul, map_pow, constantCoeff_teichmuller_tr] at h1
  exact h1

/-- A divided Frobenius relation with one Teichmüller coefficient, read in the tilt. -/
lemma IsDivFrobUnit.dvd_of_divFrob_eq_mul {u : OFlat (p := p)} (hu : IsDivFrobUnit u)
    {r s' : ℕ} (hr : r < p - 1) {η t' : AcrisMod (p := p) 1}
    (hη : η ∈ AcrisMod.fil (p := p) 1 r)
    {B b' : Ainf (p := p)} {y yt' : Acris (p := p)}
    (hy : y ∈ Acris.pdFil (p := p) p) (hyt' : yt' ∈ Acris.pdFil (p := p) p)
    (e : η = AcrisMod.mk 1 (Acris.ofAinf (xi (p := p) ^ r * B) + y))
    (et' : t' = AcrisMod.mk 1 (Acris.ofAinf (xi (p := p) ^ s' * b') + yt'))
    {q' : OFlat (p := p)}
    (hdiv : AcrisMod.divFrob (p := p) 1 r (Nat.le_of_lt hr) ⟨η, hη⟩ = AcrisMod.teich q' * t') :
    ξ₀ ^ p ∣ u ^ r * (WittVector.constantCoeff B) ^ p -
      q' * (ξ₀ ^ s' * WittVector.constantCoeff b') := by
  have h := hu.dvd_of_divFrob_eq hr hη hy hyt' hyt' e et' et' (q := 0) (c := q')
    (by rw [AcrisMod.teich_zero, zero_mul, zero_add]; exact hdiv)
  rwa [zero_mul, zero_add] at h

/-- The Galois action on a presentation. -/
lemma AcrisMod.galAct_mk_ofAinf_add (g : Gp p) (a : Ainf (p := p)) (y : Acris (p := p)) :
    AcrisMod.galAct (p := p) 1 g (AcrisMod.mk 1 (Acris.ofAinf a + y)) =
      AcrisMod.mk 1 (Acris.ofAinf (g • a) + Acris.galAct g y) := by
  rw [AcrisMod.galAct_mk]
  congr 1
  have hga : Acris.galAct g (Acris.ofAinf a) = Acris.ofAinf (g • a) :=
    Acris.act_ofAinf (1, g) a
  rw [← hga]
  exact (Acris.galAct (p := p) g).map_add' _ _

/-- A Teichmüller eigen-relation in `A_cris / p`, read in the tilt. -/
lemma dvd_smul_sub_mul_of_galAct_eq_teich_mul (g : Gp p) (ω : OFlat (p := p))
    {η : AcrisMod (p := p) 1} {a : Ainf (p := p)} {y : Acris (p := p)}
    (hy : y ∈ Acris.pdFil (p := p) p) (e : η = AcrisMod.mk 1 (Acris.ofAinf a + y))
    (h : AcrisMod.galAct (p := p) 1 g η = AcrisMod.teich ω * η) :
    ξ₀ ^ p ∣ g • WittVector.constantCoeff a - ω * WittVector.constantCoeff a := by
  have : Fact p.Prime := ⟨hp.out⟩
  subst e
  rw [AcrisMod.galAct_mk_ofAinf_add, teich_mul_mk_tr] at h
  have hdvd := acrisMod_constantCoeff_sub_of_mk_eq (Acris.galAct_mem_pdFil g p hy)
    (Ideal.mul_mem_left _ _ hy) h
  have hcc : WittVector.constantCoeff (g • a) = g • WittVector.constantCoeff a := rfl
  rwa [hcc, map_mul, constantCoeff_teichmuller_tr] at hdvd

/-- **Galois equivariance of the unit of the divided Frobenius.** For every Galois element `g`
there is a unit `γ` of the tilt with `g • ξ₀ = γ * ξ₀` and `g • u ≡ u * γ ^ p` modulo
`ξ₀ ^ p`. -/
theorem IsDivFrobUnit.exists_unit_smul (hp3 : 3 ≤ p) {u : OFlat (p := p)} (hu : IsDivFrobUnit u)
    (g : Gp p) :
    ∃ γ : OFlat (p := p), IsUnit γ ∧ g • ξ₀ = γ * ξ₀ ∧ ξ₀ ^ p ∣ g • u - u * γ ^ p := by
  have : Fact p.Prime := ⟨hp.out⟩
  obtain ⟨uA, hxi, -⟩ := exists_unit_ainf_smul_xi (p := p) g
  have hγ : g • ξ₀ = WittVector.constantCoeff uA.val * ξ₀ := by
    have h := congrArg WittVector.constantCoeff hxi
    rw [map_mul] at h
    exact h
  refine ⟨WittVector.constantCoeff uA.val, uA.isUnit.map _, hγ, ?_⟩
  have hr1 : 1 < p - 1 := by omega
  have hη : AcrisMod.mk (p := p) 1 (Acris.ofAinf (xi (p := p) ^ 1 * 1) + 0) ∈
      AcrisMod.fil (p := p) 1 1 :=
    Ideal.mem_map_of_mem _ (Submodule.add_mem _ (ofAinf_xi_pow_mul_mem_pdFil 1 1)
      (Submodule.zero_mem _))
  have hη' : AcrisMod.mk (p := p) 1 (Acris.ofAinf (xi (p := p) ^ 1 * uA.val) + 0) ∈
      AcrisMod.fil (p := p) 1 1 :=
    Ideal.mem_map_of_mem _ (Submodule.add_mem _ (ofAinf_xi_pow_mul_mem_pdFil 1 _)
      (Submodule.zero_mem _))
  obtain ⟨W, z, hz, hW⟩ := AcrisMod.exists_presentation_of_mem_fil (r := 0) (by omega)
    (η := AcrisMod.divFrob (p := p) 1 1 (Nat.le_of_lt hr1) ⟨_, hη⟩)
    (by rw [AcrisMod.fil_zero]; trivial)
  have h1 := hu.2 1 hr1 1 (xi (p := p) ^ 0 * W) 0 z (Submodule.zero_mem _) hz hη hW
  have hgη : AcrisMod.galAct (p := p) 1 g
      (AcrisMod.mk 1 (Acris.ofAinf (xi (p := p) ^ 1 * 1) + 0)) =
      AcrisMod.mk 1 (Acris.ofAinf (xi (p := p) ^ 1 * uA.val) + 0) := by
    rw [AcrisMod.galAct_mk_ofAinf_add, map_zero]
    have hsm : g • (xi (p := p) ^ 1 * 1) = xi (p := p) ^ 1 * uA.val := by
      rw [smul_mul', smul_pow', hxi, smul_one]; ring
    rw [hsm]
  have key : ∀ (x x' : AcrisMod (p := p) 1) (hx : x ∈ AcrisMod.fil (p := p) 1 1)
      (hx' : x' ∈ AcrisMod.fil (p := p) 1 1), x = x' →
      AcrisMod.divFrob (p := p) 1 1 (Nat.le_of_lt hr1) ⟨x, hx⟩ =
        AcrisMod.divFrob (p := p) 1 1 (Nat.le_of_lt hr1) ⟨x', hx'⟩ := by
    intro x x' hx hx' e
    subst e
    rfl
  have hdiv' : AcrisMod.divFrob (p := p) 1 1 (Nat.le_of_lt hr1) ⟨_, hη'⟩ =
      AcrisMod.mk 1 (Acris.ofAinf (g • (xi (p := p) ^ 0 * W)) + Acris.galAct g z) := by
    have h2 := congrArg (AcrisMod.galAct (p := p) 1 g) hW
    rw [AcrisMod.galAct_divFrob] at h2
    exact (key _ _ _ _ hgη.symm).trans
      (h2.trans (AcrisMod.galAct_mk_ofAinf_add g (xi (p := p) ^ 0 * W) z))
  have h2 := hu.2 1 hr1 uA.val (g • (xi (p := p) ^ 0 * W)) 0 (Acris.galAct g z)
    (Submodule.zero_mem _) (Acris.galAct_mem_pdFil g p hz) hη' hdiv'
  obtain ⟨w, hw⟩ : ∃ w : OFlat (p := p), w = WittVector.constantCoeff (xi (p := p) ^ 0 * W) :=
    ⟨_, rfl⟩
  have hcc : WittVector.constantCoeff (g • (xi (p := p) ^ 0 * W)) = g • w := by rw [hw]; rfl
  rw [hcc, pow_one] at h2
  rw [← hw, pow_one, map_one, one_pow, mul_one] at h1
  have h3 : ξ₀ ^ p ∣ g • u - g • w := by
    obtain ⟨e, he⟩ := h1
    refine ⟨WittVector.constantCoeff uA.val ^ p * g • e, ?_⟩
    rw [← smul_sub, he, smul_mul', smul_pow', hγ]
    ring
  have hfin : g • u - u * WittVector.constantCoeff uA.val ^ p =
      (g • u - g • w) - (u * WittVector.constantCoeff uA.val ^ p - g • w) := by ring
  rw [hfin]
  exact dvd_sub h3 h2

/-! ### Frobenius lifts of eigenvectors -/

/-- **Frobenius lifts are eigenvectors to higher precision.** Suppose `g • ξ₀ = γ * ξ₀`,
`g • u ≡ u * γ ^ p` and `g • X ≡ ω * X` modulo `ξ₀ ^ p`, where `X = ξ₀ ^ r * B`. Then the
Frobenius lift `u ^ r * B ^ p` is multiplied by `ω ^ p`, up to an error of norm at most
`max (‖p‖ ^ p * ‖B‖ ^ p) (‖p‖ ^ (p * (p - r)))`. -/
theorem tiltNorm_smul_frobLift_sub_le {g : Gp p} {u γ ω B : OFlat (p := p)} {r : ℕ}
    (hr : r ≤ p) (hγ : g • ξ₀ = γ * ξ₀) (hu : IsUnit u)
    (hgu : ξ₀ ^ p ∣ g • u - u * γ ^ p)
    (hX : ξ₀ ^ p ∣ g • (ξ₀ ^ r * B) - ω * (ξ₀ ^ r * B)) :
    tiltNorm (g • (u ^ r * B ^ p) - ω ^ p * (u ^ r * B ^ p)) ≤
      max (ϖ ^ p * tiltNorm B ^ p) (ϖ ^ (p * (p - r))) := by
  have : Fact p.Prime := ⟨hp.out⟩
  have hπ_pos := norm_p_Cp_pos_tr (p := p)
  have h1 : tiltNorm (γ ^ r * g • B - ω * B) ≤ ϖ ^ (p - r) := by
    have h := tiltNorm_le_pow_iff_dvd.mpr hX
    have e : g • (ξ₀ ^ r * B) - ω * (ξ₀ ^ r * B) = ξ₀ ^ r * (γ ^ r * g • B - ω * B) := by
      rw [smul_mul', smul_pow', hγ]; ring
    rw [e, tiltNorm_mul, tiltNorm_xi_pow] at h
    have hpow : ϖ ^ p = ϖ ^ r * ϖ ^ (p - r) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow] at h
    exact le_of_mul_le_mul_left h (pow_pos hπ_pos r)
  have h2 : tiltNorm ((γ ^ r * g • B) ^ p - (ω * B) ^ p) ≤ ϖ ^ (p * (p - r)) := by
    rw [← sub_pow_char, tiltNorm_pow, pow_mul']
    exact pow_le_pow_left₀ (tiltNorm_nonneg _) h1 p
  have h3 : tiltNorm ((g • u) ^ r - (u * γ ^ p) ^ r) ≤ ϖ ^ p :=
    tiltNorm_le_pow_iff_dvd.mpr (dvd_trans hgu (sub_dvd_pow_sub_pow _ _ r))
  have e : g • (u ^ r * B ^ p) - ω ^ p * (u ^ r * B ^ p) =
      ((g • u) ^ r - (u * γ ^ p) ^ r) * (g • B) ^ p +
        u ^ r * ((γ ^ r * g • B) ^ p - (ω * B) ^ p) := by
    rw [smul_mul', smul_pow', smul_pow']; ring
  rw [e]
  refine (tiltNorm_add_le_max _ _).trans (max_le_max ?_ ?_)
  · rw [tiltNorm_mul, tiltNorm_pow, tiltNorm_smul]
    exact mul_le_mul_of_nonneg_right h3 (pow_nonneg (tiltNorm_nonneg _) _)
  · rw [tiltNorm_mul, tiltNorm_pow, tiltNorm_of_isUnit hu, one_pow, one_mul]
    exact h2

/-- If `D = R * x` and `g` multiplies `D` and `x` by one unit `ω` up to errors of norm at most
`δ * ‖x‖`, then `g` fixes `R` up to an error of norm at most `δ`. -/
lemma tiltNorm_smul_sub_le_of_mul_eq {g : Gp p} {R x D ω : OFlat (p := p)} (hω : IsUnit ω)
    (hRx : D = R * x) {δ : ℝ}
    (hD : tiltNorm (g • D - ω * D) ≤ δ * tiltNorm x)
    (hx : tiltNorm (g • x - ω * x) ≤ δ * tiltNorm x) (hx0 : 0 < tiltNorm x) :
    tiltNorm (g • R - R) ≤ δ := by
  have e : ω * x * (g • R - R) = (g • D - ω * D) - g • R * (g • x - ω * x) := by
    rw [hRx, smul_mul']; ring
  have h1 : tiltNorm (ω * x * (g • R - R)) ≤ δ * tiltNorm x := by
    rw [e]
    refine (tiltNorm_sub_le_max _ _).trans (max_le hD ?_)
    rw [tiltNorm_mul]
    calc tiltNorm (g • R) * tiltNorm (g • x - ω * x) ≤ 1 * (δ * tiltNorm x) :=
          mul_le_mul (tiltNorm_le_one _) hx (tiltNorm_nonneg _) zero_le_one
      _ = δ * tiltNorm x := one_mul _
  rw [tiltNorm_mul, tiltNorm_mul, tiltNorm_of_isUnit hω, one_mul, mul_comm] at h1
  exact le_of_mul_le_mul_right h1 hx0

/-! ### The Ax obstruction in the tilt -/

private lemma ax_const_mul_norm_p_pow_le_tr (hp5 : 5 ≤ p) :
    ((p : ℝ) ^ ((p : ℝ) / ((p : ℝ) - 1) ^ 2) * ϖ) ^ p ≤ ϖ ^ (p - 2) := by
  have hpR : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
  have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
  have hexp : (p : ℝ) / ((p : ℝ) - 1) ^ 2 * (p : ℝ) ≤ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by nlinarith)]
    nlinarith
  have h1 : (p : ℝ) ^ ((p : ℝ) / ((p : ℝ) - 1) ^ 2 * (p : ℝ)) ≤ (p : ℝ) ^ (2 : ℕ) := by
    have h := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ (p : ℝ)) hexp
    rwa [Real.rpow_two] at h
  have h2 : ((p : ℝ)⁻¹) ^ p = ((p : ℝ)⁻¹) ^ (p - 2) * ((p : ℝ)⁻¹) ^ 2 := by
    rw [← pow_add]; congr 1; omega
  have hC : ((p : ℝ) ^ ((p : ℝ) / ((p : ℝ) - 1) ^ 2)) ^ p =
      (p : ℝ) ^ ((p : ℝ) / ((p : ℝ) - 1) ^ 2 * (p : ℝ)) := by
    rw [Real.rpow_mul hp0.le, Real.rpow_natCast]
  rw [norm_p_Cp_eq_inv_tr, mul_pow, hC, h2]
  have hinv : 0 ≤ ((p : ℝ)⁻¹) ^ (p - 2) := pow_nonneg (inv_nonneg.mpr hp0.le) _
  calc (p : ℝ) ^ ((p : ℝ) / ((p : ℝ) - 1) ^ 2 * (p : ℝ)) *
        (((p : ℝ)⁻¹) ^ (p - 2) * ((p : ℝ)⁻¹) ^ 2)
      = ((p : ℝ)⁻¹) ^ (p - 2) *
          ((p : ℝ) ^ ((p : ℝ) / ((p : ℝ) - 1) ^ 2 * (p : ℝ)) * ((p : ℝ)⁻¹) ^ 2) := by ring
    _ ≤ ((p : ℝ)⁻¹) ^ (p - 2) * ((p : ℝ) ^ (2 : ℕ) * ((p : ℝ)⁻¹) ^ 2) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right h1 (pow_nonneg (inv_nonneg.mpr hp0.le) _)) hinv
    _ = ((p : ℝ)⁻¹) ^ (p - 2) := by
        have hne : (p : ℝ) ≠ 0 := hp0.ne'
        field_simp

private lemma coeff_one_smul_oflat_tr (g : Gp p) (w : OFlat (p := p)) :
    Ideal.Quotient.mk (Ideal.span {(p : OC (p := p))}) (g • w.untiltRoot 1) = (g • w).coeff 1 := by
  have : Fact p.Prime := ⟨hp.out⟩
  have hsm : g • w = tiltMap (MulSemiringAction.toRingHom (Gp p) (OC (p := p)) g) w := pow_one _
  exact ((congrArg (fun y : OFlat (p := p) => y.coeff 1) hsm).trans
    (coeff_tiltMap _ (w.mk_untiltRoot 1)).symm).symm

private lemma xi_constantCoeff_p_coeff_one_tr : (ξ₀ ^ p).coeff 1 = 0 := by
  have : Fact p.Prime := ⟨hp.out⟩
  have h1 : (ξ₀ ^ p).coeff 1 = (ξ₀).coeff 0 := by
    rw [map_pow, PreTilt.coeff_pow_p]
  rw [h1, ← OFlat.mk_untiltRoot 0, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  obtain ⟨u, hu⟩ := associated_p_xi_sub_teichmuller (p := p)
  have hth := congrArg (theta (p := p)) hu
  rw [map_mul, map_natCast, map_sub, theta_xi, zero_sub, theta_teichmuller] at hth
  refine ⟨-theta u.val, ?_⟩
  change PreTilt.untilt (WittVector.constantCoeff (xi (p := p))) = (p : OC (p := p)) * (-theta u.val)
  linear_combination hth

/-- **The Ax obstruction in the tilt.** Let `k` be a finite field and `p ≥ 5`. No element of
the tilt of norm `‖p‖ ^ a`, `0 < a ≤ p - 2`, is fixed modulo `ξ₀ ^ p` by every Galois element
fixing `ι k`. -/
theorem false_of_tiltNorm_eq_pow_of_smul_sub_le (hp5 : 5 ≤ p)
    {k : Type*} [Field k] [CharP k p] [Fintype k] (ι : k →+* OFlat (p := p))
    {R : OFlat (p := p)} {a : ℕ} (ha : 0 < a) (hap : a + 2 ≤ p)
    (hR : tiltNorm R = ϖ ^ a)
    (hgal : ∀ g : Gp p, (∀ x : k, g • ι x = ι x) → tiltNorm (g • R - R) ≤ ϖ ^ p) : False := by
  have : Fact p.Prime := ⟨hp.out⟩
  have hπ_pos := norm_p_Cp_pos_tr (p := p)
  have hπ_lt := norm_p_Cp_lt_one_tr (p := p)
  set z : ℂ_[p] := ((R.untiltRoot 1 : OC (p := p)) : ℂ_[p]) with hz_def
  have hz : ‖z‖ ^ p = ϖ ^ a := by rw [hz_def, norm_untiltRoot_one_pow, hR]
  have hnd : ¬ (p ∣ a) := fun h => by
    have := Nat.le_of_dvd ha h
    omega
  have hC_pos : 0 < (p : ℝ) ^ ((p : ℝ) / ((p : ℝ) - 1) ^ 2) :=
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr hp.out.pos) _
  have hbound : (p : ℝ) ^ ((p : ℝ) / ((p : ℝ) - 1) ^ 2) * ϖ ≤ ‖z‖ := by
    have h1 : ((p : ℝ) ^ ((p : ℝ) / ((p : ℝ) - 1) ^ 2) * ϖ) ^ p ≤ ‖z‖ ^ p := by
      refine (ax_const_mul_norm_p_pow_le_tr hp5).trans ?_
      rw [hz]
      exact pow_le_pow_of_le_one hπ_pos.le hπ_lt.le (by omega)
    exact (pow_le_pow_iff_left₀ (mul_nonneg hC_pos.le hπ_pos.le) (norm_nonneg _)
      hp.out.ne_zero).mp h1
  refine not_exists_norm_pow_eq_p_pow_of_smul_sub_le_delta_finite ι hp.out.pos hnd hπ_pos z hz
    hbound ?_
  intro g hg
  have hdvd := tiltNorm_le_pow_iff_dvd.mp (hgal g hg)
  have hcoeff_eq : (g • R).coeff 1 = R.coeff 1 := by
    rcases hdvd with ⟨q, hq⟩
    have h1 := congrArg (fun u : OFlat (p := p) => u.coeff 1) hq
    rw [map_sub, map_mul (PreTilt.coeff 1) (ξ₀ ^ p) q,
      xi_constantCoeff_p_coeff_one_tr, zero_mul] at h1
    exact sub_eq_zero.mp h1
  have hp_dvd_oc : (p : OC (p := p)) ∣ g • R.untiltRoot 1 - R.untiltRoot 1 := by
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_sub,
      coeff_one_smul_oflat_tr g R, OFlat.mk_untiltRoot 1, hcoeff_eq, sub_self]
  rcases hp_dvd_oc with ⟨q, hq⟩
  have hcast : g • z - z = (p : ℂ_[p]) * ((q : OC (p := p)) : ℂ_[p]) := by
    simpa using congrArg Subtype.val hq
  rw [hcast, norm_mul]
  calc ϖ * ‖((q : OC (p := p)) : ℂ_[p])‖ ≤ ϖ * 1 :=
        mul_le_mul_of_nonneg_left (mem_valRingCp.mp q.2) (norm_nonneg _)
    _ = ϖ := mul_one _

private lemma false_of_two_eigen_tr (hp5 : 5 ≤ p)
    {k : Type*} [Field k] [CharP k p] [Fintype k] (ι : k →+* OFlat (p := p))
    {P Q : OFlat (p := p)} {a₁ a₂ : ℕ} {ν : ℝ} (hν : 0 < ν) (ha : a₂ < a₁) (ha₁ : a₁ < p - 1)
    (hP : tiltNorm P = ϖ ^ a₁ * ν) (hQ : tiltNorm Q = ϖ ^ a₂ * ν)
    (hgal : ∀ g : Gp p, (∀ x : k, g • ι x = ι x) → ∃ ω : OFlat (p := p), IsUnit ω ∧
      tiltNorm (g • P - ω * P) ≤ ϖ ^ p * tiltNorm Q ∧
      tiltNorm (g • Q - ω * Q) ≤ ϖ ^ p * tiltNorm Q) : False := by
  have hπ_pos := norm_p_Cp_pos_tr (p := p)
  have hπ_lt := norm_p_Cp_lt_one_tr (p := p)
  have hQ0 : 0 < tiltNorm Q := by
    rw [hQ]; exact mul_pos (pow_pos hπ_pos _) hν
  have hle : tiltNorm P ≤ tiltNorm Q := by
    rw [hP, hQ]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hπ_pos.le hπ_lt.le ha.le) hν.le
  obtain ⟨R, hR⟩ := tiltNorm_le_iff_dvd.mp hle
  have hRn : tiltNorm R = ϖ ^ (a₁ - a₂) := by
    have h := congrArg tiltNorm hR
    rw [tiltNorm_mul, hP, hQ] at h
    have hsplit : ϖ ^ a₁ = ϖ ^ a₂ * ϖ ^ (a₁ - a₂) := by
      rw [← pow_add]; congr 1; omega
    rw [hsplit] at h
    have hne : ϖ ^ a₂ * ν ≠ 0 := (mul_pos (pow_pos hπ_pos _) hν).ne'
    apply mul_left_cancel₀ hne
    linear_combination -h
  refine false_of_tiltNorm_eq_pow_of_smul_sub_le hp5 ι (R := R) (a := a₁ - a₂) (by omega)
    (by omega) hRn ?_
  intro g hg
  obtain ⟨ω, hω, hgP, hgQ⟩ := hgal g hg
  exact tiltNorm_smul_sub_le_of_mul_eq hω (hR.trans (mul_comm _ _)) hgP hgQ hQ0

/-! ### The obstruction at a node of unequal weights, seen from its predecessor -/

/-- **The tame same-character obstruction in the tilt.** Let `B₁`, `b₁` be the leading
coefficients at a node of weights `r₁`, `s₁`, and `B₀`, `b₀` those at the next node, of weights
`r₀ ≠ s₀`, with `‖B₀‖ = ‖b₀‖ > ‖p‖`. Assume the Frobenius relations
`u ^ r₁ * B₁ ^ p ≡ q * ξ₀ ^ r₀ * B₀ + c * ξ₀ ^ s₀ * b₀` and
`u ^ s₁ * b₁ ^ p ≡ q' * ξ₀ ^ s₀ * b₀` modulo `ξ₀ ^ p`, where `q`, `q'` are units and
`c = κ * q'`. Then it is impossible that every Galois element fixing the finite residue field
fixes `κ` and multiplies `ξ₀ ^ r₁ * B₁` and `ξ₀ ^ s₁ * b₁` by one common unit modulo `ξ₀ ^ p`.
All weights are only assumed to be at most `p - 2`. -/
theorem false_of_pred_congr_of_same_character (hp5 : 5 ≤ p)
    {k : Type*} [Field k] [CharP k p] [Fintype k] (ι : k →+* OFlat (p := p))
    {u : OFlat (p := p)} (hu : IsDivFrobUnit u)
    {r₁ s₁ r₀ s₀ : ℕ} (hr₁ : r₁ < p - 1) (hs₁ : s₁ < p - 1) (hr₀ : r₀ < p - 1)
    (hs₀ : s₀ < p - 1) (hne : r₀ ≠ s₀)
    {B₁ b₁ B₀ b₀ q q' c κ : OFlat (p := p)} (hq : IsUnit q) (hq' : IsUnit q')
    (hκ : c = κ * q')
    (h1 : ξ₀ ^ p ∣ u ^ r₁ * B₁ ^ p - (q * (ξ₀ ^ r₀ * B₀) + c * (ξ₀ ^ s₀ * b₀)))
    (h2 : ξ₀ ^ p ∣ u ^ s₁ * b₁ ^ p - q' * (ξ₀ ^ s₀ * b₀))
    (heq : tiltNorm B₀ = tiltNorm b₀) (hgt : ϖ < tiltNorm b₀)
    (hgal : ∀ g : Gp p, (∀ x : k, g • ι x = ι x) → g • κ = κ ∧ ∃ ω : OFlat (p := p), IsUnit ω ∧
      ξ₀ ^ p ∣ g • (ξ₀ ^ r₁ * B₁) - ω * (ξ₀ ^ r₁ * B₁) ∧
      ξ₀ ^ p ∣ g • (ξ₀ ^ s₁ * b₁) - ω * (ξ₀ ^ s₁ * b₁)) : False := by
  have : Fact p.Prime := ⟨hp.out⟩
  have hπ_pos := norm_p_Cp_pos_tr (p := p)
  have hπ_lt := norm_p_Cp_lt_one_tr (p := p)
  have hν : 0 < tiltNorm b₀ := hπ_pos.trans hgt
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : OFlat (p := p), Φ = u ^ r₁ * B₁ ^ p := ⟨_, rfl⟩
  obtain ⟨F₂, hF⟩ : ∃ F₂ : OFlat (p := p), F₂ = u ^ s₁ * b₁ ^ p := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : OFlat (p := p), D = Φ - κ * F₂ := ⟨_, rfl⟩
  rw [← hΦ] at h1
  rw [← hF] at h2
  have hDc : ξ₀ ^ p ∣ D - q * (ξ₀ ^ r₀ * B₀) := by
    have e : D - q * (ξ₀ ^ r₀ * B₀) =
        (Φ - (q * (ξ₀ ^ r₀ * B₀) + c * (ξ₀ ^ s₀ * b₀))) - κ * (F₂ - q' * (ξ₀ ^ s₀ * b₀)) := by
      rw [hD, hκ]; ring
    rw [e]
    exact dvd_sub h1 (Dvd.dvd.mul_left h2 _)
  have hXn : tiltNorm (q * (ξ₀ ^ r₀ * B₀)) = ϖ ^ r₀ * tiltNorm b₀ := by
    rw [tiltNorm_mul, tiltNorm_mul, tiltNorm_xi_pow, tiltNorm_of_isUnit hq, one_mul, heq]
  have hxn : tiltNorm (q' * (ξ₀ ^ s₀ * b₀)) = ϖ ^ s₀ * tiltNorm b₀ := by
    rw [tiltNorm_mul, tiltNorm_mul, tiltNorm_xi_pow, tiltNorm_of_isUnit hq', one_mul]
  have hgt_r := norm_p_pow_lt_mul_tr hr₀ hgt
  have hgt_s := norm_p_pow_lt_mul_tr hs₀ hgt
  have hDn : tiltNorm D = ϖ ^ r₀ * tiltNorm b₀ := by
    have h := tiltNorm_eq_of_sub_lt (x := D) (y := q * (ξ₀ ^ r₀ * B₀))
      (by rw [hXn]; exact lt_of_le_of_lt (tiltNorm_le_pow_iff_dvd.mpr hDc) hgt_r)
    rw [h, hXn]
  have hFn : tiltNorm F₂ = ϖ ^ s₀ * tiltNorm b₀ := by
    have h := tiltNorm_eq_of_sub_lt (x := F₂) (y := q' * (ξ₀ ^ s₀ * b₀))
      (by rw [hxn]; exact lt_of_le_of_lt (tiltNorm_le_pow_iff_dvd.mpr h2) hgt_s)
    rw [h, hxn]
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = max (ϖ ^ r₀ * tiltNorm b₀) (ϖ ^ s₀ * tiltNorm b₀) := ⟨_, rfl⟩
  have hDM : tiltNorm D ≤ M := by rw [hDn, hM]; exact le_max_left _ _
  have hFM : tiltNorm F₂ ≤ M := by rw [hFn, hM]; exact le_max_right _ _
  have hΦM : tiltNorm Φ ≤ M := by
    have e : Φ = D + κ * F₂ := by rw [hD]; ring
    rw [e]
    refine (tiltNorm_add_le_max _ _).trans (max_le hDM ?_)
    rw [tiltNorm_mul]
    calc tiltNorm κ * tiltNorm F₂ ≤ 1 * M :=
          mul_le_mul (tiltNorm_le_one _) hFM (tiltNorm_nonneg _) zero_le_one
      _ = M := one_mul _
  have hpM : ϖ ^ p ≤ M := hgt_r.le.trans (by rw [hM]; exact le_max_left _ _)
  have hB₁ : tiltNorm B₁ ^ p = tiltNorm Φ := by
    rw [hΦ, tiltNorm_mul, tiltNorm_pow, tiltNorm_pow, tiltNorm_of_isUnit hu.1, one_pow, one_mul]
  have hb₁ : tiltNorm b₁ ^ p = tiltNorm F₂ := by
    rw [hF, tiltNorm_mul, tiltNorm_pow, tiltNorm_pow, tiltNorm_of_isUnit hu.1, one_pow, one_mul]
  have hpp : ∀ m : ℕ, m < p - 1 → ϖ ^ (p * (p - m)) ≤ ϖ ^ p * M := by
    intro m hm
    have h2p : p + p ≤ p * (p - m) := by
      have h := Nat.mul_le_mul_left p (show 2 ≤ p - m by omega)
      omega
    calc ϖ ^ (p * (p - m)) ≤ ϖ ^ (p + p) := pow_le_pow_of_le_one hπ_pos.le hπ_lt.le h2p
      _ = ϖ ^ p * ϖ ^ p := pow_add _ _ _
      _ ≤ ϖ ^ p * M := mul_le_mul_of_nonneg_left hpM (pow_nonneg hπ_pos.le _)
  have hgalD : ∀ g : Gp p, (∀ x : k, g • ι x = ι x) → ∃ ω : OFlat (p := p), IsUnit ω ∧
      tiltNorm (g • D - ω * D) ≤ ϖ ^ p * M ∧ tiltNorm (g • F₂ - ω * F₂) ≤ ϖ ^ p * M := by
    intro g hg
    obtain ⟨hgκ, ω, hω, hX, hx⟩ := hgal g hg
    obtain ⟨γ, -, hγ, hgu⟩ := hu.exists_unit_smul (by omega) g
    have eH := tiltNorm_smul_frobLift_sub_le (r := r₁) (by omega) hγ hu.1 hgu hX
    have eτ := tiltNorm_smul_frobLift_sub_le (r := s₁) (by omega) hγ hu.1 hgu hx
    rw [← hΦ, hB₁] at eH
    rw [← hF, hb₁] at eτ
    have eH' : tiltNorm (g • Φ - ω ^ p * Φ) ≤ ϖ ^ p * M :=
      eH.trans (max_le (mul_le_mul_of_nonneg_left hΦM (pow_nonneg hπ_pos.le _)) (hpp r₁ hr₁))
    have eτ' : tiltNorm (g • F₂ - ω ^ p * F₂) ≤ ϖ ^ p * M :=
      eτ.trans (max_le (mul_le_mul_of_nonneg_left hFM (pow_nonneg hπ_pos.le _)) (hpp s₁ hs₁))
    refine ⟨ω ^ p, hω.pow p, ?_, eτ'⟩
    have e : g • D - ω ^ p * D = (g • Φ - ω ^ p * Φ) - κ * (g • F₂ - ω ^ p * F₂) := by
      rw [hD, smul_sub, smul_mul', hgκ]; ring
    rw [e]
    refine (tiltNorm_sub_le_max _ _).trans (max_le eH' ?_)
    rw [tiltNorm_mul]
    calc tiltNorm κ * tiltNorm (g • F₂ - ω ^ p * F₂) ≤ 1 * (ϖ ^ p * M) :=
          mul_le_mul (tiltNorm_le_one _) eτ' (tiltNorm_nonneg _) zero_le_one
      _ = ϖ ^ p * M := one_mul _
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have hM' : M = tiltNorm D := by
      rw [hDn, hM]
      exact max_eq_left (mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one hπ_pos.le hπ_lt.le h.le) hν.le)
    refine false_of_two_eigen_tr hp5 ι hν h hs₀ hFn hDn (fun g hg => ?_)
    obtain ⟨ω, hω, e1, e2⟩ := hgalD g hg
    rw [hM'] at e1 e2
    exact ⟨ω, hω, e2, e1⟩
  · have hM' : M = tiltNorm F₂ := by
      rw [hFn, hM]
      exact max_eq_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one hπ_pos.le hπ_lt.le h.le) hν.le)
    refine false_of_two_eigen_tr hp5 ι hν h hr₀ hDn hFn (fun g hg => ?_)
    obtain ⟨ω, hω, e1, e2⟩ := hgalD g hg
    rw [hM'] at e1 e2
    exact ⟨ω, hω, e1, e2⟩

/-- **The tame same-character obstruction at a node of unequal weights, seen from its
predecessor.** Let `η₀`, `t₀` have leading coefficients of the same norm in weights `r₀ ≠ s₀`.
Let `η₁ ∈ Fil^{r₁}` and `t₁ ∈ Fil^{s₁}` have divided Frobenii `[q] η₀ + [c] t₀` and `[q'] t₀`,
with `q`, `q'` units and `c = κ * q'`. Then it is impossible that every Galois element fixing
the finite residue field fixes `κ` and multiplies `η₁` and `t₁` by one common unit Teichmüller
scalar. The weights are only assumed to be at most `p - 2`. -/
theorem AcrisMod.false_of_leadingNormEq_of_pred_same_character (hp5 : 5 ≤ p)
    {k : Type*} [Field k] [CharP k p] [Fintype k] (ι : k →+* OFlat (p := p))
    {r₁ s₁ r₀ s₀ : ℕ} (hr₁ : r₁ < p - 1) (hs₁ : s₁ < p - 1) (hr₀ : r₀ < p - 1)
    (hs₀ : s₀ < p - 1) (hne : r₀ ≠ s₀)
    {η₁ t₁ η₀ t₀ : AcrisMod (p := p) 1}
    (hη₁ : η₁ ∈ AcrisMod.fil (p := p) 1 r₁) (ht₁ : t₁ ∈ AcrisMod.fil (p := p) 1 s₁)
    {q q' c κ : OFlat (p := p)} (hq : IsUnit q) (hq' : IsUnit q') (hκ : c = κ * q')
    (hdivη : AcrisMod.divFrob (p := p) 1 r₁ (Nat.le_of_lt hr₁) ⟨η₁, hη₁⟩ =
      AcrisMod.teich q * η₀ + AcrisMod.teich c * t₀)
    (hdivt : AcrisMod.divFrob (p := p) 1 s₁ (Nat.le_of_lt hs₁) ⟨t₁, ht₁⟩ =
      AcrisMod.teich q' * t₀)
    (hlead : AcrisMod.LeadingNormEq r₀ s₀ η₀ t₀)
    (hgal : ∀ g : Gp p, (∀ x : k, g • ι x = ι x) → g • κ = κ ∧ ∃ ω : OFlat (p := p), IsUnit ω ∧
      AcrisMod.galAct (p := p) 1 g η₁ = AcrisMod.teich ω * η₁ ∧
      AcrisMod.galAct (p := p) 1 g t₁ = AcrisMod.teich ω * t₁) : False := by
  have : Fact p.Prime := ⟨hp.out⟩
  obtain ⟨u, hu⟩ := exists_isDivFrobUnit (p := p)
  obtain ⟨B₀, b₀, y₀, yt₀, hy₀, hyt₀, e₀, et₀, heq, hgt⟩ := hlead
  obtain ⟨B₁, y₁, hy₁, e₁⟩ := AcrisMod.exists_presentation_of_mem_fil hr₁ hη₁
  obtain ⟨b₁, yt₁, hyt₁, et₁⟩ := AcrisMod.exists_presentation_of_mem_fil hs₁ ht₁
  have h1 := hu.dvd_of_divFrob_eq hr₁ hη₁ hy₁ hy₀ hyt₀ e₁ e₀ et₀ hdivη
  have h2 := hu.dvd_of_divFrob_eq_mul hs₁ ht₁ hyt₁ hyt₀ et₁ et₀ hdivt
  refine false_of_pred_congr_of_same_character hp5 ι hu hr₁ hs₁ hr₀ hs₀ hne hq hq' hκ h1 h2
    heq hgt ?_
  intro g hg
  obtain ⟨hgκ, ω, hω, hgη, hgt'⟩ := hgal g hg
  refine ⟨hgκ, ω, hω, ?_, ?_⟩
  · have h := dvd_smul_sub_mul_of_galAct_eq_teich_mul g ω hy₁ e₁ hgη
    rwa [map_mul, map_pow] at h
  · have h := dvd_smul_sub_mul_of_galAct_eq_teich_mul g ω hyt₁ et₁ hgt'
    rwa [map_mul, map_pow] at h

/-- **Leading norms along a chain.** Let `(η m, t m)`, `0 ≤ m ≤ n + 1`, be elements of the
filtration steps `r m` and `s m` of `A_cris / p` such that the divided Frobenius maps `t m` to a
unit Teichmüller multiple of `t (m + 1)` for `m ≤ n`, maps `η m` to a unit Teichmüller multiple
of `η (m + 1)` for `m < n` and `η n` to `[q n] η (n + 1) + [c] t (n + 1)` with `c` a unit; the
weights agree at the nodes `1 ≤ m ≤ n`, the last node is bad and `t (n + 1)` is not in the next
filtration step. Then `η 0` and `t 0` have leading coefficients of the same norm. -/
theorem AcrisMod.leadingNormEq_of_divFrob_chain
    (n : ℕ) (r s : ℕ → ℕ) (hr : ∀ m, r m < p - 1) (hs : ∀ m, s m < p - 1)
    (η t : ℕ → AcrisMod (p := p) 1)
    (hη : ∀ m, η m ∈ AcrisMod.fil (p := p) 1 (r m))
    (ht : ∀ m, t m ∈ AcrisMod.fil (p := p) 1 (s m))
    (q q' : ℕ → OFlat (p := p)) (c : OFlat (p := p))
    (hq : ∀ m, m < n → IsUnit (q m)) (hq' : ∀ m, m ≤ n → IsUnit (q' m)) (hc : IsUnit c)
    (hdivη : ∀ m, m < n →
      AcrisMod.divFrob (p := p) 1 (r m) (Nat.le_of_lt (hr m)) ⟨η m, hη m⟩ =
        AcrisMod.teich (q m) * η (m + 1))
    (hdivη_n : AcrisMod.divFrob (p := p) 1 (r n) (Nat.le_of_lt (hr n)) ⟨η n, hη n⟩ =
      AcrisMod.teich (q n) * η (n + 1) + AcrisMod.teich c * t (n + 1))
    (hdivt : ∀ m, m ≤ n →
      AcrisMod.divFrob (p := p) 1 (s m) (Nat.le_of_lt (hs m)) ⟨t m, ht m⟩ =
        AcrisMod.teich (q' m) * t (m + 1))
    (heq : ∀ m, 1 ≤ m → m ≤ n → r m = s m)
    (hbad : s (n + 1) < r (n + 1))
    (hnd : t (n + 1) ∉ AcrisMod.fil (p := p) 1 (s (n + 1) + 1)) :
    AcrisMod.LeadingNormEq (r 0) (s 0) (η 0) (t 0) := by
  have hlead : ∀ j, j ≤ n →
      AcrisMod.LeadingNormEq (r (n - j)) (s (n - j)) (η (n - j)) (t (n - j)) := by
    intro j
    induction j with
    | zero =>
      intro _
      exact AcrisMod.leadingNormEq_of_divFrob_defect (hr n) (hs n) (hr (n + 1)) hbad (hη n)
        (ht n) (hη (n + 1)) (ht (n + 1)) hnd hc (hq' n le_rfl) hdivη_n (hdivt n le_rfl)
    | succ j ih =>
      intro hj
      have ih' := ih (by omega)
      have hm1 : n - j = (n - (j + 1)) + 1 := by omega
      rw [hm1] at ih'
      have hw : r (n - (j + 1) + 1) = s (n - (j + 1) + 1) := heq _ (by omega) (by omega)
      rw [← hw] at ih'
      exact AcrisMod.leadingNormEq_of_divFrob_of_leadingNormEq (hr _) (hs _) (hr _) (hη _)
        (ht _) (hq _ (by omega)) (hq' _ (by omega)) (hdivη _ (by omega)) (hdivt _ (by omega))
        ih'
  have h0 := hlead n le_rfl
  rwa [Nat.sub_self] at h0

/-! ### A node of equal weights -/

/-- **Growth of the ratio of leading coefficients.** At an edge whose head has one common
weight `w'`, let the Frobenius relations `u ^ w * B ^ p ≡ ξ₀ ^ w' * (q * B' + c * b')` and
`u ^ w * b ^ p ≡ q' * ξ₀ ^ w' * b'` hold modulo `ξ₀ ^ p`. If `‖b‖ < ‖B‖`, then
`(‖B‖ / ‖b‖) ^ p ≤ ‖B'‖ / ‖b'‖`. -/
lemma tiltNorm_ratio_pow_le_of_dvd {u : OFlat (p := p)} (hu : IsUnit u) {w w' : ℕ}
    (hw' : w' < p - 1) {B b B' b' q c q' : OFlat (p := p)} (hq' : IsUnit q')
    (h1 : ξ₀ ^ p ∣ u ^ w * B ^ p - (q * (ξ₀ ^ w' * B') + c * (ξ₀ ^ w' * b')))
    (h2 : ξ₀ ^ p ∣ u ^ w * b ^ p - q' * (ξ₀ ^ w' * b'))
    (hb' : ϖ < tiltNorm b') (hlt : tiltNorm b < tiltNorm B) :
    (tiltNorm B / tiltNorm b) ^ p ≤ tiltNorm B' / tiltNorm b' := by
  have hπ_pos := norm_p_Cp_pos_tr (p := p)
  have hν' : 0 < tiltNorm b' := hπ_pos.trans hb'
  have hY2 : tiltNorm (q' * (ξ₀ ^ w' * b')) = ϖ ^ w' * tiltNorm b' := by
    rw [tiltNorm_mul, tiltNorm_mul, tiltNorm_xi_pow, tiltNorm_of_isUnit hq', one_mul]
  have hgt := norm_p_pow_lt_mul_tr hw' hb'
  have hb : tiltNorm b ^ p = ϖ ^ w' * tiltNorm b' := by
    have h := tiltNorm_pow_eq_of_xi_pow_dvd hu h2 (by rw [hY2]; exact hgt)
    rwa [hY2] at h
  have hBp : ϖ ^ w' * tiltNorm b' < tiltNorm B ^ p := by
    rw [← hb]
    exact pow_lt_pow_left₀ hlt (tiltNorm_nonneg _) hp.out.ne_zero
  obtain ⟨Y, hY⟩ : ∃ Y : OFlat (p := p), Y = q * (ξ₀ ^ w' * B') + c * (ξ₀ ^ w' * b') :=
    ⟨_, rfl⟩
  rw [← hY] at h1
  have hX : tiltNorm (u ^ w * B ^ p) = tiltNorm B ^ p := by
    rw [tiltNorm_mul, tiltNorm_pow, tiltNorm_pow, tiltNorm_of_isUnit hu, one_pow, one_mul]
  have hYn : tiltNorm Y = tiltNorm B ^ p := by
    have hd : tiltNorm (Y - u ^ w * B ^ p) ≤ ϖ ^ p := by
      rw [tiltNorm_sub_comm]; exact tiltNorm_le_pow_iff_dvd.mpr h1
    have h := tiltNorm_eq_of_sub_lt (x := Y) (y := u ^ w * B ^ p)
      (by rw [hX]; exact lt_of_le_of_lt hd (hgt.trans hBp))
    rw [h, hX]
  have hYle : tiltNorm Y ≤ max (ϖ ^ w' * tiltNorm B') (ϖ ^ w' * tiltNorm b') := by
    rw [hY]
    refine (tiltNorm_add_le_max _ _).trans (max_le_max ?_ ?_)
    · rw [tiltNorm_mul, tiltNorm_mul, tiltNorm_xi_pow]
      calc tiltNorm q * (ϖ ^ w' * tiltNorm B') ≤ 1 * (ϖ ^ w' * tiltNorm B') :=
            mul_le_mul_of_nonneg_right (tiltNorm_le_one _)
              (mul_nonneg (pow_nonneg hπ_pos.le _) (tiltNorm_nonneg _))
        _ = ϖ ^ w' * tiltNorm B' := one_mul _
    · rw [tiltNorm_mul, tiltNorm_mul, tiltNorm_xi_pow]
      calc tiltNorm c * (ϖ ^ w' * tiltNorm b') ≤ 1 * (ϖ ^ w' * tiltNorm b') :=
            mul_le_mul_of_nonneg_right (tiltNorm_le_one _)
              (mul_nonneg (pow_nonneg hπ_pos.le _) (tiltNorm_nonneg _))
        _ = ϖ ^ w' * tiltNorm b' := one_mul _
  have hB' : tiltNorm B ^ p ≤ ϖ ^ w' * tiltNorm B' := by
    rw [← hYn]
    rcases le_max_iff.mp hYle with h | h
    · exact h
    · exfalso
      rw [hYn] at h
      exact absurd h (not_le.mpr hBp)
  rw [div_pow, hb, div_le_div_iff₀ (mul_pos (pow_pos hπ_pos _) hν') hν']
  calc tiltNorm B ^ p * tiltNorm b' ≤ ϖ ^ w' * tiltNorm B' * tiltNorm b' :=
        mul_le_mul_of_nonneg_right hB' hν'.le
    _ = tiltNorm B' * (ϖ ^ w' * tiltNorm b') := by ring

/-- **The Frobenius relation of the ratio.** At an edge whose head has one common weight `w'`,
write the leading coefficients as `b * a` and `b' * a'`. The Frobenius relations modulo
`ξ₀ ^ p` imply `q' * a ^ p ≡ q * a' + c` modulo the maximal ideal of the tilt. -/
lemma tiltNorm_frobenius_relation_lt_one {u : OFlat (p := p)} {w w' : ℕ} (hw' : w' < p - 1)
    {a a' b b' q c q' : OFlat (p := p)}
    (h1 : ξ₀ ^ p ∣ u ^ w * (b * a) ^ p - (q * (ξ₀ ^ w' * (b' * a')) + c * (ξ₀ ^ w' * b')))
    (h2 : ξ₀ ^ p ∣ u ^ w * b ^ p - q' * (ξ₀ ^ w' * b'))
    (hb' : ϖ < tiltNorm b') :
    tiltNorm (q' * a ^ p - q * a' - c) < 1 := by
  have e : ξ₀ ^ w' * b' * (q' * a ^ p - q * a' - c) =
      (u ^ w * (b * a) ^ p - (q * (ξ₀ ^ w' * (b' * a')) + c * (ξ₀ ^ w' * b'))) -
        a ^ p * (u ^ w * b ^ p - q' * (ξ₀ ^ w' * b')) := by ring
  have hd : ξ₀ ^ p ∣ ξ₀ ^ w' * b' * (q' * a ^ p - q * a' - c) := by
    rw [e]; exact dvd_sub h1 (Dvd.dvd.mul_left h2 _)
  have hn := tiltNorm_le_pow_iff_dvd.mpr hd
  rw [tiltNorm_mul, tiltNorm_mul, tiltNorm_xi_pow] at hn
  by_contra hge
  have h1' : tiltNorm (q' * a ^ p - q * a' - c) = 1 :=
    le_antisymm (tiltNorm_le_one _) (not_lt.mp hge)
  rw [h1', mul_one] at hn
  exact absurd hn (not_le.mpr (norm_p_pow_lt_mul_tr hw' hb'))

/-- **Galois invariance of the ratio.** If `g` multiplies `ξ₀ ^ w * (b * a)` and `ξ₀ ^ w * b`
by one common unit modulo `ξ₀ ^ p`, then `g • a ≡ a` modulo the maximal ideal of the tilt. -/
lemma tiltNorm_smul_ratio_sub_lt_one {g : Gp p} {w : ℕ} (hw : w < p - 1)
    {a b ω : OFlat (p := p)} (hω : IsUnit ω)
    (hX : ξ₀ ^ p ∣ g • (ξ₀ ^ w * (b * a)) - ω * (ξ₀ ^ w * (b * a)))
    (hx : ξ₀ ^ p ∣ g • (ξ₀ ^ w * b) - ω * (ξ₀ ^ w * b))
    (hb : ϖ < tiltNorm b) : tiltNorm (g • a - a) < 1 := by
  have e : ω * (ξ₀ ^ w * b) * (g • a - a) =
      (g • (ξ₀ ^ w * (b * a)) - ω * (ξ₀ ^ w * (b * a))) -
        g • a * (g • (ξ₀ ^ w * b) - ω * (ξ₀ ^ w * b)) := by
    have h : g • (ξ₀ ^ w * (b * a)) = g • (ξ₀ ^ w * b) * g • a := by
      rw [← smul_mul', mul_assoc]
    rw [h]; ring
  have hd : ξ₀ ^ p ∣ ω * (ξ₀ ^ w * b) * (g • a - a) := by
    rw [e]; exact dvd_sub hX (Dvd.dvd.mul_left hx _)
  have hn := tiltNorm_le_pow_iff_dvd.mpr hd
  rw [tiltNorm_mul, tiltNorm_mul, tiltNorm_mul, tiltNorm_xi_pow, tiltNorm_of_isUnit hω,
    one_mul] at hn
  by_contra hge
  have h1' : tiltNorm (g • a - a) = 1 := le_antisymm (tiltNorm_le_one _) (not_lt.mp hge)
  rw [h1', mul_one] at hn
  exact absurd hn (not_le.mpr (norm_p_pow_lt_mul_tr hw hb))

/-- **Descent of residues to a finite field.** An element of the tilt whose residue is fixed
by the `Fintype.card k`-th power map has the residue of an element of `ι k`. -/
lemma exists_residue_eq_of_pow_card_eq {k : Type*} [Field k] [Fintype k]
    (ι : k →+* OFlat (p := p)) {a : OFlat (p := p)}
    (h : IsLocalRing.residue (OFlat (p := p)) a ^ Fintype.card k =
      IsLocalRing.residue (OFlat (p := p)) a) :
    ∃ β : k, IsLocalRing.residue (OFlat (p := p)) a =
      IsLocalRing.residue (OFlat (p := p)) (ι β) := by
  classical
  let ρ : k →+* IsLocalRing.ResidueField (OFlat (p := p)) :=
    (IsLocalRing.residue (OFlat (p := p))).comp ι
  have hρ : Function.Injective ρ := ρ.injective
  have hq : 1 < Fintype.card k := Fintype.one_lt_card
  let P : Polynomial (IsLocalRing.ResidueField (OFlat (p := p))) := X ^ Fintype.card k - X
  have hP : P ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero _ hq
  have hdeg : P.natDegree = Fintype.card k := FiniteField.X_pow_card_sub_X_natDegree_eq _ hq
  let S : Finset (IsLocalRing.ResidueField (OFlat (p := p))) := Finset.univ.image ρ
  have hS : S ⊆ P.roots.toFinset := by
    intro x hx
    obtain ⟨β, -, rfl⟩ := Finset.mem_image.mp hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP, Polynomial.IsRoot.def]
    simp only [P, eval_sub, eval_pow, eval_X]
    rw [← map_pow, FiniteField.pow_card, sub_self]
  have hcardS : S.card = Fintype.card k := by
    rw [Finset.card_image_of_injective _ hρ, Finset.card_univ]
  have hle : P.roots.toFinset.card ≤ S.card := by
    rw [hcardS]
    calc P.roots.toFinset.card ≤ P.roots.card := Multiset.toFinset_card_le _
      _ ≤ P.natDegree := Polynomial.card_roots' P
      _ = Fintype.card k := hdeg
  have hEq : S = P.roots.toFinset := Finset.eq_of_subset_of_card_le hS hle
  have hmem : IsLocalRing.residue (OFlat (p := p)) a ∈ P.roots.toFinset := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP, Polynomial.IsRoot.def]
    simp only [P, eval_sub, eval_pow, eval_X]
    rw [h, sub_self]
  rw [← hEq] at hmem
  obtain ⟨β, -, hβ⟩ := Finset.mem_image.mp hmem
  exact ⟨β, hβ.symm⟩

end New.Congruences.FontaineLaffaille
