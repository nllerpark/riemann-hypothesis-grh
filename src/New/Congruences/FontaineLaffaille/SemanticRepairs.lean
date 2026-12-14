/-
Copyright (c) 2026 Park Junhu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Park Junhu
-/
import New.Congruences.FontaineLaffaille.AcrisHigherFundSeq
import New.Congruences.FontaineLaffaille.CrystallineCupBridge
import New.Congruences.FontaineLaffaille.CrystallineEssentialImage
import New.Congruences.FontaineLaffaille.GeneralUnramifiedFullFaithfulness

/-!
# Periods, Torsion Period Targets, Rank-One Unit Modules and Cup-Coboundaries

This module treats five topics in the Fontaine–Laffaille realization, each with an example on a
nonzero, nontrivial arithmetic object:

1. **The period `Acris.tFontaine` (with `p * tFontaine = tPeriod`)**:
   - Constructs `Acris.tFontaine : Acris` uniquely satisfying `(p : Acris) * tFontaine = tPeriod`.
   - Proves `Acris.associated_mu_tFontaine`, `Acris.frob_tFontaine`, `Acris.galAct_tFontaine`,
     `Acris.tFontaine_mem_pdFil_one`, `Acris.divFrob_tFontaine`, `Acris.tFontaine_pow_mem_pdFil`,
     `Acris.divFrob_tFontaine_pow`, and `Acris.galAct_tFontaine_pow`.
   - **Example (`AcrisMod.mk_tFontaine_ne_zero`)**: For `2 < p` and `n ≥ 1`,
     `AcrisMod.mk n Acris.tFontaine ≠ 0` (via `Acris.exists_ofAinf_add_mem_pdFil` and `OFlat`
     divisibility).

2. **Period targets over the torsion base ring `ZMod (p^n)` and over general unramified `(W(k)/p^n, φ_{W(k)})`**:
   - Constructs `AcrisModPeriodTargetZMod (n : ℕ) : FLPeriodTarget (ZMod (p ^ n)) (RingHom.id _) p (Gp p)`.
   - Constructs the Witt-vector embedding `Acris.ofWitt : WittVector p k →+* Acris` and quotient
     `AcrisMod.ofWittMod : WittMod p k n →+* AcrisMod n`, intertwining `WittVector.frobenius`
     with `Acris.frob` and fixed by any subgroup `Γ` fixing `ι : k →+* OFlat`, yielding the
     general unramified period target `AcrisModUnramTarget`.
   - **Example (`regression_torsion_flModule_nontrivial_projective`)**:
     Exhibits a nonzero `p^n`-torsion FL module over `ZMod (p ^ n)` (`n ≥ 1`) with both
     `Nontrivial M.Carrier` and `∀ i < p - 1, Module.Projective (ZMod (p ^ n)) (M.gr i)`.

3. **Rank-1 FL modules with an arbitrary Frobenius unit `u ∈ Rˣ`**:
   - Defines `FLModule.rankOneUnit R σ p r hr u` with `Φ^r(1) = u`.
   - Proves `TcrisHom.equivRankOneUnit`, `TcrisHom.map_surjective_of_rankOneUnit`, and
     `TcrisHom.shortExact_of_unitDevissage` under `FLPeriodTarget.FundExactSurjUnit`.
   - Proves `AcrisMod.divFrob_sub_unit_smul_surjective` and
     `AcrisModPeriodTargetZMod.fundExactSurjUnit` for all `u : (ZMod (p ^ n))ˣ` and `r < p - 1`.
   - **Example (`regression_rankOneUnit_neg_one_surjective`)**: For `2 < p` and
     `n ≥ 1`, proves `(-1 : (ZMod (p ^ n))ˣ) ≠ 1` and surjectivity of `TcrisHom.map` on a strict
     short exact sequence with quotient `FLModule.rankOneUnit (ZMod (p ^ n)) (RingHom.id _) p r hr (-1)`.

4. **Local constancy (proved, in place of a universal local-constancy hypothesis `hloc_cris`)**:
   - Proves `TcrisHom.isLocallyConstant_of_open_stabilizer` and
     `TcrisHom.isLocallyConstant_of_rankOne_tFontaine`.
   - **Example (`AcrisMod.isLocallyConstant_galAct_tFontaine_pow`)**: Proves
     that `fun g : Gp p => AcrisMod.galAct n g (AcrisMod.mk n (Acris.tFontaine ^ r))`
     is locally constant on `Gp p`.

5. **Cup-coboundary statement (`RepairedFLPullbackRealization`)**:
   - States and proves `exists_threeStepGalExtension_of_repairedFLRealization` and
     `isCupCoboundary_of_repairedFLRealization` over an arbitrary torsion base ring `R`
     (no `Module.Projective ℤ_[p]`), supporting `FLModule.HasRankOneUnitDevissage` and requiring
     local constancy only on the 3-step object `T.W`.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 80000

namespace New.Congruences.FontaineLaffaille

open New New.Period New.Variety New.Lift Ideal Submodule Nat

/-! ============================================================================================
## Section 1: The Fontaine Period `Acris.tFontaine` and an Example
============================================================================================ -/

section Repair5_tFontaine

variable {p : ℕ} [hp : ThePrime p]

/-- `p` divides `Acris.tPeriod` in `A_cris`, since `Associated (ofAinf mu * p) Acris.tPeriod`. -/
lemma Acris.p_dvd_tPeriod : (p : Acris (p := p)) ∣ Acris.tPeriod (p := p) := by
  obtain ⟨u, hu⟩ := Acris.associated_mu_mul_p_tPeriod (p := p)
  refine ⟨Acris.ofAinf (mu (p := p)) * (u : Acris (p := p)), ?_⟩
  rw [← hu]
  ring

-- `Acris.tFontaine`, `Acris.p_mul_tFontaine`, `Acris.associated_mu_tFontaine`,
-- `Acris.frob_tFontaine`, `Acris.galAct_tFontaine`, `Acris.galAct_tFontaine_pow`,
-- `Acris.tFontaine_pow_mem_pdFil`, and `Acris.divFrob_tFontaine_pow` are imported
-- canonically from `CrystallineEssentialImage.lean`.

lemma Acris.tFontaine_unique {x : Acris (p := p)}
    (hx : (p : Acris (p := p)) * x = Acris.tPeriod (p := p)) :
    x = Acris.tFontaine (p := p) :=
  Acris.p_regular (p := p) (hx.trans (Acris.p_mul_tFontaine (p := p)).symm)

lemma Acris.tFontaine_mem_pdFil_one : Acris.tFontaine (p := p) ∈ Acris.pdFil (p := p) 1 := by
  refine Acris.pdFil_p_saturated (r := 1) (by have := hp.out.two_le; omega) ?_
  rw [Acris.p_mul_tFontaine]
  exact Acris.tPeriod_mem_pdFil_one

lemma Acris.divFrob_tFontaine :
    Acris.divFrob (p := p) 1 (by have := hp.out.two_le; omega)
      ⟨Acris.tFontaine (p := p), Acris.tFontaine_mem_pdFil_one⟩ =
      Acris.tFontaine (p := p) := by
  apply Acris.p_regular (p := p)
  change (p : Acris (p := p)) *
      Acris.divFrob 1 (by have := hp.out.two_le; omega)
        ⟨Acris.tFontaine (p := p), Acris.tFontaine_mem_pdFil_one⟩ =
      (p : Acris (p := p)) * Acris.tFontaine (p := p)
  have h := Acris.p_pow_mul_divFrob (p := p) 1 (by have := hp.out.two_le; omega)
    ⟨Acris.tFontaine (p := p), Acris.tFontaine_mem_pdFil_one⟩
  rw [pow_one] at h
  rw [h, Acris.frob_tFontaine]

/-- **Example:** For `2 < p` and every `n ≥ 1`, `AcrisMod.mk n Acris.tFontaine ≠ 0`.
Unlike `Acris.tPeriod` (which is divisible by `p` and therefore vanishes modulo `p`),
`Acris.tFontaine` is a nonzero mod-`p^n` crystalline period. -/
theorem AcrisMod.mk_tFontaine_ne_zero (hp2 : 2 < p) {n : ℕ} (hn : 1 ≤ n) :
    AcrisMod.mk (p := p) n (Acris.tFontaine (p := p)) ≠ 0 := by
  intro h0
  have hmem : Acris.tFontaine (p := p) ∈ Ideal.span {(p : Acris (p := p)) ^ n} :=
    Ideal.Quotient.eq_zero_iff_mem.mp h0
  have hp_dvd_t : (p : Acris (p := p)) ∣ Acris.tFontaine (p := p) :=
    (dvd_pow_self (p : Acris (p := p)) (by omega : n ≠ 0)).trans
      (Ideal.mem_span_singleton.mp hmem)
  have hp_dvd_mu : (p : Acris (p := p)) ∣ Acris.ofAinf (mu (p := p)) :=
    hp_dvd_t.trans (Acris.associated_mu_tFontaine (p := p)).symm.dvd
  rcases hp_dvd_mu with ⟨w, hw⟩
  obtain ⟨a, y, hy_pd, rfl⟩ := Acris.exists_ofAinf_add_mem_pdFil w
  have hsub_pd : Acris.ofAinf (mu (p := p) - (p : Ainf (p := p)) * a) ∈ Acris.pdFil (p := p) p := by
    have heq : Acris.ofAinf (mu (p := p) - (p : Ainf (p := p)) * a) =
        (p : Acris (p := p)) * y := by
      have hsub := RingHom.map_sub (Acris.ofAinf (p := p)).toRingHom (mu (p := p)) ((p : Ainf (p := p)) * a)
      have hmul := RingHom.map_mul (Acris.ofAinf (p := p)).toRingHom (p : Ainf (p := p)) a
      change Acris.ofAinf (mu (p := p) - (p : Ainf (p := p)) * a) =
        Acris.ofAinf (mu (p := p)) - Acris.ofAinf ((p : Ainf (p := p)) * a) at hsub
      change Acris.ofAinf ((p : Ainf (p := p)) * a) =
        Acris.ofAinf (p : Ainf (p := p)) * Acris.ofAinf a at hmul
      rw [hsub, hmul, map_natCast, hw]
      ring
    rw [heq]
    exact Ideal.mul_mem_left _ _ hy_pd
  have hsub_fil : Acris.ofAinf (mu (p := p) - (p : Ainf (p := p)) * a) ∈ Acris.fil (p := p) p :=
    Acris.pdFil_le_fil p hsub_pd
  have hdvd_bdr : (algebraMap Ainf BdRPlus (xi (p := p))) ^ p ∣
      algebraMap Ainf BdRPlus (mu (p := p) - (p : Ainf (p := p)) * a) := by
    rw [Acris.fil, Ideal.mem_comap, Ideal.mem_span_singleton, Acris.toBdRPlus_ofAinf] at hsub_fil
    exact hsub_fil
  have hdvd_bplus : (algebraMap Ainf BPlus (xi (p := p))) ^ p ∣
      algebraMap Ainf BPlus (mu (p := p) - (p : Ainf (p := p)) * a) := by
    rw [IsScalarTower.algebraMap_apply Ainf BPlus BdRPlus] at hdvd_bdr
    exact BdRPlus.xi_pow_dvd_iff.mp hdvd_bdr
  have hdvd_ainf : xi (p := p) ^ p ∣ mu (p := p) - (p : Ainf (p := p)) * a :=
    xi_pow_dvd_of_algebraMap_BPlus_dvd hdvd_bplus
  -- Reduce modulo `p` via `WittVector.constantCoeff : Ainf →+* OFlat`.
  have hdvd_oflat : (WittVector.constantCoeff (xi (p := p))) ^ p ∣
      WittVector.constantCoeff (mu (p := p)) := by
    have h1 := map_dvd (WittVector.constantCoeff (p := p) (R := OFlat (p := p))) hdvd_ainf
    rw [map_pow, map_sub, map_mul, map_natCast, CharP.cast_eq_zero (OFlat (p := p)) p,
      zero_mul, sub_zero] at h1
    exact h1
  -- In `OFlat`, `constantCoeff mu = constantCoeff tau ^ p = constantCoeff xi * constantCoeff tau`,
  -- so `constantCoeff xi = constantCoeff tau ^ (p - 1)`.
  have hmu_eq_tau_pow : WittVector.constantCoeff (mu (p := p)) =
      (WittVector.constantCoeff (tau (p := p))) ^ p := by
    rw [← frobEnd_tau, constantCoeff_frobEnd]
  have hmu_eq_xi_tau : WittVector.constantCoeff (xi (p := p)) *
      WittVector.constantCoeff (tau (p := p)) = WittVector.constantCoeff (mu (p := p)) := by
    rw [← map_mul, xi_mul_tau]
  have htau_ne : WittVector.constantCoeff (tau (p := p)) ≠ 0 := by
    intro htau0
    have hmu0 : WittVector.constantCoeff (mu (p := p)) = 0 := by
      rw [hmu_eq_tau_pow, htau0, zero_pow hp.out.ne_zero]
    exact constantCoeff_mu_ne_zero hmu0
  have hxi_eq : WittVector.constantCoeff (xi (p := p)) =
      (WittVector.constantCoeff (tau (p := p))) ^ (p - 1) := by
    apply mul_right_cancel₀ htau_ne
    rw [hmu_eq_xi_tau, hmu_eq_tau_pow, ← pow_succ, Nat.sub_add_cancel hp.out.pos]
  rw [hxi_eq, hmu_eq_tau_pow, ← pow_mul] at hdvd_oflat
  -- Since `2 < p`, `(p - 1) * p = p + (p - 2) * p` with `(p - 2) * p ≥ 1`, forcing `constantCoeff tau` to be a unit.
  have hexp : (p - 1) * p = p + (p - 2) * p := by
    have : p - 1 = 1 + (p - 2) := by omega
    rw [this, add_mul, one_mul]
  rw [hexp, pow_add] at hdvd_oflat
  rcases hdvd_oflat with ⟨c, hc⟩
  have hunit_pow : (WittVector.constantCoeff (tau (p := p))) ^ ((p - 2) * p) * c = 1 := by
    apply mul_left_cancel₀ (pow_ne_zero p htau_ne)
    calc (WittVector.constantCoeff (tau (p := p))) ^ p *
            ((WittVector.constantCoeff (tau (p := p))) ^ ((p - 2) * p) * c)
        = (WittVector.constantCoeff (tau (p := p))) ^ p *
            (WittVector.constantCoeff (tau (p := p))) ^ ((p - 2) * p) * c := by ring
      _ = (WittVector.constantCoeff (tau (p := p))) ^ p := hc.symm
      _ = (WittVector.constantCoeff (tau (p := p))) ^ p * 1 := (mul_one _).symm
  have hunit_coeff : IsUnit (WittVector.constantCoeff (tau (p := p))) := by
    have hpos : 0 < (p - 2) * p := Nat.mul_pos (by omega) hp.out.pos
    have hdvd1 : WittVector.constantCoeff (tau (p := p)) ∣ 1 :=
      (dvd_pow_self _ (Nat.pos_iff_ne_zero.mp hpos)).trans ⟨c, hunit_pow.symm⟩
    exact isUnit_of_dvd_one hdvd1
  have hunit_tau : IsUnit (tau (p := p)) :=
    Ainf.isUnit_iff_isUnit_constantCoeff.mpr hunit_coeff
  have hunit_zero : IsUnit (0 : WittVector p (IsLocalRing.ResidueField (OFlat (p := p)))) := by
    simpa [toWittResidue_tau] using hunit_tau.map (toWittResidue (p := p))
  exact not_isUnit_zero hunit_zero

end Repair5_tFontaine

/-! ============================================================================================
## Section 2: Torsion Base Ring `ZMod (p^n)` and Unramified `W(k)/p^n` Targets
============================================================================================ -/

section Repairs1And2_PeriodTargets

variable {p : ℕ} [hp : ThePrime p]

/-- `(p ^ n : AcrisMod n) = 0`. -/
lemma AcrisMod.natCast_p_pow_eq_zero (n : ℕ) :
    ((p ^ n : ℕ) : AcrisMod (p := p) n) = 0 := by
  rw [Nat.cast_pow]
  change AcrisMod.mk n ((p : Acris (p := p)) ^ n) = 0
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)

/-- Canonical ring homomorphism `ZMod (p ^ n) →+* AcrisMod n`. -/
def AcrisMod.fromZMod (n : ℕ) : ZMod (p ^ n) →+* AcrisMod (p := p) n :=
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.out.ne_zero⟩
  { toFun := fun c => (c.val : AcrisMod (p := p) n)
    map_one' := by
      by_cases h : p ^ n = 1
      · have hn0 : n = 0 := by
          rcases n with _ | n
          · rfl
          · have : 1 < p ^ (n + 1) := one_lt_pow₀ hp.out.one_lt (Nat.succ_ne_zero n)
            omega
        subst hn0
        have h10 : (1 : AcrisMod (p := p) 0) = 0 := by
          simpa using AcrisMod.natCast_p_pow_eq_zero (p := p) 0
        have hval0 : (1 : ZMod (p ^ 0)).val = 0 := by
          rw [pow_zero]
          rfl
        rw [hval0, Nat.cast_zero, h10]
      · have : Fact (1 < p ^ n) := ⟨Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨NeZero.ne _, h⟩⟩
        simp [ZMod.val_one]
    map_mul' := fun a b => by
      have hmod : ((a.val * b.val) % (p ^ n) : AcrisMod (p := p) n) =
          (a.val : AcrisMod (p := p) n) * (b.val : AcrisMod (p := p) n) := by
        have hdiv := (Nat.div_add_mod (a.val * b.val) (p ^ n)).symm
        have hcast := congrArg (Nat.cast : ℕ → AcrisMod (p := p) n) hdiv
        rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul,
          AcrisMod.natCast_p_pow_eq_zero (p := p) n, zero_mul, zero_add] at hcast
        exact hcast.symm
      simpa [ZMod.val_mul] using hmod
    map_zero' := by simp
    map_add' := fun a b => by
      have hmod : ((a.val + b.val) % (p ^ n) : AcrisMod (p := p) n) =
          (a.val : AcrisMod (p := p) n) + (b.val : AcrisMod (p := p) n) := by
        have hdiv := (Nat.div_add_mod (a.val + b.val) (p ^ n)).symm
        have hcast := congrArg (Nat.cast : ℕ → AcrisMod (p := p) n) hdiv
        rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul,
          AcrisMod.natCast_p_pow_eq_zero (p := p) n, zero_mul, zero_add] at hcast
        exact hcast.symm
      simpa [ZMod.val_add] using hmod }

lemma AcrisMod.fromZMod_apply (n : ℕ) (c : ZMod (p ^ n)) :
    AcrisMod.fromZMod (p := p) n c = (c.val : AcrisMod (p := p) n) := rfl

/-- `ZMod (p ^ n)`-module structure on `AcrisMod n` induced by `AcrisMod.fromZMod n`. -/
@[instance_reducible]
def AcrisMod.moduleZMod (n : ℕ) : Module (ZMod (p ^ n)) (AcrisMod (p := p) n) :=
  Module.compHom (AcrisMod (p := p) n) (AcrisMod.fromZMod (p := p) n)

/-- Filtration submodule `Fil^r (A_cris / p^n)` viewed as a `ZMod (p ^ n)`-submodule. -/
def AcrisMod.filZMod (n r : ℕ) :
    @Submodule (ZMod (p ^ n)) (AcrisMod (p := p) n) _ _ (AcrisMod.moduleZMod n) :=
  letI : Module (ZMod (p ^ n)) (AcrisMod (p := p) n) := AcrisMod.moduleZMod n
  { carrier := (AcrisMod.fil (p := p) n r : Set (AcrisMod (p := p) n))
    add_mem' := fun ha hb => Submodule.add_mem _ ha hb
    zero_mem' := Submodule.zero_mem _
    smul_mem' := fun c _ hx => Ideal.mul_mem_left _ (AcrisMod.fromZMod n c) hx }

private lemma AcrisMod.divFrob_fromZMod_mul (n r : ℕ) (hr : r ≤ p - 1)
    (c : ZMod (p ^ n)) (x : (AcrisMod.fil (p := p) n r).restrictScalars ℤ_[p]) :
    AcrisMod.divFrob n r hr
        ⟨AcrisMod.fromZMod n c * x.1, Ideal.mul_mem_left _ (AcrisMod.fromZMod n c) x.2⟩ =
      AcrisMod.fromZMod n c * AcrisMod.divFrob n r hr x := by
  have hcast : (⟨AcrisMod.fromZMod n c * x.1,
        Ideal.mul_mem_left _ (AcrisMod.fromZMod n c) x.2⟩ :
        (AcrisMod.fil (p := p) n r).restrictScalars ℤ_[p]) =
      c.val • x := by
    apply Subtype.ext
    change AcrisMod.fromZMod n c * x.1 = c.val • x.1
    rw [AcrisMod.fromZMod_apply, nsmul_eq_mul]
  calc AcrisMod.divFrob n r hr
        ⟨AcrisMod.fromZMod n c * x.1, Ideal.mul_mem_left _ (AcrisMod.fromZMod n c) x.2⟩
      = AcrisMod.divFrob n r hr (c.val • x) :=
          congrArg (AcrisMod.divFrob n r hr) hcast
    _ = c.val • AcrisMod.divFrob n r hr x :=
          map_nsmul (AcrisMod.divFrob n r hr) c.val x
    _ = AcrisMod.fromZMod n c * AcrisMod.divFrob n r hr x :=
          nsmul_eq_mul c.val (AcrisMod.divFrob n r hr x)

/-- `ZMod (p ^ n)`-linear Galois automorphism of `AcrisMod n`. -/
def AcrisMod.galActZMod (n : ℕ) (g : Gp p) :
    @LinearMap (ZMod (p ^ n)) (ZMod (p ^ n)) _ _ (RingHom.id _)
      (AcrisMod (p := p) n) (AcrisMod (p := p) n) _ _
      (AcrisMod.moduleZMod n) (AcrisMod.moduleZMod n) :=
  letI : Module (ZMod (p ^ n)) (AcrisMod (p := p) n) := AcrisMod.moduleZMod n
  { toFun := fun x => AcrisMod.galAct n g x
    map_add' := fun x y => (AcrisMod.galAct (p := p) n g).map_add' x y
    map_smul' := fun c x => by
      change AcrisMod.galAct n g (AcrisMod.fromZMod n c * x) =
        AcrisMod.fromZMod n c * AcrisMod.galAct n g x
      have hm := (AcrisMod.galAct (p := p) n g).map_mul' (AcrisMod.fromZMod n c) x
      change AcrisMod.galAct n g (AcrisMod.fromZMod n c * x) =
        AcrisMod.galAct n g (AcrisMod.fromZMod n c) * AcrisMod.galAct n g x at hm
      rw [hm, AcrisMod.fromZMod_apply, map_natCast] }

/-- **Period target over `ZMod (p ^ n)`:** The instance of `FLPeriodTarget` on `A_cris / p^n` over the
torsion base ring `ZMod (p ^ n)` (with `σ = RingHom.id`), for which no `Module.Projective ℤ_[p]`
condition on the base ring is required. -/
def AcrisModPeriodTargetZMod (n : ℕ) :
    FLPeriodTarget (ZMod (p ^ n)) (RingHom.id (ZMod (p ^ n))) p (Gp p) :=
  letI : Module (ZMod (p ^ n)) (AcrisMod (p := p) n) := AcrisMod.moduleZMod n
  { Carrier := AcrisMod (p := p) n
    module := AcrisMod.moduleZMod n
    fil := AcrisMod.filZMod n
    fil_zero := by
      ext x
      change x ∈ AcrisMod.fil (p := p) n 0 ↔ True
      rw [AcrisMod.fil_zero]
      simp
    fil_antitone := fun _ _ h _ hx => AcrisMod.fil_antitone n h hx
    divFrob := fun r hr =>
      { toFun := fun x => AcrisMod.divFrob n r hr ⟨x.1, x.2⟩
        map_add' := fun x y => (AcrisMod.divFrob n r hr).map_add' ⟨x.1, x.2⟩ ⟨y.1, y.2⟩
        map_smul' := fun c x => AcrisMod.divFrob_fromZMod_mul n r hr c ⟨x.1, x.2⟩ }
    divFrob_succ := fun r hr x => AcrisMod.divFrob_succ n hr ⟨x.1, x.2⟩
    galAct :=
      { toFun := AcrisMod.galActZMod n
        map_one' := LinearMap.ext fun a => by
          change AcrisMod.galAct n 1 a = a
          exact AlgHom.congr_fun (AcrisMod.galAct_one n) a
        map_mul' := fun g₁ g₂ => LinearMap.ext fun a => by
          change AcrisMod.galAct n (g₁ * g₂) a = AcrisMod.galAct n g₁ (AcrisMod.galAct n g₂ a)
          exact AlgHom.congr_fun (AcrisMod.galAct_mul n g₁ g₂) a }
    galAct_fil := fun g r _ hx => AcrisMod.galAct_mem_fil n g r hx
    galAct_divFrob := fun g r hr x => AcrisMod.galAct_divFrob n g r hr ⟨x.1, x.2⟩ }

/-! ### Unramified Witt-Vector Period Target `(W(k)/p^n, φ_{W(k)})`

`WittMod`, `WittMod.mk`, `WittMod.frob`, `WittMod.frob_mk`, `Acris.ofWitt`, `Acris.frob_ofWitt`,
`Acris.galAct_ofWitt`, `AcrisMod.ofWittMod`, `AcrisMod.ofWittMod_mk`, `AcrisMod.moduleWittMod`,
and `AcrisModUnramTarget` are imported canonically from `UnramifiedFLComparison.lean`. -/

end Repairs1And2_PeriodTargets

/-! ============================================================================================
## Section 3: Arbitrary Frobenius Unit `u ∈ Rˣ` in Rank-1 FL Modules
============================================================================================ -/

section Repair3_RankOneUnit

variable {R : Type*} [CommRing R] {σ : R →+* R} {p : ℕ} {G : Type*} [Group G]

-- `FLModule.rankOneUnit`, `FLPeriodTarget.fixedFilUnit`, `TcrisHom.equivRankOneUnit`,
-- `FLPeriodTarget.FundExactSurjUnit`, and `TcrisHom.map_surjective_of_rankOneUnit`
-- are imported canonically from `GeneralUnramifiedFullFaithfulness.lean`.

lemma FLModule.rankOneUnit_isPureWeight (r : ℕ) (hr : r < p - 1) (u : Rˣ) :
    (FLModule.rankOneUnit R σ p r hr u).IsPureWeight r where
  hr := hr
  fil_r := by simp [FLModule.rankOneUnit]
  fil_succ := by
    have hnot : ¬ (r + 1 ≤ r) := by omega
    simp [FLModule.rankOneUnit, hnot]

/-- Every graded piece `gr^i` of `FLModule.rankOneUnit R σ p r hr u` is projective over `R`
(free of rank 1 at `i = r`, and zero for `i ≠ r`). -/
theorem FLModule.rankOneUnit_projective_gr (r : ℕ) (hr : r < p - 1) (u : Rˣ) :
    ∀ i : ℕ, i < p - 1 → Module.Projective R ((FLModule.rankOneUnit R σ p r hr u).gr i) := by
  intro i _
  by_cases hir : i = r
  · subst hir
    have htop : (FLModule.rankOneUnit R σ p i hr u).fil i = ⊤ := by simp [FLModule.rankOneUnit]
    have hbot : (FLModule.rankOneUnit R σ p i hr u).fil (i + 1) = ⊥ := by
      have hnot : ¬ (i + 1 ≤ i) := by omega
      simp [FLModule.rankOneUnit, hnot]
    let e1 : ((FLModule.rankOneUnit R σ p i hr u).fil i) ≃ₗ[R] R :=
      (LinearEquiv.ofEq _ _ htop).trans Submodule.topEquiv
    have hsub_bot : ((FLModule.rankOneUnit R σ p i hr u).fil (i + 1)).submoduleOf
        ((FLModule.rankOneUnit R σ p i hr u).fil i) = ⊥ := by
      ext x
      change x.1 ∈ (FLModule.rankOneUnit R σ p i hr u).fil (i + 1) ↔ x = 0
      rw [hbot, Submodule.mem_bot]
      exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
    let e2 : (FLModule.rankOneUnit R σ p i hr u).gr i ≃ₗ[R]
        ((FLModule.rankOneUnit R σ p i hr u).fil i) :=
      (Submodule.quotEquivOfEq _ _ hsub_bot).trans (Submodule.quotEquivOfEqBot ⊥ rfl)
    exact Module.Projective.of_equiv (e2.trans e1).symm
  · have hsub : Subsingleton ((FLModule.rankOneUnit R σ p r hr u).gr i) := by
      by_cases hi : i < r
      · have h2 : (FLModule.rankOneUnit R σ p r hr u).fil (i + 1) = ⊤ := by
          have : i + 1 ≤ r := by omega
          simp [FLModule.rankOneUnit, this]
        have htop : ((FLModule.rankOneUnit R σ p r hr u).fil (i + 1)).submoduleOf
            ((FLModule.rankOneUnit R σ p r hr u).fil i) = ⊤ := by
          ext x
          change x.1 ∈ (FLModule.rankOneUnit R σ p r hr u).fil (i + 1) ↔ True
          rw [h2]; simp
        rw [FilteredModule.gr, htop]
        infer_instance
      · have h1 : (FLModule.rankOneUnit R σ p r hr u).fil i = ⊥ := by
          have : ¬ (i ≤ r) := by omega
          simp [FLModule.rankOneUnit, this]
        have : Subsingleton ((FLModule.rankOneUnit R σ p r hr u).fil i) := by
          rw [h1]; infer_instance
        exact ⟨fun x y => Quotient.inductionOn₂ x y fun a b => congrArg _ (Subsingleton.elim a b)⟩
    exact Module.Projective.of_free

/-- **Example:** Over the torsion base ring `ZMod (p ^ n)` (`n ≥ 1`),
`FLModule.rankOneUnit (ZMod (p ^ n)) (RingHom.id _) p r hr u` is a nonzero
`p^n`-torsion FL module whose graded pieces are all projective over `ZMod (p ^ n)`. -/
theorem regression_torsion_flModule_nontrivial_projective
    {p : ℕ} [hp : ThePrime p] {n r : ℕ} (hn : 1 ≤ n) (hr : r < p - 1)
    (u : (ZMod (p ^ n))ˣ) :
    Nontrivial (FLModule.rankOneUnit (ZMod (p ^ n)) (RingHom.id (ZMod (p ^ n))) p r hr u).Carrier ∧
    ∀ i : ℕ, i < p - 1 →
      Module.Projective (ZMod (p ^ n))
        ((FLModule.rankOneUnit (ZMod (p ^ n)) (RingHom.id (ZMod (p ^ n))) p r hr u).gr i) := by
  have hgt : 1 < p ^ n := one_lt_pow₀ hp.out.one_lt (by omega)
  have : Fact (1 < p ^ n) := ⟨hgt⟩
  exact ⟨inferInstance, FLModule.rankOneUnit_projective_gr r hr u⟩

lemma FLPeriodTarget.FundExactSurjUnit.compGroupHom {G' : Type*} [Group G']
    {P : FLPeriodTarget R σ p G'} (hP : P.FundExactSurjUnit) (ψ : G →* G') :
    (P.compGroupHom ψ).FundExactSurjUnit :=
  hP

/-- **Unit-Frobenius Rank-1 Dévissage:**
inductive closure of `FLModule.rankOneUnit R σ p r hr u` (arbitrary `u : Rˣ`) under
isomorphisms and strict short exact extensions. -/
inductive FLModule.HasRankOneUnitDevissage.{u, v} {R : Type u} [CommRing R] {σ : R →+* R} {p : ℕ} :
    FLModule.{u, v} R σ p → Prop
  | zero (M : FLModule.{u, v} R σ p) [Subsingleton M.Carrier] : HasRankOneUnitDevissage M
  | rankOneUnit (M : FLModule.{u, v} R σ p) (r : ℕ) (hr : r < p - 1) (u : Rˣ)
      (e : FLModule.Iso M (FLModule.rankOneUnit R σ p r hr u)) : HasRankOneUnitDevissage M
  | ext {A E B : FLModule.{u, v} R σ p} (S : FLModule.StrictShortExact A E B)
      (hA : HasRankOneUnitDevissage A) (hB : HasRankOneUnitDevissage B) :
      HasRankOneUnitDevissage E

/-- **Right-exactness of `T_cris^*` under unit-Frobenius rank-1 dévissage.** -/
theorem TcrisHom.map_surjective_of_unitDevissage.{u, v, w}
    {R : Type u} [CommRing R] {σ : R →+* R} {p : ℕ} {G : Type w} [Group G]
    (P : FLPeriodTarget R σ p G) (hP : P.FundExactSurjUnit)
    {B : FLModule.{u, v} R σ p} (hB : FLModule.HasRankOneUnitDevissage B) :
    ∀ {A E : FLModule.{u, v} R σ p} (S : FLModule.StrictShortExact A E B),
      Function.Surjective (TcrisHom.map P S.ι) := by
  induction hB with
  | zero M =>
    intro A E S f
    have hbij : Function.Bijective S.ι.toLinearMap := by
      refine ⟨S.inj, fun e => ?_⟩
      have hker : e ∈ LinearMap.ker S.π.toLinearMap := by
        rw [LinearMap.mem_ker]
        exact Subsingleton.elim _ _
      rwa [← S.exact] at hker
    let eAE : A.Carrier ≃ₗ[R] E.Carrier := LinearEquiv.ofBijective S.ι.toLinearMap hbij
    have heAE_symm_fil : ∀ (j : ℕ) (e : E.Carrier), e ∈ E.fil j → eAE.symm e ∈ A.fil j := by
      intro j e he
      have hmem : e ∈ E.fil j ⊓ LinearMap.range S.ι.toLinearMap := ⟨he, eAE.symm e, eAE.apply_symm_apply e⟩
      rw [← S.strict_ι j] at hmem
      rcases hmem with ⟨a, ha, hae⟩
      have : eAE.symm e = a := S.inj ((eAE.apply_symm_apply e).trans hae.symm)
      rwa [this]
    refine ⟨{
      toLinearMap := f.toLinearMap.comp eAE.symm.toLinearMap
      map_fil := fun j hj => by
        rintro _ ⟨e, he, rfl⟩
        exact f.map_fil j hj ⟨eAE.symm e, heAE_symm_fil j e he, rfl⟩
      comm_divFrob := fun j hj e => by
        let a : A.Carrier := eAE.symm e.1
        have ha : a ∈ A.fil j := heAE_symm_fil j e.1 e.2
        have hιa : S.ι.toLinearMap a = e.1 := eAE.apply_symm_apply e.1
        have heq : e = ⟨S.ι.toLinearMap a, S.ι.map_fil j ⟨a, ha, rfl⟩⟩ := Subtype.ext hιa.symm
        have hdiv : E.divFrob j e = S.ι.toLinearMap (A.divFrob j ⟨a, ha⟩) := by
          rw [heq, ← S.ι.comm_divFrob j ⟨a, ha⟩]
        change f.toLinearMap (eAE.symm (E.divFrob j e)) = P.divFrob j hj ⟨f.toLinearMap a, _⟩
        rw [hdiv]
        have hsymm : eAE.symm (S.ι.toLinearMap (A.divFrob j ⟨a, ha⟩)) = A.divFrob j ⟨a, ha⟩ :=
          eAE.symm_apply_apply _
        rw [hsymm, f.comm_divFrob j hj ⟨a, ha⟩]
    }, ?_⟩
    ext a
    change f.toLinearMap (eAE.symm (S.ι.toLinearMap a)) = f.toLinearMap a
    rw [show eAE.symm (S.ι.toLinearMap a) = a from eAE.symm_apply_apply a]
  | rankOneUnit M r hr u e =>
    intro A E S
    exact TcrisHom.map_surjective_of_rankOneUnit hr u P hP (S.compIsoRight e)
  | @ext B₁ B₀ B₂ S_B _ _ ih₁ ih₂ =>
    intro A E S
    -- Pull back `0 → A → E → B₀ → 0` along `S_B.ι : B₁ → B₀` to get `0 → A → E' → B₁ → 0`,
    -- and form the quotient `0 → E' → E → B₂ → 0`.
    let S' := FLModule.pullback_strictShortExact S S_B.ι
    let E' := FLModule.pullback S S_B.ι
    let fst := FLModule.pullbackFst S S_B.ι
    have hfst_inj : Function.Injective fst.toLinearMap := by
      rintro ⟨⟨e₁, b₁⟩, h₁⟩ ⟨⟨e₂, b₂⟩, h₂⟩ he
      change e₁ = e₂ at he
      subst he
      apply Subtype.ext
      change (e₁, b₁) = (e₁, b₂)
      exact Prod.ext rfl (S_B.inj (h₁.symm.trans h₂))
    have hπ_comp_surj : Function.Surjective (FLModule.Hom.comp S_B.π S.π).toLinearMap :=
      S_B.surj.comp S.surj
    let hS_top : FLModule.StrictShortExact E' E B₂ :=
      { ι := fst
        π := FLModule.Hom.comp S_B.π S.π
        inj := hfst_inj
        surj := hπ_comp_surj
        exact := by
          ext e
          simp only [LinearMap.mem_range, LinearMap.mem_ker, FLModule.Hom.comp]
          constructor
          · rintro ⟨⟨⟨e', b₁⟩, h⟩, rfl⟩
            change S_B.π.toLinearMap (S.π.toLinearMap e') = 0
            rw [h]
            exact LinearMap.mem_ker.mp (S_B.exact ▸ ⟨b₁, rfl⟩)
          · intro he
            have hmem : S.π.toLinearMap e ∈ LinearMap.range S_B.ι.toLinearMap := by
              rw [S_B.exact]; exact he
            rcases hmem with ⟨b₁, hb₁⟩
            exact ⟨⟨(e, b₁), hb₁.symm⟩, rfl⟩
        strict_ι := fun i => by
          ext e
          simp only [Submodule.mem_map, Submodule.mem_inf, LinearMap.mem_range]
          constructor
          · rintro ⟨z, hz, rfl⟩
            exact ⟨hz.1, z, rfl⟩
          · rintro ⟨he, ⟨⟨e', b₁⟩, h⟩, rfl⟩
            change S.π.toLinearMap e' = S_B.ι.toLinearMap b₁ at h
            have hb₁_fil : S_B.ι.toLinearMap b₁ ∈ B₀.fil i ⊓ LinearMap.range S_B.ι.toLinearMap :=
              ⟨h ▸ S.π.map_fil i ⟨e', he, rfl⟩, b₁, rfl⟩
            rw [← S_B.strict_ι i] at hb₁_fil
            rcases hb₁_fil with ⟨b₁', hb₁', hb₁'_eq⟩
            have hb_eq : b₁ = b₁' := S_B.inj hb₁'_eq.symm
            exact ⟨⟨(e', b₁), h⟩, ⟨he, hb_eq ▸ hb₁'⟩, rfl⟩
        strict_π := fun i => by
          change Submodule.map (S_B.π.toLinearMap.comp S.π.toLinearMap) (E.fil i) = B₂.fil i
          rw [Submodule.map_comp, S.strict_π i, S_B.strict_π i] }
    intro f
    obtain ⟨g', hg'⟩ := ih₁ S' f
    obtain ⟨g, hg⟩ := ih₂ hS_top g'
    refine ⟨g, ?_⟩
    have hcomp : FLModule.Hom.comp hS_top.ι S'.ι = S.ι := FLModule.Hom.ext fun _ => rfl
    rw [← hcomp, TcrisHom.map_comp, hg, hg']

/-- **Short-Exactness of `T_cris^*` under unit-Frobenius rank-1 dévissage.** -/
theorem TcrisHom.shortExact_of_unitDevissage.{u, v, w}
    {R : Type u} [CommRing R] {σ : R →+* R} {p : ℕ} {G : Type w} [Group G]
    (P : FLPeriodTarget R σ p G) (hP : P.FundExactSurjUnit)
    {A E B : FLModule.{u, v} R σ p}
    (S : FLModule.StrictShortExact A E B)
    (hB : FLModule.HasRankOneUnitDevissage B) :
    Function.Injective (TcrisHom.map P S.π) ∧
    Set.range (TcrisHom.map P S.π) = {f : TcrisHom E P | TcrisHom.map P S.ι f = 0} ∧
    Function.Surjective (TcrisHom.map P S.ι) :=
  ⟨TcrisHom.map_injective_of_strictShortExact P S,
   TcrisHom.range_eq_ker_of_strictShortExact P S,
   TcrisHom.map_surjective_of_unitDevissage P hP hB S⟩

end Repair3_RankOneUnit

section Repair3_AcrisUnitSurj

variable {p : ℕ} [hp : ThePrime p]

/-- For `0 ≤ r < p - 1` and any unit `v : Acrisˣ`, `φ_r - v : Fil^r A_cris → A_cris` is
surjective modulo `p`. -/
lemma Acris.exists_divFrob_sub_unit_mul_mod_p (r : ℕ) (hr : r < p - 1)
    (v : (Acris (p := p))ˣ) (y : Acris (p := p)) :
    ∃ (x : Acris.pdFil (p := p) r) (w : Acris (p := p)),
      Acris.divFrob r (Nat.le_of_lt hr) x - (v : Acris (p := p)) * x.1 =
        y + (p : Acris (p := p)) * w := by
  set γ : Acris (p := p) := Acris.pd r (Acris.ofAinf (xi (p := p))) Acris.ofAinf_xi_mem_pdIdeal
  have hγ : γ ∈ Acris.pdFil (p := p) r := Acris.pd_xi_mem_pdFil r
  set u : Acris (p := p) := Acris.divFrob r (Nat.le_of_lt hr) ⟨γ, hγ⟩
  have hu_unit : IsUnit u := Acris.isUnit_divFrob_pd_xi r (Nat.le_of_lt hr)
  rcases hu_unit.exists_right_inv with ⟨uinv, huinv⟩
  obtain ⟨a, z₀, hz₀, hy⟩ := Acris.exists_ofAinf_add_mem_pdFil y
  obtain ⟨a', z₁, hz₁, ha'⟩ := Acris.exists_ofAinf_add_mem_pdFil (uinv * Acris.ofAinf a)
  obtain ⟨c, z₂, hz₂, hc⟩ := Acris.exists_ofAinf_add_mem_pdFil (uinv * ((v : Acris (p := p)) * γ))
  have : IsAbsIntegrallyClosed (OFlat (p := p)) := OFlat.isAbsIntegrallyClosed
  obtain ⟨b, hb⟩ : ∃ b : Ainf (p := p), frobEnd b - c * b = a' := by
    simpa only [frobEnd_eq_frobenius] using Witt.artin_schreier_witt c a'
  set z : Acris (p := p) :=
    -((v⁻¹ : (Acris (p := p))ˣ) : Acris (p := p)) * (z₀ + u * (z₁ + z₂ * Acris.ofAinf b))
  have hz_pdp : z ∈ Acris.pdFil (p := p) p :=
    Ideal.mul_mem_left _ _ (Submodule.add_mem _ hz₀
      (Ideal.mul_mem_left _ u (Submodule.add_mem _ hz₁ (Ideal.mul_mem_right _ _ hz₂))))
  have hz_r : z ∈ Acris.pdFil (p := p) r := Acris.pdFil_antitone (by omega) hz_pdp
  obtain ⟨w, hw⟩ := Acris.p_dvd_divFrob_of_mem_pdFil_p hr hz_pdp
  let x₁ : Acris.pdFil (p := p) r := ⟨γ * Acris.ofAinf b, Ideal.mul_mem_right _ _ hγ⟩
  let xz : Acris.pdFil (p := p) r := ⟨z, hz_r⟩
  refine ⟨x₁ + xz, w, ?_⟩
  have hdiv_x₁ : Acris.divFrob r (Nat.le_of_lt hr) x₁ = u * Acris.ofAinf (frobEnd b) := by
    rw [Acris.divFrob_mul_right r (Nat.le_of_lt hr) ⟨γ, hγ⟩ (Acris.ofAinf b)]
    congr 1
    exact Acris.act_ofAinf (Multiplicative.ofAdd 1, 1) b
  have hofAinf_a : Acris.ofAinf a = u * Acris.ofAinf a' + u * z₁ := by
    calc Acris.ofAinf a
        = (u * uinv) * Acris.ofAinf a := by rw [huinv, one_mul]
      _ = u * (uinv * Acris.ofAinf a) := by ring
      _ = u * (Acris.ofAinf a' + z₁) := by rw [ha']
      _ = u * Acris.ofAinf a' + u * z₁ := by ring
  have hvγ_eq : (v : Acris (p := p)) * γ = u * Acris.ofAinf c + u * z₂ := by
    calc (v : Acris (p := p)) * γ
        = (u * uinv) * ((v : Acris (p := p)) * γ) := by rw [huinv, one_mul]
      _ = u * (uinv * ((v : Acris (p := p)) * γ)) := by ring
      _ = u * (Acris.ofAinf c + z₂) := by rw [hc]
      _ = u * Acris.ofAinf c + u * z₂ := by ring
  have hvz_eq : (v : Acris (p := p)) * z = -(z₀ + u * (z₁ + z₂ * Acris.ofAinf b)) := by
    dsimp only [z]
    have hvv : (v : Acris (p := p)) * ((v⁻¹ : (Acris (p := p))ˣ) : Acris (p := p)) = 1 :=
      Units.mul_inv v
    calc (v : Acris (p := p)) *
          (-((v⁻¹ : (Acris (p := p))ˣ) : Acris (p := p)) *
            (z₀ + u * (z₁ + z₂ * Acris.ofAinf b)))
        = -(((v : Acris (p := p)) * ((v⁻¹ : (Acris (p := p))ˣ) : Acris (p := p))) *
            (z₀ + u * (z₁ + z₂ * Acris.ofAinf b))) := by ring
      _ = -(z₀ + u * (z₁ + z₂ * Acris.ofAinf b)) := by rw [hvv, one_mul]
  have hfb : Acris.ofAinf (frobEnd b) - Acris.ofAinf c * Acris.ofAinf b = Acris.ofAinf a' := by
    rw [← map_mul, ← map_sub, hb]
  change Acris.divFrob r (Nat.le_of_lt hr) (x₁ + xz) - (v : Acris (p := p)) * (x₁.1 + xz.1) =
    y + (p : Acris (p := p)) * w
  rw [map_add, hdiv_x₁, hw, mul_add, hvz_eq]
  change u * Acris.ofAinf (frobEnd b) + (p : Acris (p := p)) * w -
      ((v : Acris (p := p)) * (γ * Acris.ofAinf b) +
        -(z₀ + u * (z₁ + z₂ * Acris.ofAinf b))) =
    y + (p : Acris (p := p)) * w
  linear_combination -hy - hofAinf_a + u * hfb - hvγ_eq * Acris.ofAinf b

/-- For `0 ≤ r < p - 1`, any unit `v : Acrisˣ`, and every `n : ℕ`,
`φ_r - v : Fil^r A_cris → A_cris` is surjective modulo `p^n`. -/
lemma Acris.exists_divFrob_sub_unit_mul_mod_p_pow (r : ℕ) (hr : r < p - 1)
    (v : (Acris (p := p))ˣ) (n : ℕ) (y : Acris (p := p)) :
    ∃ (x : Acris.pdFil (p := p) r) (w : Acris (p := p)),
      Acris.divFrob r (Nat.le_of_lt hr) x - (v : Acris (p := p)) * x.1 =
        y + (p : Acris (p := p)) ^ n * w := by
  induction n with
  | zero =>
    refine ⟨0, -y, ?_⟩
    simp
  | succ n ih =>
    obtain ⟨x, w, hx⟩ := ih
    obtain ⟨d, w', hd⟩ := Acris.exists_divFrob_sub_unit_mul_mod_p r hr v (-w)
    refine ⟨x + ((p : ℤ_[p]) ^ n) • d, w', ?_⟩
    have hsmul_val : (((p : ℤ_[p]) ^ n) • d).1 = (p : Acris (p := p)) ^ n * d.1 := by
      change ((p : ℤ_[p]) ^ n) • d.1 = _
      rw [Algebra.smul_def, map_pow, map_natCast]
    have hsmul_frob : Acris.divFrob r (Nat.le_of_lt hr) (((p : ℤ_[p]) ^ n) • d) =
        (p : Acris (p := p)) ^ n * Acris.divFrob r (Nat.le_of_lt hr) d := by
      rw [map_smul, Algebra.smul_def, map_pow, map_natCast]
    change Acris.divFrob r (Nat.le_of_lt hr) (x + ((p : ℤ_[p]) ^ n) • d) -
        (v : Acris (p := p)) * (x.1 + (((p : ℤ_[p]) ^ n) • d).1) =
      y + (p : Acris (p := p)) ^ (n + 1) * w'
    rw [map_add, hsmul_frob, hsmul_val, pow_succ]
    linear_combination hx + (p : Acris (p := p)) ^ n * hd

private lemma Acris.isUnit_natCast_of_zmod_unit {n : ℕ} (hn : 0 < n) (u : (ZMod (p ^ n))ˣ) :
    IsUnit (u.val.val : Acris (p := p)) := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.out.ne_zero⟩
  have hcop_pow : Nat.Coprime u.val.val (p ^ n) := by
    have hunit : IsUnit (u.val.val : ZMod (p ^ n)) := by simp
    exact (ZMod.isUnit_iff_coprime u.val.val (p ^ n)).mp hunit
  have hcop : Nat.Coprime p u.val.val :=
    ((Nat.coprime_pow_right_iff hn u.val.val p).mp hcop_pow).symm
  obtain ⟨a, b, hab⟩ := hcop.cast (R := Acris (p := p))
  have h_u : IsUnit ((p : Acris (p := p)) * (-a) + 1) :=
    Ideal.mem_jacobson_bot.mp
      ((AcrisObj (p := p)).property.complete.le_jacobson_bot _ (Ideal.subset_span rfl)) (-a)
  refine isUnit_of_dvd_unit ⟨b, ?_⟩ h_u
  have : (a : Acris (p := p)) * p + b * (u.val.val : Acris (p := p)) = 1 := by
    simpa [mul_comm] using hab
  linear_combination -this

/-- **Unit-Frobenius Surjectivity on `A_cris / p^n`:**
For every `n : ℕ`, `0 ≤ r < p - 1`, and every unit `u : (ZMod (p ^ n))ˣ`,
`φ_r - u : Fil^r (A_cris / p^n) → A_cris / p^n` is surjective. -/
theorem AcrisModPeriodTargetZMod.fundExactSurjUnit (n : ℕ) :
    (AcrisModPeriodTargetZMod (p := p) n).FundExactSurjUnit := by
  intro r hr u y
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · let y' : AcrisMod (p := p) 0 := y
    have h10 : (1 : AcrisMod (p := p) 0) = 0 := by
      simpa using AcrisMod.natCast_p_pow_eq_zero (p := p) 0
    have hy0 : y' = 0 := by
      calc y' = (1 : AcrisMod (p := p) 0) * y' := (one_mul y').symm
        _ = (0 : AcrisMod (p := p) 0) * y' := by rw [h10]
        _ = 0 := zero_mul y'
    refine ⟨0, ?_⟩
    change AcrisMod.divFrob 0 r (Nat.le_of_lt hr) 0 -
      AcrisMod.fromZMod 0 u.val * (0 : AcrisMod (p := p) 0) = y'
    rw [map_zero, mul_zero, sub_self, hy0]
  · let v : (Acris (p := p))ˣ := (Acris.isUnit_natCast_of_zmod_unit hn u).unit
    let y' : AcrisMod (p := p) n := y
    refine (Ideal.Quotient.mk_surjective (I := Ideal.span {(p : Acris (p := p)) ^ n}) y').elim
      fun y₀ hy₀ => ?_
    obtain ⟨x₀, w, hxw⟩ := Acris.exists_divFrob_sub_unit_mul_mod_p_pow r hr v n y₀
    refine ⟨⟨AcrisMod.mk n x₀.1,
      Ideal.mem_map_of_mem (AcrisMod.mk (p := p) n).toRingHom x₀.2⟩, ?_⟩
    have hy₀' : AcrisMod.mk (p := p) n y₀ = y' := hy₀
    change AcrisMod.divFrob n r (Nat.le_of_lt hr)
        ⟨AcrisMod.mk n x₀.1, Ideal.mem_map_of_mem (AcrisMod.mk (p := p) n).toRingHom x₀.2⟩ -
        AcrisMod.fromZMod n u.val * AcrisMod.mk n x₀.1 = y'
    rw [AcrisMod.divFrob_mk, ← hy₀', AcrisMod.fromZMod_apply]
    have hmul_u : (u.val.val : AcrisMod (p := p) n) * AcrisMod.mk n x₀.1 =
        AcrisMod.mk n ((v : Acris (p := p)) * x₀.1) := by
      have hv_eq : (v : Acris (p := p)) = (u.val.val : Acris (p := p)) := rfl
      have hm := (AcrisMod.mk (p := p) n).map_mul' (u.val.val : Acris (p := p)) x₀.1
      change AcrisMod.mk n ((u.val.val : Acris (p := p)) * x₀.1) =
        AcrisMod.mk n (u.val.val : Acris (p := p)) * AcrisMod.mk n x₀.1 at hm
      rw [hv_eq, hm, map_natCast]
    rw [hmul_u]
    have hsub : AcrisMod.mk n (Acris.divFrob r (Nat.le_of_lt hr) x₀) -
        AcrisMod.mk n ((v : Acris (p := p)) * x₀.1) =
        AcrisMod.mk n (Acris.divFrob r (Nat.le_of_lt hr) x₀ - (v : Acris (p := p)) * x₀.1) :=
      (RingHom.map_sub (AcrisMod.mk (p := p) n).toRingHom _ _).symm
    have hadd : AcrisMod.mk n (y₀ + (p : Acris (p := p)) ^ n * w) =
        AcrisMod.mk n y₀ + AcrisMod.mk n ((p : Acris (p := p)) ^ n) * AcrisMod.mk n w :=
      ((AcrisMod.mk (p := p) n).map_add' y₀ ((p : Acris (p := p)) ^ n * w)).trans
        (congrArg (AcrisMod.mk n y₀ + ·)
          ((AcrisMod.mk (p := p) n).map_mul' ((p : Acris (p := p)) ^ n) w))
    have hp0 : AcrisMod.mk n ((p : Acris (p := p)) ^ n) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    calc AcrisMod.mk n (Acris.divFrob r (Nat.le_of_lt hr) x₀) -
          AcrisMod.mk n ((v : Acris (p := p)) * x₀.1)
        = AcrisMod.mk n (Acris.divFrob r (Nat.le_of_lt hr) x₀ - (v : Acris (p := p)) * x₀.1) := hsub
      _ = AcrisMod.mk n (y₀ + (p : Acris (p := p)) ^ n * w) := congrArg (AcrisMod.mk n) hxw
      _ = AcrisMod.mk n y₀ + AcrisMod.mk n ((p : Acris (p := p)) ^ n) * AcrisMod.mk n w := hadd
      _ = AcrisMod.mk n y₀ + 0 * AcrisMod.mk n w :=
            congrArg (fun t => AcrisMod.mk n y₀ + t * AcrisMod.mk n w) hp0
      _ = AcrisMod.mk n y₀ := by rw [zero_mul, add_zero]

/-- **Example:** For `2 < p`, `n ≥ 1`, and `r < p - 1`, the unit
`u = -1 ∈ (ZMod (p ^ n))ˣ` satisfies `u ≠ 1`, and for any strict short exact sequence
`0 → A → E → FLModule.rankOneUnit (ZMod (p ^ n)) (RingHom.id _) p r hr (-1) → 0`,
the restriction map `TcrisHom.map (AcrisModPeriodTargetZMod n) S.ι` is surjective. -/
theorem regression_rankOneUnit_neg_one_surjective
    (hp2 : 2 < p) {n r : ℕ} (hn : 1 ≤ n) (hr : r < p - 1)
    {A E : FLModule (ZMod (p ^ n)) (RingHom.id (ZMod (p ^ n))) p}
    (S : FLModule.StrictShortExact A E
      (FLModule.rankOneUnit (ZMod (p ^ n)) (RingHom.id (ZMod (p ^ n))) p r hr (-1))) :
    (-1 : (ZMod (p ^ n))ˣ) ≠ 1 ∧
    Function.Surjective (TcrisHom.map (AcrisModPeriodTargetZMod (p := p) n) S.ι) := by
  refine ⟨?_, TcrisHom.map_surjective_of_rankOneUnit hr (-1)
    (AcrisModPeriodTargetZMod (p := p) n) (AcrisModPeriodTargetZMod.fundExactSurjUnit n) S⟩
  intro h
  have hval : (-1 : ZMod (p ^ n)) = 1 := congrArg Units.val h
  have h2 : (2 : ZMod (p ^ n)) = 0 := by
    have := congrArg (· + (1 : ZMod (p ^ n))) hval
    simpa [one_add_one_eq_two] using this.symm
  have hdvd : p ^ n ∣ 2 := (ZMod.natCast_eq_zero_iff 2 (p ^ n)).mp (by simpa using h2)
  have hge3 : 3 ≤ p ^ n := by
    have hp3 : 3 ≤ p := by omega
    calc 3 ≤ p := hp3
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ n := Nat.pow_le_pow_right hp.out.pos hn
  have hle2 : p ^ n ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  omega

end Repair3_AcrisUnitSurj

/-! ============================================================================================
## Section 4: Local Constancy and an Example
============================================================================================ -/

section Repair4_LocalConstancy

/-- **General local constancy criterion for `TcrisHom`:**
If the stabilizer `{g : G | TcrisHom.galAction M P g f = f}` is a neighborhood of `1` in a
topological group `G`, then `g ↦ TcrisHom.galAction M P g f` is locally constant on `G`. -/
theorem TcrisHom.isLocallyConstant_of_open_stabilizer
    {R : Type*} [CommRing R] {σ : R →+* R} {p : ℕ}
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {M : FLModule R σ p} {P : FLPeriodTarget R σ p G} (f : TcrisHom M P)
    (hstab : ∀ᶠ h : G in nhds 1, TcrisHom.galAction M P h f = f) :
    IsLocallyConstant (fun g : G => TcrisHom.galAction M P g f) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  have hcont : Filter.Tendsto (fun g' : G => g⁻¹ * g') (nhds g) (nhds 1) := by
    have h1 : Filter.Tendsto (fun g' : G => g⁻¹ * g') (nhds g) (nhds (g⁻¹ * g)) :=
      tendsto_const_nhds.mul Filter.tendsto_id
    rwa [inv_mul_cancel] at h1
  filter_upwards [hcont.eventually hstab] with g' hg'
  have heq : g' = g * (g⁻¹ * g') := by group
  rw [heq, TcrisHom.galAction_mul, hg']

variable {p : ℕ} [hp : ThePrime p]

/-- **Example (Local Constancy on `tFontaine ^ r`):**
For every `n, r : ℕ`, the Galois orbit map
`g ↦ AcrisMod.galAct n g (AcrisMod.mk n (Acris.tFontaine ^ r))`
is locally constant on `Gp p`. -/
theorem AcrisMod.isLocallyConstant_galAct_tFontaine_pow (n r : ℕ) :
    IsLocallyConstant
      (fun g : Gp p => AcrisMod.galAct (p := p) n g (AcrisMod.mk n (Acris.tFontaine (p := p) ^ r))) := by
  have : Fact p.Prime := ⟨hp.out⟩
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  have hchi : Continuous (cyclotomicGp (p := p)) := continuous_cyclotomicChar p
  have hcont : Continuous (fun g' : Gp p => ((cyclotomicGp g' : ℤ_[p]) ^ r)) :=
    (Units.continuous_val.comp hchi).pow r
  have hpos : (0 : ℝ) < (p : ℝ) ^ (-(n : ℤ)) := by
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.out.pos
    positivity
  have hopen : IsOpen {x : ℤ_[p] | ‖x - (cyclotomicGp g : ℤ_[p]) ^ r‖ < (p : ℝ) ^ (-(n : ℤ))} := by
    have hball : {x : ℤ_[p] | ‖x - (cyclotomicGp g : ℤ_[p]) ^ r‖ < (p : ℝ) ^ (-(n : ℤ))} =
        Metric.ball ((cyclotomicGp g : ℤ_[p]) ^ r) ((p : ℝ) ^ (-(n : ℤ))) := by
      ext x; simp [Metric.mem_ball, dist_eq_norm]
    rw [hball]
    exact Metric.isOpen_ball
  have hmem_g : g ∈ (fun g' : Gp p => (cyclotomicGp g' : ℤ_[p]) ^ r) ⁻¹'
      {x : ℤ_[p] | ‖x - (cyclotomicGp g : ℤ_[p]) ^ r‖ < (p : ℝ) ^ (-(n : ℤ))} := by
    rw [Set.mem_preimage, Set.mem_ofPred_eq, sub_self, norm_zero]
    exact hpos
  have hnhds := (hopen.preimage hcont).mem_nhds hmem_g
  filter_upwards [hnhds] with g' hg'
  have hnorm_le : ‖(cyclotomicGp g' : ℤ_[p]) ^ r - (cyclotomicGp g : ℤ_[p]) ^ r‖ ≤ (p : ℝ) ^ (-(n : ℤ)) :=
    le_of_lt hg'
  have hdvd : (p : ℤ_[p]) ^ n ∣ (cyclotomicGp g' : ℤ_[p]) ^ r - (cyclotomicGp g : ℤ_[p]) ^ r := by
    have hmem := (PadicInt.norm_le_pow_iff_mem_span_pow
      ((cyclotomicGp g' : ℤ_[p]) ^ r - (cyclotomicGp g : ℤ_[p]) ^ r) n).mp hnorm_le
    simpa [Ideal.span_singleton_pow, Ideal.mem_span_singleton] using hmem
  have hact_eq : ∀ h : Gp p,
      AcrisMod.galAct (p := p) n h (AcrisMod.mk n (Acris.tFontaine (p := p) ^ r)) =
        ((cyclotomicGp h : ℤ_[p]) ^ r) • AcrisMod.mk n (Acris.tFontaine (p := p) ^ r) := fun h => by
    rw [AcrisMod.galAct_mk, Acris.galAct_tFontaine_pow]
    exact (AcrisMod.mk (p := p) n).toLinearMap.map_smul _ _
  rw [hact_eq g', hact_eq g, ← sub_eq_zero, ← sub_smul]
  rcases hdvd with ⟨c, hc⟩
  rw [hc, Algebra.smul_def, map_mul, map_pow, map_natCast]
  have hp0 : ((p : AcrisMod (p := p) n) ^ n) = 0 := by
    rw [← Nat.cast_pow]
    exact AcrisMod.natCast_p_pow_eq_zero (p := p) n
  rw [hp0, zero_mul, zero_mul]

/-- Local constancy of the rank-1 Fontaine–Laffaille realization element corresponding to
`tFontaine ^ r` in `TcrisHom (FLModule.rankOne (ZMod (p ^ n)) (RingHom.id _) p r hr) (AcrisModPeriodTargetZMod n)`. -/
theorem TcrisHom.isLocallyConstant_of_rankOne_tFontaine (n r : ℕ) (hr : r < p - 1) :
    let x : (AcrisModPeriodTargetZMod (p := p) n).fixedFil r hr :=
      ⟨⟨AcrisMod.mk n (Acris.tFontaine (p := p) ^ r),
        Ideal.mem_map_of_mem (AcrisMod.mk (p := p) n).toRingHom
          (Acris.tFontaine_pow_mem_pdFil r)⟩, by
        exact (AcrisMod.divFrob_mk n r (Nat.le_of_lt hr)
          ⟨Acris.tFontaine (p := p) ^ r, Acris.tFontaine_pow_mem_pdFil r⟩).trans
          (congrArg (AcrisMod.mk n) (Acris.divFrob_tFontaine_pow r (Nat.le_of_lt hr)))⟩
    let f := (TcrisHom.equivRankOne (AcrisModPeriodTargetZMod (p := p) n) r hr).symm x
    IsLocallyConstant (fun g : Gp p =>
      TcrisHom.galAction (FLModule.rankOne (ZMod (p ^ n)) (RingHom.id _) p r hr)
        (AcrisModPeriodTargetZMod (p := p) n) g f) := by
  intro x f
  have hloc := AcrisMod.isLocallyConstant_galAct_tFontaine_pow (p := p) n r
  rw [IsLocallyConstant.iff_eventually_eq] at hloc ⊢
  intro g
  filter_upwards [hloc g] with g' hg'
  ext c
  change AcrisMod.galAct n g' (f.toLinearMap c) = AcrisMod.galAct n g (f.toLinearMap c)
  have hf_eq : f.toLinearMap c = AcrisMod.fromZMod n c * AcrisMod.mk n (Acris.tFontaine (p := p) ^ r) := rfl
  rw [hf_eq]
  have hm1 := (AcrisMod.galAct (p := p) n g').map_mul'
    (AcrisMod.fromZMod n c) (AcrisMod.mk n (Acris.tFontaine (p := p) ^ r))
  have hm2 := (AcrisMod.galAct (p := p) n g).map_mul'
    (AcrisMod.fromZMod n c) (AcrisMod.mk n (Acris.tFontaine (p := p) ^ r))
  change AcrisMod.galAct n g' (AcrisMod.fromZMod n c * AcrisMod.mk n (Acris.tFontaine (p := p) ^ r)) =
    AcrisMod.galAct n g' (AcrisMod.fromZMod n c) *
      AcrisMod.galAct n g' (AcrisMod.mk n (Acris.tFontaine (p := p) ^ r)) at hm1
  change AcrisMod.galAct n g (AcrisMod.fromZMod n c * AcrisMod.mk n (Acris.tFontaine (p := p) ^ r)) =
    AcrisMod.galAct n g (AcrisMod.fromZMod n c) *
      AcrisMod.galAct n g (AcrisMod.mk n (Acris.tFontaine (p := p) ^ r)) at hm2
  rw [hm1, hm2, AcrisMod.fromZMod_apply, map_natCast, map_natCast, hg']

end Repair4_LocalConstancy

/-! ============================================================================================
## Section 5: Direct Cup-Coboundary Bridge (`RepairedFLPullbackRealization`)
============================================================================================ -/

section RepairedCupBridge

variable {p : ℕ} [ThePrime p] {Γ : Type} [Group Γ] [OverGp Γ p] [TopologicalSpace Γ]
  {O : CoeffRing p}

/-- **Fontaine–Laffaille Pullback Realization over a torsion base ring `R`:**
- Parameterized by an arbitrary commutative `ℤ_[p]`-algebra `R` (e.g. `R = ZMod (p ^ P_pair.exponent)`);
  no `Module.Projective ℤ_[p]` condition is imposed on the torsion modules.
- Supports general unit-Frobenius rank-1 dévissage (`FLModule.HasRankOneUnitDevissage C`).
- Does not assume universal local constancy over all `M : FLModule`; instead, local constancy
  is required only on the lift `w₀` in the constructed 3-step tower `T.W`. -/
structure RepairedFLPullbackRealization.{v, w}
    (R : Type) [CommRing R] [Algebra ℤ_[p] R]
    {Y L : GalLattice O Γ} (P_pair : Pairing Y L)
    (y : Γ → Y.Carrier) (x : Γ → L.Carrier)
    (P_cris : FLPeriodTarget.{0, 0, w} R (RingHom.id R) p Γ) where
  A : FLModule.{0, v} R (RingHom.id R) p
  E₁ : FLModule.{0, v} R (RingHom.id R) p
  B : FLModule.{0, v} R (RingHom.id R) p
  Y_fl : FLModule.{0, v} R (RingHom.id R) p
  E₂ : FLModule.{0, v} R (RingHom.id R) p
  C : FLModule.{0, v} R (RingHom.id R) p
  S₁ : FLModule.StrictShortExact A E₁ B
  ψ : FLModule.Hom Y_fl B
  S₂ : FLModule.StrictShortExact Y_fl E₂ C
  /-- Torsion projectivity over `R` (not `ℤ_[p]`). -/
  hprojY : ∀ i : ℕ, i < p - 1 → Module.Projective R (Y_fl.gr i)
  hprojC : ∀ i : ℕ, i < p - 1 → Module.Projective R (C.gr i)
  /-- Unit-Frobenius rank-1 dévissage on `C` (supports arbitrary `u ∈ Rˣ`). -/
  hC_dev : FLModule.HasRankOneUnitDevissage C
  /-- Identification `ℤ_p / p^m (1) ≃ T_cris^*(C)` as `ℤ_[p]`-linear `Γ`-modules
  (with `ℤ_[p]` acting via `algebraMap ℤ_[p] R`). -/
  eC : QuotSpan ((p : ℤ_[p]) ^ P_pair.exponent) ≃+ TcrisHom C P_cris
  eC_smul : ∀ (c : ℤ_[p]) (a : QuotSpan ((p : ℤ_[p]) ^ P_pair.exponent)),
    eC (c • a) = algebraMap ℤ_[p] R c • eC a
  eC_equivariant : ∀ (g : Γ) (a : QuotSpan ((p : ℤ_[p]) ^ P_pair.exponent)),
    TcrisHom.rep C P_cris g (eC a) = eC ((cyclotomicGp (toGp g)).val • a)
  /-- Realization map `Y → T_cris^*(Y_fl)` and its `ℤ_[p]`-linear lift `sE₂ : Y → T_cris^*(E₂)`. -/
  qY : Y.Carrier →+ TcrisHom Y_fl P_cris
  qY_smul : ∀ (c : ℤ_[p]) (b : Y.Carrier), qY (c • b) = algebraMap ℤ_[p] R c • qY b
  sE₂ : Y.Carrier →+ TcrisHom E₂ P_cris
  sE₂_smul : ∀ (c : ℤ_[p]) (b : Y.Carrier), sE₂ (c • b) = algebraMap ℤ_[p] R c • sE₂ b
  sE₂_proj : ∀ b : Y.Carrier, TcrisHom.mapLinear P_cris S₂.ι (sE₂ b) = qY b
  sE₂_cocycle : ∀ (g : Γ) (b : Y.Carrier),
    TcrisHom.rep E₂ P_cris g (sE₂ b) - sE₂ (Y.ρ g b) =
      TcrisHom.mapLinear P_cris S₂.π (eC (P_pair.modPairing (Y.ρ g b) (x g)))
  /-- Lift `w₁ ∈ T_cris^*(E₁ ×_B Y_fl)` realizing the extension class of `y`. -/
  w₁ : TcrisHom (FLModule.pullback S₁ ψ) P_cris
  w₁_coboundary : ∀ g : Γ,
    TcrisHom.rep (FLModule.pullback S₁ ψ) P_cris g w₁ - w₁ =
      TcrisHom.mapLinear P_cris (FLModule.pullback_strictShortExact S₁ ψ).π (qY (y g))
  /-- Local constancy of `g ↦ sE₂ (y g)`. -/
  sE₂_y_locallyConstant : IsLocallyConstant (fun g : Γ => sE₂ (y g))

/-- **Bridge from `RepairedFLPullbackRealization` to `ThreeStepGalExtension`:**
Local constancy `hloc_w₀` is required only for the single 3-step object `T.W` (not universally
over all `FLModule`s). -/
theorem exists_threeStepGalExtension_of_repairedFLRealization.{v, w}
    {R : Type} [CommRing R] [Algebra ℤ_[p] R]
    {Y L : GalLattice O Γ} (P_pair : Pairing Y L)
    {y : Γ → Y.Carrier} {x : Γ → L.Carrier}
    {P_cris : FLPeriodTarget.{0, 0, w} R (RingHom.id R) p Γ}
    (hP_cris : P_cris.FundExactSurjUnit)
    (R_fl : RepairedFLPullbackRealization.{v, w} R P_pair y x P_cris)
    (hloc_W : ∀ (T : ThreeStepFLPullbackTower R_fl.S₁ R_fl.ψ R_fl.S₂) (w₀ : TcrisHom T.W P_cris),
      TcrisHom.map P_cris T.seqLeft.ι w₀ = R_fl.w₁ →
        IsLocallyConstant (fun g : Γ => TcrisHom.rep T.W P_cris g w₀)) :
    Nonempty (ThreeStepGalExtension.{max v w} P_pair y x) := by
  obtain ⟨T⟩ := exists_threeStepFLPullbackTower R_fl.S₁ R_fl.ψ R_fl.S₂ R_fl.hprojY R_fl.hprojC
  obtain ⟨hL_inj, hL_exact, hL_surj⟩ :=
    TcrisHom.shortExact_of_unitDevissage P_cris hP_cris T.seqLeft R_fl.hC_dev
  obtain ⟨w₀, hw₀⟩ := hL_surj R_fl.w₁
  let modW : Module ℤ_[p] (TcrisHom T.W P_cris) :=
    Module.compHom (TcrisHom T.W P_cris) (algebraMap ℤ_[p] R)
  let ρW : Representation ℤ_[p] Γ (TcrisHom T.W P_cris) :=
    { toFun := fun g =>
        { toFun := fun f => TcrisHom.rep T.W P_cris g f
          map_add' := fun f₁ f₂ => (TcrisHom.rep T.W P_cris g).map_add f₁ f₂
          map_smul' := fun c f => (TcrisHom.rep T.W P_cris g).map_smul (algebraMap ℤ_[p] R c) f }
      map_one' := LinearMap.ext fun f => TcrisHom.galAction_one T.W P_cris f
      map_mul' := fun g₁ g₂ => LinearMap.ext fun f => TcrisHom.galAction_mul T.W P_cris g₁ g₂ f }
  let ιA : QuotSpan ((p : ℤ_[p]) ^ P_pair.exponent) →ₗ[ℤ_[p]] TcrisHom T.W P_cris :=
    { toFun := fun a => TcrisHom.mapLinear P_cris T.seqLeft.π (R_fl.eC a)
      map_add' := fun a b => by rw [map_add, map_add]
      map_smul' := fun c a => by
        change TcrisHom.mapLinear P_cris T.seqLeft.π (R_fl.eC (c • a)) =
          algebraMap ℤ_[p] R c • TcrisHom.mapLinear P_cris T.seqLeft.π (R_fl.eC a)
        rw [R_fl.eC_smul, map_smul] }
  have hιA_inj : Function.Injective ιA := hL_inj.comp R_fl.eC.injective
  let sB : Y.Carrier →ₗ[ℤ_[p]] TcrisHom T.W P_cris :=
    { toFun := fun b => TcrisHom.mapLinear P_cris T.seqRight.π (R_fl.sE₂ b)
      map_add' := fun a b => by rw [map_add, map_add]
      map_smul' := fun c b => by
        change TcrisHom.mapLinear P_cris T.seqRight.π (R_fl.sE₂ (c • b)) =
          algebraMap ℤ_[p] R c • TcrisHom.mapLinear P_cris T.seqRight.π (R_fl.sE₂ b)
        rw [R_fl.sE₂_smul, map_smul] }
  have hmem_range : ∀ g : Γ,
      TcrisHom.rep T.W P_cris g w₀ - w₀ - sB (y g) ∈ Set.range (TcrisHom.map P_cris T.seqLeft.π) := by
    intro g
    rw [hL_exact]
    show TcrisHom.mapLinear P_cris T.seqLeft.ι
      (TcrisHom.rep T.W P_cris g w₀ - w₀ - sB (y g)) = 0
    rw [map_sub, map_sub, TcrisHom.mapLinear_rep, TcrisHom.mapLinear_apply, hw₀,
      R_fl.w₁_coboundary g]
    change TcrisHom.mapLinear P_cris (FLModule.pullback_strictShortExact R_fl.S₁ R_fl.ψ).π
        (R_fl.qY (y g)) -
      TcrisHom.mapLinear P_cris T.seqLeft.ι
        (TcrisHom.mapLinear P_cris T.seqRight.π (R_fl.sE₂ (y g))) = 0
    rw [← TcrisHom.mapLinear_comp, T.comm_mid, TcrisHom.mapLinear_comp, R_fl.sE₂_proj, sub_self]
  choose u hu using hmem_range
  let c : Γ → QuotSpan ((p : ℤ_[p]) ^ P_pair.exponent) := fun g => R_fl.eC.symm (u g)
  have hc_eq : ∀ g : Γ, ιA (c g) = TcrisHom.rep T.W P_cris g w₀ - w₀ - sB (y g) := fun g => by
    change TcrisHom.map P_cris T.seqLeft.π (R_fl.eC (R_fl.eC.symm (u g))) = _
    rw [AddEquiv.apply_symm_apply]
    exact hu g
  have hc_loc : IsLocallyConstant c := by
    have hδ_loc : IsLocallyConstant (fun g : Γ => TcrisHom.rep T.W P_cris g w₀ - w₀ - sB (y g)) := by
      have h1 : IsLocallyConstant (fun g : Γ => TcrisHom.rep T.W P_cris g w₀) := hloc_W T w₀ hw₀
      have h2 : IsLocallyConstant (fun _ : Γ => w₀) := IsLocallyConstant.const w₀
      have h3 : IsLocallyConstant (fun g : Γ => sB (y g)) :=
        R_fl.sE₂_y_locallyConstant.comp (TcrisHom.mapLinear P_cris T.seqRight.π)
      exact (h1.sub h2).sub h3
    rw [IsLocallyConstant.iff_eventually_eq] at hδ_loc ⊢
    intro g
    filter_upwards [hδ_loc g] with g' hg'
    exact hιA_inj ((hc_eq g').trans (hg'.trans (hc_eq g).symm))
  refine ⟨{
    W := TcrisHom T.W P_cris
    module := modW
    ρW := ρW
    ιA := ιA
    ιA_inj := hιA_inj
    ιA_equivariant := fun g a => by
      change TcrisHom.rep T.W P_cris g (TcrisHom.mapLinear P_cris T.seqLeft.π (R_fl.eC a)) =
        TcrisHom.mapLinear P_cris T.seqLeft.π (R_fl.eC ((cyclotomicGp (toGp g)).val • a))
      rw [← TcrisHom.mapLinear_rep, R_fl.eC_equivariant]
    sB := sB
    sB_cocycle := fun g b => by
      change TcrisHom.rep T.W P_cris g (TcrisHom.mapLinear P_cris T.seqRight.π (R_fl.sE₂ b)) -
          TcrisHom.mapLinear P_cris T.seqRight.π (R_fl.sE₂ (Y.ρ g b)) =
        TcrisHom.mapLinear P_cris T.seqLeft.π (R_fl.eC (P_pair.modPairing (Y.ρ g b) (x g)))
      rw [← TcrisHom.mapLinear_rep, ← map_sub, R_fl.sE₂_cocycle g b,
        ← TcrisHom.mapLinear_comp, T.comm_π]
    w₀ := w₀
    c := c
    c_continuous := (hc_loc.comp (zmodPowToUnits P_pair.exponent)).continuous
    w₀_coboundary := fun g => by
      change TcrisHom.rep T.W P_cris g w₀ - w₀ = sB (y g) + ιA (c g)
      rw [hc_eq g]
      abel
  }⟩

/-- **Direct Cup-Coboundary Bridge:**
Over any torsion `ℤ_[p]`-algebra `R` (e.g. `ZMod (p ^ m)`), a `RepairedFLPullbackRealization`
with unit-Frobenius fundamental exactness `P_cris.FundExactSurjUnit` and local constancy on the
3-step tower `T.W` implies `P_pair.IsCupCoboundary y x`. -/
theorem isCupCoboundary_of_repairedFLRealization.{v, w}
    {R : Type} [CommRing R] [Algebra ℤ_[p] R]
    {Y L : GalLattice O Γ} (P_pair : Pairing Y L)
    {y : Γ → Y.Carrier} {x : Γ → L.Carrier}
    (hy_cocycle : ∀ g h : Γ, y (g * h) = y g + Y.ρ g (y h))
    (hx_cocycle : ∀ g h : Γ, x (g * h) = x g + L.ρ g (x h))
    (hdiag_cont : Continuous (fun g : Γ => zmodPowToUnits P_pair.exponent (P_pair.modPairing (y g) (x g))))
    {P_cris : FLPeriodTarget.{0, 0, w} R (RingHom.id R) p Γ}
    (hP_cris : P_cris.FundExactSurjUnit)
    (R_fl : RepairedFLPullbackRealization.{v, w} R P_pair y x P_cris)
    (hloc_W : ∀ (T : ThreeStepFLPullbackTower R_fl.S₁ R_fl.ψ R_fl.S₂) (w₀ : TcrisHom T.W P_cris),
      TcrisHom.map P_cris T.seqLeft.ι w₀ = R_fl.w₁ →
        IsLocallyConstant (fun g : Γ => TcrisHom.rep T.W P_cris g w₀)) :
    P_pair.IsCupCoboundary y x := by
  obtain ⟨ext⟩ := exists_threeStepGalExtension_of_repairedFLRealization P_pair hP_cris R_fl hloc_W
  exact isCupCoboundary_of_threeStepGalExtension P_pair hy_cocycle hx_cocycle hdiag_cont ext

/-- Canonical `ℤ_[p]`-algebra structure on `ZMod (p ^ n)` via `PadicInt.toZModPow n`. -/
@[instance_reducible]
def padicIntZModPowAlgebra (n : ℕ) : Algebra ℤ_[p] (ZMod (p ^ n)) :=
  (PadicInt.toZModPow n).toAlgebra

attribute [local instance] padicIntZModPowAlgebra

/-- **`ZMod (p ^ m)` Specialization of the Cup-Coboundary Bridge:**
uses `AcrisModPeriodTargetZMod.fundExactSurjUnit` (so no `FundExactSurj` hypothesis
is needed) and `Module.Projective (ZMod (p ^ P_pair.exponent))`. -/
theorem isCupCoboundary_of_repairedAcrisModZMod.{v}
    {Y L : GalLattice O Γ} (P_pair : Pairing Y L)
    {y : Γ → Y.Carrier} {x : Γ → L.Carrier}
    (hy_cocycle : ∀ g h : Γ, y (g * h) = y g + Y.ρ g (y h))
    (hx_cocycle : ∀ g h : Γ, x (g * h) = x g + L.ρ g (x h))
    (hdiag_cont : Continuous (fun g : Γ => zmodPowToUnits P_pair.exponent (P_pair.modPairing (y g) (x g))))
    (R_fl : RepairedFLPullbackRealization.{v, 0} (ZMod (p ^ P_pair.exponent)) P_pair y x
      ((AcrisModPeriodTargetZMod (p := p) P_pair.exponent).compGroupHom toGp))
    (hloc_W : ∀ (T : ThreeStepFLPullbackTower R_fl.S₁ R_fl.ψ R_fl.S₂)
      (w₀ : TcrisHom T.W ((AcrisModPeriodTargetZMod (p := p) P_pair.exponent).compGroupHom toGp)),
      TcrisHom.map ((AcrisModPeriodTargetZMod (p := p) P_pair.exponent).compGroupHom toGp)
          T.seqLeft.ι w₀ = R_fl.w₁ →
        IsLocallyConstant (fun g : Γ =>
          TcrisHom.rep T.W ((AcrisModPeriodTargetZMod (p := p) P_pair.exponent).compGroupHom toGp) g w₀)) :
    P_pair.IsCupCoboundary y x :=
  isCupCoboundary_of_repairedFLRealization P_pair hy_cocycle hx_cocycle hdiag_cont
    ((AcrisModPeriodTargetZMod.fundExactSurjUnit (p := p) P_pair.exponent).compGroupHom toGp)
    R_fl hloc_W

end RepairedCupBridge

end New.Congruences.FontaineLaffaille
