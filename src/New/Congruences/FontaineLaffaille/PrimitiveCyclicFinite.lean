/-
Copyright (c) 2026 Park Junhu.
SPDX-License-Identifier: Apache-2.0
-/
import New.Congruences.FontaineLaffaille.CyclicCyclicFinite

/-!
# Level-one full faithfulness and `Ext¹`-injectivity over finite fields

For a finite field `k`, `p ≥ 5`, and the period target `A_cris / p` with the action of a group
whose image is the stabilizer of the embedded residue field:

* `TcrisHom.isFullOn_and_ext1Injective_of_primitiveCyclicDevissage_finite_discharged`: fullness
  and `Ext¹`-injectivity for every pair of objects with a primitive cyclic dévissage. This is
  `TcrisHom.isFullOn_and_ext1Injective_of_primitiveCyclicDevissage_finite` with its three
  mixed-weight hypotheses supplied by `TcrisHom.unram_ext1Injective_RC_finite`,
  `TcrisHom.unram_ext1Injective_CR_finite` and `TcrisHom.unram_ext1Injective_CC_finite`.
* `TcrisHom.unram_full_faithful_and_ext1Injective_of_finitePrimitiveSplit`: finite Galois descent.
  If two finite Fontaine–Laffaille modules over `k` acquire a primitive cyclic dévissage over a
  finite extension `k'`, then the realization is faithful, full and `Ext¹`-injective on them over
  `k`. The proof is the one of
  `TcrisHom.unram_full_faithful_and_ext1Injective_of_finiteGaloisSplit`, which treats objects
  that become successive extensions of rank-one objects; only the input over `k'` changes.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1200000

namespace New.Congruences.FontaineLaffaille

open New New.Period New.Variety Ideal Submodule Nat TensorProduct

open private exists_ringHom_finiteExt_oflat flPeriodTarget_equiv tcrisEquiv_restrictEquiv
  finite_of_isFiniteLength_finiteField isFiniteLength_of_finite_carrier galoisDescent_hret
  galoisDescent_hfixed finiteField_ringEquiv_eq_pow_frobenius bcEquiv_finiteExt
  galoisDescent_conj_hom from New.Congruences.FontaineLaffaille.O1UnconditionalExt1

variable {p : ℕ} [hp : ThePrime p]

/-- **Fullness and `Ext¹`-injectivity on objects with a primitive cyclic dévissage.** For a
finite field `k` and `p ≥ 5`, the realization is full and `Ext¹`-injective on every pair of
objects with a primitive cyclic dévissage. No mixed-weight hypothesis is assumed. -/
theorem TcrisHom.isFullOn_and_ext1Injective_of_primitiveCyclicDevissage_finite_discharged.{u, w}
    (hp5 : 5 ≤ p)
    {k : Type u} [Field k] [CharP k p] [Fintype k]
    (hperf : Function.Surjective (frobenius k p))
    (ι : k →+* OFlat (p := p))
    {Γ : Type w} [Group Γ] (ψ : Γ →* Gp p)
    (hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x)
    (hψ_K0 : ∀ g : Gp p, (∀ x : k, g • ι x = ι x) → g ∈ Set.range ψ)
    {M N : FLModule.{u, u} (@WittMod p ⟨hp.out⟩ k _ 1) (@WittMod.frob p ⟨hp.out⟩ k _ _ 1) p}
    (hM : FLModule.HasPrimitiveCyclicDevissage (p := p) hperf M)
    (hN : FLModule.HasPrimitiveCyclicDevissage (p := p) hperf N) :
    let P := AcrisModUnramTarget (p := p) ι 1 ψ hfix
    TcrisHom.UnramIsFullOn P M N ∧
    TcrisHom.UnramExt1Injective.{u, u, w, 0} P M N :=
  TcrisHom.isFullOn_and_ext1Injective_of_primitiveCyclicDevissage_finite (p := p) hp5 hperf ι ψ
    hfix hψ_K0
    (fun r₁ hr₁ u₁ _ hd₂ r₂ hr₂ hprim₂ u₂ =>
      TcrisHom.unram_ext1Injective_RC_finite (p := p) hp5 hperf ι ψ hfix hψ_K0
        r₁ hr₁ u₁ hd₂ r₂ hr₂ hprim₂ u₂)
    (fun _ hd₁ r₁ hr₁ hprim₁ u₁ r₂ hr₂ u₂ =>
      TcrisHom.unram_ext1Injective_CR_finite (p := p) hp5 hperf ι ψ hfix hψ_K0
        hd₁ r₁ hr₁ hprim₁ u₁ r₂ hr₂ u₂)
    (TcrisHom.unram_ext1Injective_CC_family_finite hp5 hperf ι ψ hfix hψ_K0) hM hN

set_option maxHeartbeats 800000 in
/-- **Finite Galois descent of full faithfulness and `Ext¹`-injectivity.** Let `k'` be a finite
extension of the finite field `k`, `p ≥ 5`. Let `M`, `N` be finite Fontaine–Laffaille modules
over `k` whose base changes to `k'` have a primitive cyclic dévissage. Then, over `k`, the
realization is faithful, full and `Ext¹`-injective on `(M, N)`. -/
theorem TcrisHom.unram_full_faithful_and_ext1Injective_of_finitePrimitiveSplit.{u}
    (hp5 : 5 ≤ p)
    {k k' : Type u} [Field k] [CharP k p] [Fintype k]
    [Field k'] [CharP k' p] [Fintype k'] [Algebra k k']
    (ι : k →+* OFlat (p := p))
    {Γ : Type} [Group Γ] (ψ : Γ →* Gp p)
    (hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x)
    (hψ_K0 : ∀ g : Gp p, (∀ x : k, g • ι x = ι x) → g ∈ Set.range ψ)
    (M N : FLModule.{u, u} k (frobenius k p) p)
    (hM_fl : IsFiniteLength k M.Carrier) (hN_fl : IsFiniteLength k N.Carrier)
    (hM'_dev : letI : Fact p.Prime := ⟨hp.out⟩
      let hperf' : Function.Surjective (frobenius k' p) := Finite.surjective_of_injective (frobenius_inj k' p)
      let hσ : ∀ c : k, algebraMap k k' (frobenius k p c) = frobenius k' p (algebraMap k k' c) :=
        fun c => by simp [frobenius_def, map_pow]
      FLModule.HasPrimitiveCyclicDevissage (p := p) hperf'
        ((M.baseChange k' (frobenius k' p) hσ).restrictScalars
          (WittMod.equivModOne p hperf').toRingHom (WittMod.equivModOne_frob p hperf') hperf'))
    (hN'_dev : letI : Fact p.Prime := ⟨hp.out⟩
      let hperf' : Function.Surjective (frobenius k' p) := Finite.surjective_of_injective (frobenius_inj k' p)
      let hσ : ∀ c : k, algebraMap k k' (frobenius k p c) = frobenius k' p (algebraMap k k' c) :=
        fun c => by simp [frobenius_def, map_pow]
      FLModule.HasPrimitiveCyclicDevissage (p := p) hperf'
        ((N.baseChange k' (frobenius k' p) hσ).restrictScalars
          (WittMod.equivModOne p hperf').toRingHom (WittMod.equivModOne_frob p hperf') hperf')) :
    letI : Fact p.Prime := ⟨hp.out⟩
    let hperf : Function.Surjective (frobenius k p) := Finite.surjective_of_injective (frobenius_inj k p)
    let P := AcrisModUnramTarget (p := p) ι 1 ψ hfix
    let MW := M.restrictScalars (WittMod.equivModOne p hperf).toRingHom (WittMod.equivModOne_frob p hperf) hperf
    let NW := N.restrictScalars (WittMod.equivModOne p hperf).toRingHom (WittMod.equivModOne_frob p hperf) hperf
    Function.Injective (TcrisHom.map P (M := MW) (N := NW)) ∧
    TcrisHom.UnramIsFullOn P MW NW ∧
    TcrisHom.UnramExt1Injective.{u, u, 0, 0} P MW NW := by
  classical
  have : Fact p.Prime := ⟨hp.out⟩
  let hperf : Function.Surjective (frobenius k p) := Finite.surjective_of_injective (frobenius_inj k p)
  let hperf' : Function.Surjective (frobenius k' p) := Finite.surjective_of_injective (frobenius_inj k' p)
  let eq1 : WittMod p k 1 ≃+* k := WittMod.equivModOne p hperf
  let eq1' : WittMod p k' 1 ≃+* k' := WittMod.equivModOne p hperf'
  let P := AcrisModUnramTarget (p := p) ι 1 ψ hfix
  let MW := M.restrictScalars eq1.toRingHom (WittMod.equivModOne_frob p hperf) hperf
  let NW := N.restrictScalars eq1.toRingHom (WittMod.equivModOne_frob p hperf) hperf
  -- Extend `ι` to `ι' : k' →+* OFlat`, and define the full stabilizer subgroup `Γ' ≤ Gp p` of `ι'(k')`.
  obtain ⟨ι', hι'⟩ := exists_ringHom_finiteExt_oflat (p := p) (k' := k') ι
  let Γ' : Subgroup (Gp p) :=
    { carrier := { g : Gp p | ∀ x : k', g • ι' x = ι' x }
      mul_mem' := fun ha hb x => by rw [mul_smul, hb, ha]
      one_mem' := fun x => one_smul _ _
      inv_mem' := fun ha x => by rw [inv_smul_eq_iff, ha] }
  let ψ' : Γ' →* Gp p := Γ'.subtype
  have hfix' : ∀ (g : Γ') (x : k'), ψ' g • ι' x = ι' x := fun g x => g.2 x
  have hψ'_K0 : ∀ g : Gp p, (∀ x : k', g • ι' x = ι' x) → g ∈ Set.range ψ' := fun g hg => ⟨⟨g, hg⟩, rfl⟩
  let P' := AcrisModUnramTarget (p := p) ι' 1 ψ' hfix'
  let hσ : ∀ c : k, algebraMap k k' (frobenius k p c) = frobenius k' p (algebraMap k k' c) :=
    fun c => by simp [frobenius_def, map_pow]
  let M' := M.baseChange k' (frobenius k' p) hσ
  let N' := N.baseChange k' (frobenius k' p) hσ
  let M'W := M'.restrictScalars eq1'.toRingHom (WittMod.equivModOne_frob p hperf') hperf'
  let N'W := N'.restrictScalars eq1'.toRingHom (WittMod.equivModOne_frob p hperf') hperf'
  -- Step 1: Faithfulness over `WittMod p k 1` on finite-length modules, by
  -- `TcrisHom.map_injective_unram_unconditional`.
  have : Finite M.Carrier := finite_of_isFiniteLength_finiteField hM_fl
  have : Finite N.Carrier := finite_of_isFiniteLength_finiteField hN_fl
  have hMW_fl : IsFiniteLength (WittMod p k 1) MW.Carrier :=
    @isFiniteLength_of_finite_carrier (WittMod p k 1) _ MW.Carrier _ _ (inferInstanceAs (Finite M.Carrier))
  have hNW_fl : IsFiniteLength (WittMod p k 1) NW.Carrier :=
    @isFiniteLength_of_finite_carrier (WittMod p k 1) _ NW.Carrier _ _ (inferInstanceAs (Finite N.Carrier))
  have hFaith : Function.Injective (TcrisHom.map P (M := MW) (N := NW)) :=
    TcrisHom.map_injective_unram_unconditional hperf ι ψ hfix hMW_fl hNW_fl
  -- Step 2: Transport `P` and `P'` to period targets `Pk` (over `k`) and `Pk'` (over `k'`).
  let Pk : FLPeriodTarget.{u, 0, 0} k (frobenius k p) p Γ :=
    flPeriodTarget_equiv eq1 (WittMod.equivModOne_frob p hperf) P
  let Pk' : FLPeriodTarget.{u, 0, 0} k' (frobenius k' p) p Γ' :=
    flPeriodTarget_equiv eq1' (WittMod.equivModOne_frob p hperf') P'
  let tcrisEquivK := fun (X : FLModule.{u, u} k (frobenius k p) p) =>
    tcrisEquiv_restrictEquiv eq1 (WittMod.equivModOne_frob p hperf) hperf P X
  let tcrisEquivK' := fun (X : FLModule.{u, u} k' (frobenius k' p) p) =>
    tcrisEquiv_restrictEquiv eq1' (WittMod.equivModOne_frob p hperf') hperf' P' X
  -- Step 3: over `k'` both base changes have a primitive cyclic dévissage, so fullness and
  -- `Ext¹`-injectivity hold there.
  have hFE'W := TcrisHom.isFullOn_and_ext1Injective_of_primitiveCyclicDevissage_finite_discharged hp5 hperf' ι' ψ' hfix' hψ'_K0 hM'_dev hN'_dev
  have hFull_k' : TcrisHom.UnramIsFullOn Pk' M' N' := by
    intro α hα
    let αW : TcrisHom N'W P' →+ TcrisHom M'W P' :=
      (tcrisEquivK' M').symm.toAddMonoidHom.comp (α.comp (tcrisEquivK' N').toAddMonoidHom)
    have hαW : TcrisHom.UnramIsGaloisEquiv P' αW := fun g t => by
      ext x; exact congrArg (fun f : TcrisHom M' Pk' => f.toLinearMap x) (hα g (tcrisEquivK' N' t))
    obtain ⟨uW, huW⟩ := hFE'W.1 αW hαW
    refine ⟨{
      toLinearMap :=
        { toFun := uW.toLinearMap
          map_add' := uW.toLinearMap.map_add'
          map_smul' := fun c (x : M'.Carrier) => by
            let xW : M'W.Carrier := x
            let yW : N'W.Carrier := uW.toLinearMap xW
            let y : N'.Carrier := yW
            have h1 := uW.toLinearMap.map_smul (eq1'.symm c) xW
            have h2 : (eq1'.symm c : WittMod p k' 1) • xW = c • x := by
              change (eq1' (eq1'.symm c)) • x = c • x; rw [eq1'.apply_symm_apply]
            have h3 : (eq1'.symm c : WittMod p k' 1) • yW = c • y := by
              change (eq1' (eq1'.symm c)) • y = c • y; rw [eq1'.apply_symm_apply]
            rwa [h2, h3] at h1 }
      map_fil := uW.map_fil
      comm_divFrob := uW.comm_divFrob }, ?_⟩
    ext t x
    exact congrArg (fun f : TcrisHom M'W P' => f.toLinearMap x) (congrArg (fun psi => psi ((tcrisEquivK' N').symm t)) huW)
  have hExt_k' : TcrisHom.UnramExt1Injective.{u, u, 0, 0} Pk' M' N' := by
    intro E' S' ⟨τ', hτ'_gal, hτ'_sec⟩
    let E'W := E'.restrictScalars eq1'.toRingHom (WittMod.equivModOne_frob p hperf') hperf'
    let S'W : FLModule.StrictShortExact N'W E'W M'W :=
      { ι :=
          { toLinearMap :=
              { toFun := S'.ι.toLinearMap
                map_add' := S'.ι.toLinearMap.map_add'
                map_smul' := fun w (x : N'W.Carrier) => S'.ι.toLinearMap.map_smul (eq1' w) (x : N'.Carrier) }
            map_fil := S'.ι.map_fil
            comm_divFrob := S'.ι.comm_divFrob }
        π :=
          { toLinearMap :=
              { toFun := S'.π.toLinearMap
                map_add' := S'.π.toLinearMap.map_add'
                map_smul' := fun w (x : E'W.Carrier) => S'.π.toLinearMap.map_smul (eq1' w) (x : E'.Carrier) }
            map_fil := S'.π.map_fil
            comm_divFrob := S'.π.comm_divFrob }
        inj := S'.inj
        surj := S'.surj
        exact := by ext x; exact SetLike.ext_iff.mp S'.exact x
        strict_ι := fun i => by ext x; exact SetLike.ext_iff.mp (S'.strict_ι i) x
        strict_π := fun i => by ext x; exact SetLike.ext_iff.mp (S'.strict_π i) x }
    let τ'W : TcrisHom E'W P' →+ TcrisHom M'W P' :=
      (tcrisEquivK' M').symm.toAddMonoidHom.comp (τ'.comp (tcrisEquivK' E').toAddMonoidHom)
    have hτ'W_gal : TcrisHom.UnramIsGaloisEquiv P' τ'W := fun g t => by
      ext x; exact congrArg (fun f : TcrisHom M' Pk' => f.toLinearMap x) (hτ'_gal g (tcrisEquivK' E' t))
    have hτ'W_sec : ∀ f : TcrisHom M'W P', τ'W (TcrisHom.map P' S'W.π f) = f := fun f => by
      ext x; exact congrArg (fun h : TcrisHom M' Pk' => h.toLinearMap x) (hτ'_sec (tcrisEquivK' M' f))
    obtain ⟨sW, hsW⟩ := hFE'W.2 E'W S'W ⟨τ'W, hτ'W_gal, hτ'W_sec⟩
    refine ⟨{
      toLinearMap :=
        { toFun := sW.toLinearMap
          map_add' := sW.toLinearMap.map_add'
          map_smul' := fun c (x : M'.Carrier) => by
            let xW : M'W.Carrier := x
            let yW : E'W.Carrier := sW.toLinearMap xW
            let y : E'.Carrier := yW
            have h1 := sW.toLinearMap.map_smul (eq1'.symm c) xW
            have h2 : (eq1'.symm c : WittMod p k' 1) • xW = c • x := by
              change (eq1' (eq1'.symm c)) • x = c • x; rw [eq1'.apply_symm_apply]
            have h3 : (eq1'.symm c : WittMod p k' 1) • yW = c • y := by
              change (eq1' (eq1'.symm c)) • y = c • y; rw [eq1'.apply_symm_apply]
            rwa [h2, h3] at h1 }
      map_fil := sW.map_fil
      comm_divFrob := sW.comm_divFrob }, FLModule.Hom.ext fun x =>
        congrArg (fun f : FLModule.Hom M'W M'W => f.toLinearMap x) hsW⟩
  -- Step 4: Set up Finite Galois Descent data for `k ↪ k'` with `H = (k' ≃ₐ[k] k')`.
  let H := k' ≃ₐ[k] k'
  let act : H →* (k' ≃ₐ[k] k') := MonoidHom.id H
  have hret : ∃ ρ : k' →ₗ[k] k, ρ 1 = 1 := galoisDescent_hret
  have hfixed : ∀ (X : FLModule.{u, u} k (frobenius k p) p) (z : k' ⊗[k] X.Carrier),
      (∀ h : H, LinearMap.rTensor X.Carrier (act h).toLinearMap z = z) →
        ∃ y : X.Carrier, (1 : k') ⊗ₜ[k] y = z := fun X z hz =>
    galoisDescent_hfixed (p := p) X z hz
  obtain ⟨frobG, hfrobG_frob⟩ := (isLocalGalois_padic (p := p)).frobenius_spec.1
  have hfrobG : IsFrob (intQpBar p) p frobG := by simpa [Selmer.residueCard_padic] using hfrobG_frob
  have hlift_H : ∀ h : H, ∃ γ : Γ, ∀ x : k', (ψ γ) • ι' x = ι' (h x) := by
    intro h
    obtain ⟨m, hm⟩ := finiteField_ringEquiv_eq_pow_frobenius (p := p) h.toRingEquiv
    have hg_act : ∀ x : k', (frobG ^ m) • ι' x = ι' (h x) := fun x => by
      rw [isFrob_pow_smul_oflat_of_finite_field ι' hfrobG m x, ← hm x]; rfl
    have hg_fix : ∀ a : k, (frobG ^ m) • ι a = ι a := fun a => by
      rw [← hι' a, hg_act (algebraMap k k' a), h.commutes, hι' a]
    obtain ⟨γ, hγ⟩ := hψ_K0 (frobG ^ m) hg_fix
    exact ⟨γ, fun x => by rw [hγ]; exact hg_act x⟩
  let bcEquiv := fun (X : FLModule.{u, u} k (frobenius k p) p) =>
    bcEquiv_finiteExt (p := p) ι ι' hι' ψ hfix ψ' hfix' hσ X
  have hbc_symm_one : ∀ (X : FLModule.{u, u} k (frobenius k p) p) (t : TcrisHom X Pk) (x : X.Carrier),
      ((bcEquiv X).symm t).toLinearMap ((1 : k') ⊗ₜ[k] x) = t.toLinearMap x := fun X t x =>
    congrArg (fun f : TcrisHom X Pk => f.toLinearMap x) ((bcEquiv X).apply_symm_apply t)
  have hconj_general := fun (X Y : FLModule.{u, u} k (frobenius k p) p) (h : H)
      (u' : FLModule.Hom (X.baseChange k' (frobenius k' p) hσ) (Y.baseChange k' (frobenius k' p) hσ)) =>
    galoisDescent_conj_hom (p := p) ι ι' hι' ψ hfix ψ' hfix' hσ hlift_H X Y h u'
  -- Step 5: Deduce `UnramIsFullOn Pk M N` via `TcrisHom.full_faithful_of_galoisDescent`.
  have hFaith_k' : Function.Injective (TcrisHom.map Pk' (M := M') (N := N')) := by
    intro u₁ u₂ heq
    have : Finite M'.Carrier := Module.finite_of_finite k'
    have : Finite N'.Carrier := Module.finite_of_finite k'
    have hM'W_fl : IsFiniteLength (WittMod p k' 1) M'W.Carrier :=
      @isFiniteLength_of_finite_carrier (WittMod p k' 1) _ M'W.Carrier _ _ (inferInstanceAs (Finite M'.Carrier))
    have hN'W_fl : IsFiniteLength (WittMod p k' 1) N'W.Carrier :=
      @isFiniteLength_of_finite_carrier (WittMod p k' 1) _ N'W.Carrier _ _ (inferInstanceAs (Finite N'.Carrier))
    have hinjW := TcrisHom.map_injective_unram_unconditional hperf' ι' ψ' hfix' hM'W_fl hN'W_fl
    let u₁W : FLModule.Hom M'W N'W :=
      { toLinearMap :=
          { toFun := u₁.toLinearMap
            map_add' := u₁.toLinearMap.map_add'
            map_smul' := fun w (x : M'W.Carrier) => u₁.toLinearMap.map_smul (eq1' w) (x : M'.Carrier) }
        map_fil := u₁.map_fil
        comm_divFrob := u₁.comm_divFrob }
    let u₂W : FLModule.Hom M'W N'W :=
      { toLinearMap :=
          { toFun := u₂.toLinearMap
            map_add' := u₂.toLinearMap.map_add'
            map_smul' := fun w (x : M'W.Carrier) => u₂.toLinearMap.map_smul (eq1' w) (x : M'.Carrier) }
        map_fil := u₂.map_fil
        comm_divFrob := u₂.comm_divFrob }
    have huW : u₁W = u₂W := hinjW (by
      ext t x
      exact congrArg (fun f : TcrisHom M' Pk' => f.toLinearMap x)
        (congrArg (fun psi => psi (tcrisEquivK' N' t)) heq))
    exact FLModule.Hom.ext fun x => congrArg (fun f : FLModule.Hom M'W N'W => f.toLinearMap x) huW
  have hFull_k : TcrisHom.UnramIsFullOn Pk M N := by
    let HomGal := { α : TcrisHom N Pk →+ TcrisHom M Pk // TcrisHom.UnramIsGaloisEquiv Pk α }
    let HomGal' := { α' : TcrisHom N' Pk' →+ TcrisHom M' Pk' // TcrisHom.UnramIsGaloisEquiv Pk' α' }
    let mapR : FLModule.Hom M N → HomGal := fun u => ⟨TcrisHom.map Pk u, fun _ _ => by ext _; rfl⟩
    let mapR' : FLModule.Hom M' N' → HomGal' := fun u' => ⟨TcrisHom.map Pk' u', fun _ _ => by ext _; rfl⟩
    let bcHom : HomGal → HomGal' := fun ⟨α, hα⟩ =>
      ⟨(bcEquiv M).symm.toAddMonoidHom.comp (α.comp (bcEquiv N).toAddMonoidHom), fun g' t' => by
        obtain ⟨γ, hγ⟩ := hψ_K0 (ψ' g') (fun a => by rw [← hι' a]; exact g'.2 (algebraMap k k' a))
        ext z
        induction z using TensorProduct.inductionOn with
        | tmul c x =>
          have h1 : c ⊗ₜ[k] x = c • ((1 : k') ⊗ₜ[k] x) := by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
          rw [h1, map_smul, map_smul]
          congr 1
          have hgal_t : bcEquiv N (TcrisHom.galAction N' Pk' g' t') = TcrisHom.galAction N Pk γ (bcEquiv N t') := by
            ext y; change AcrisMod.galAct (p := p) 1 (ψ' g') _ = AcrisMod.galAct (p := p) 1 (ψ γ) _; rw [hγ]; rfl
          change ((bcEquiv M).symm (α (bcEquiv N (TcrisHom.galAction N' Pk' g' t')))).toLinearMap ((1 : k') ⊗ₜ[k] x) =
            AcrisMod.galAct (p := p) 1 (ψ' g') (((bcEquiv M).symm (α (bcEquiv N t'))).toLinearMap ((1 : k') ⊗ₜ[k] x))
          rw [hbc_symm_one, hbc_symm_one, hgal_t, hα γ (bcEquiv N t')]
          change AcrisMod.galAct (p := p) 1 (ψ γ) _ = AcrisMod.galAct (p := p) 1 (ψ' g') _; rw [hγ]
        | add z₁ z₂ hz₁ hz₂ => rw [map_add, map_add, hz₁, hz₂]⟩
    have hbij := TcrisHom.full_faithful_of_galoisDescent k' (frobenius k' p) hσ act hret (hfixed N)
      mapR mapR' bcHom
      (fun u => Subtype.ext (by
        ext t' z
        induction z using TensorProduct.inductionOn with
        | tmul c x =>
          have h1 : c ⊗ₜ[k] x = c • ((1 : k') ⊗ₜ[k] x) := by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
          rw [h1, map_smul, map_smul]
          congr 1
          change t'.toLinearMap ((1 : k') ⊗ₜ[k] u.toLinearMap x) =
            ((bcEquiv M).symm (TcrisHom.map Pk u (bcEquiv N t'))).toLinearMap ((1 : k') ⊗ₜ[k] x)
          rw [hbc_symm_one]; rfl
        | add z₁ z₂ hz₁ hz₂ => rw [map_add, map_add, hz₁, hz₂]))
      (fun ⟨α₁, _⟩ ⟨α₂, _⟩ h => Subtype.ext (by
        ext t x
        let a₁ : AcrisMod (p := p) 1 := (α₁ t).toLinearMap x
        let a₂ : AcrisMod (p := p) 1 := (α₂ t).toLinearMap x
        have h1 : (id (((bcEquiv M).symm (α₁ (bcEquiv N ((bcEquiv N).symm t)))).toLinearMap ((1 : k') ⊗ₜ[k] x)) : AcrisMod (p := p) 1) =
            (id (((bcEquiv M).symm (α₂ (bcEquiv N ((bcEquiv N).symm t)))).toLinearMap ((1 : k') ⊗ₜ[k] x)) : AcrisMod (p := p) 1) :=
          congrArg (fun psi : HomGal' => (id ((psi.1 ((bcEquiv N).symm t)).toLinearMap ((1 : k') ⊗ₜ[k] x)) : AcrisMod (p := p) 1)) h
        have hL : (id (((bcEquiv M).symm (α₁ (bcEquiv N ((bcEquiv N).symm t)))).toLinearMap ((1 : k') ⊗ₜ[k] x)) : AcrisMod (p := p) 1) = a₁ := by
          rw [(bcEquiv N).apply_symm_apply]; exact hbc_symm_one M (α₁ t) x
        have hR : (id (((bcEquiv M).symm (α₂ (bcEquiv N ((bcEquiv N).symm t)))).toLinearMap ((1 : k') ⊗ₜ[k] x)) : AcrisMod (p := p) 1) = a₂ := by
          rw [(bcEquiv N).apply_symm_apply]; exact hbc_symm_one M (α₂ t) x
        exact hL.symm.trans (h1.trans hR)))
      (fun h u' => by
        obtain ⟨u'h, hu'h_act, hu'h_map⟩ := hconj_general M N h u'
        exact ⟨u'h, hu'h_act, fun ⟨α, hα⟩ heq => Subtype.ext (hu'h_map α hα (congrArg Subtype.val heq))⟩)
      ⟨fun u₁ u₂ heq => hFaith_k' (congrArg Subtype.val heq),
       fun ⟨α', hα'⟩ => by obtain ⟨u', hu'⟩ := hFull_k' α' hα'; exact ⟨u', Subtype.ext hu'⟩⟩
    intro α hα
    obtain ⟨u, hu⟩ := hbij.2 ⟨α, hα⟩
    exact ⟨u, congrArg Subtype.val hu⟩
  -- Step 6: Deduce `UnramExt1Injective Pk M N` via `TcrisHom.unram_ext1Injective_of_galoisDescent`.
  have hExt_k : TcrisHom.UnramExt1Injective.{u, u, 0, 0} Pk M N := by
    refine TcrisHom.unram_ext1Injective_of_galoisDescent k' (frobenius k' p) hσ act Pk Pk'
      hret hfixed (fun E S ⟨τ, hτ_gal, hτ_sec⟩ => ?_) hExt_k' hFull_k'
    let S' := S.baseChangeField k' (frobenius k' p) hσ
    let τ' : TcrisHom (E.baseChange k' (frobenius k' p) hσ) Pk' →+ TcrisHom M' Pk' :=
      (bcEquiv M).symm.toAddMonoidHom.comp (τ.comp (bcEquiv E).toAddMonoidHom)
    have hE_fl : IsFiniteLength k E.Carrier := by
      have hlen := S.length_eq
      have hN_top : Module.length k N.Carrier ≠ ⊤ := Module.length_ne_top_iff.mpr hN_fl
      have hM_top : Module.length k M.Carrier ≠ ⊤ := Module.length_ne_top_iff.mpr hM_fl
      exact Module.length_ne_top_iff.mp (by rw [hlen]; exact WithTop.add_ne_top.mpr ⟨hN_top, hM_top⟩)
    have : Finite E.Carrier := finite_of_isFiniteLength_finiteField hE_fl
    have : Finite (E.baseChange k' (frobenius k' p) hσ).Carrier := Module.finite_of_finite k'
    have : Finite M'.Carrier := Module.finite_of_finite k'
    let E'W := (E.baseChange k' (frobenius k' p) hσ).restrictScalars eq1'.toRingHom (WittMod.equivModOne_frob p hperf') hperf'
    have hE'W_fl : IsFiniteLength (WittMod p k' 1) E'W.Carrier :=
      @isFiniteLength_of_finite_carrier (WittMod p k' 1) _ E'W.Carrier _ _
        (inferInstanceAs (Finite (E.baseChange k' (frobenius k' p) hσ).Carrier))
    have hM'W_fl : IsFiniteLength (WittMod p k' 1) M'W.Carrier :=
      @isFiniteLength_of_finite_carrier (WittMod p k' 1) _ M'W.Carrier _ _ (inferInstanceAs (Finite M'.Carrier))
    refine ⟨S', τ', rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
    · intro g' t'
      obtain ⟨γ, hγ⟩ := hψ_K0 (ψ' g') (fun a => by rw [← hι' a]; exact g'.2 (algebraMap k k' a))
      ext z
      induction z using TensorProduct.inductionOn with
      | tmul c x =>
        have h1 : c ⊗ₜ[k] x = c • ((1 : k') ⊗ₜ[k] x) := by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rw [h1, map_smul, map_smul]
        congr 1
        have hgal_t : bcEquiv E (TcrisHom.galAction _ Pk' g' t') = TcrisHom.galAction E Pk γ (bcEquiv E t') := by
          ext y; change AcrisMod.galAct (p := p) 1 (ψ' g') _ = AcrisMod.galAct (p := p) 1 (ψ γ) _; rw [hγ]; rfl
        change ((bcEquiv M).symm (τ (bcEquiv E (TcrisHom.galAction _ Pk' g' t')))).toLinearMap ((1 : k') ⊗ₜ[k] x) =
          AcrisMod.galAct (p := p) 1 (ψ' g') (((bcEquiv M).symm (τ (bcEquiv E t'))).toLinearMap ((1 : k') ⊗ₜ[k] x))
        rw [hbc_symm_one, hbc_symm_one, hgal_t, hτ_gal γ (bcEquiv E t')]
        change AcrisMod.galAct (p := p) 1 (ψ γ) _ = AcrisMod.galAct (p := p) 1 (ψ' g') _; rw [hγ]
      | add z₁ z₂ hz₁ hz₂ => rw [map_add, map_add, hz₁, hz₂]
    · intro f
      ext z
      induction z using TensorProduct.inductionOn with
      | tmul c x =>
        have h1 : c ⊗ₜ[k] x = c • ((1 : k') ⊗ₜ[k] x) := by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rw [h1, map_smul, map_smul]
        congr 1
        change ((bcEquiv M).symm (τ (TcrisHom.map Pk S.π (bcEquiv M f)))).toLinearMap ((1 : k') ⊗ₜ[k] x) =
          (bcEquiv M f).toLinearMap x
        rw [hbc_symm_one, hτ_sec]
      | add z₁ z₂ hz₁ hz₂ => rw [map_add, map_add, hz₁, hz₂]
    · intro f
      let E'W := (E.baseChange k' (frobenius k' p) hσ).restrictScalars eq1'.toRingHom (WittMod.equivModOne_frob p hperf') hperf'
      let S'W : FLModule.StrictShortExact N'W E'W M'W :=
        { ι :=
            { toLinearMap :=
                { toFun := S'.ι.toLinearMap
                  map_add' := S'.ι.toLinearMap.map_add'
                  map_smul' := fun w (x : N'W.Carrier) => S'.ι.toLinearMap.map_smul (eq1' w) (x : N'.Carrier) }
              map_fil := S'.ι.map_fil
              comm_divFrob := S'.ι.comm_divFrob }
          π :=
            { toLinearMap :=
                { toFun := S'.π.toLinearMap
                  map_add' := S'.π.toLinearMap.map_add'
                  map_smul' := fun w (x : E'W.Carrier) => S'.π.toLinearMap.map_smul (eq1' w) (x : (E.baseChange k' (frobenius k' p) hσ).Carrier) }
              map_fil := S'.π.map_fil
              comm_divFrob := S'.π.comm_divFrob }
          inj := S'.inj
          surj := S'.surj
          exact := by ext x; exact SetLike.ext_iff.mp S'.exact x
          strict_ι := fun i => by ext x; exact SetLike.ext_iff.mp (S'.strict_ι i) x
          strict_π := fun i => by ext x; exact SetLike.ext_iff.mp (S'.strict_π i) x }
      have hsurjW := TcrisHom.map_surjective_unram_unconditional hperf' ι' ψ' hfix' hM'W_fl S'W
      obtain ⟨gW, hgW⟩ := hsurjW ((tcrisEquivK' N').symm f)
      refine ⟨tcrisEquivK' _ gW, ?_⟩
      ext x
      exact congrArg (fun h : TcrisHom N'W P' => h.toLinearMap x) hgW
    · intro u₁ u₂ heq
      have hinjW := TcrisHom.map_injective_unram_unconditional hperf' ι' ψ' hfix' hM'W_fl hE'W_fl
      let u₁W : FLModule.Hom M'W E'W :=
        { toLinearMap :=
            { toFun := u₁.toLinearMap
              map_add' := fun (x y : M'W.Carrier) => u₁.toLinearMap.map_add (x : M'.Carrier) (y : M'.Carrier)
              map_smul' := fun w (x : M'W.Carrier) => u₁.toLinearMap.map_smul (eq1' w) (x : M'.Carrier) }
          map_fil := u₁.map_fil
          comm_divFrob := u₁.comm_divFrob }
      let u₂W : FLModule.Hom M'W E'W :=
        { toLinearMap :=
            { toFun := u₂.toLinearMap
              map_add' := fun (x y : M'W.Carrier) => u₂.toLinearMap.map_add (x : M'.Carrier) (y : M'.Carrier)
              map_smul' := fun w (x : M'W.Carrier) => u₂.toLinearMap.map_smul (eq1' w) (x : M'.Carrier) }
          map_fil := u₂.map_fil
          comm_divFrob := u₂.comm_divFrob }
      have huW : u₁W = u₂W := hinjW (by
        ext t x
        exact congrArg (fun f : TcrisHom M' Pk' => f.toLinearMap x)
          (congrArg (fun psi => psi (tcrisEquivK' _ t)) heq))
      exact FLModule.Hom.ext fun x => congrArg (fun f : FLModule.Hom M'W E'W => f.toLinearMap x) huW
    · intro h s'
      obtain ⟨s'h, hs'h_act, hs'h_map⟩ := hconj_general M E h s'
      exact ⟨s'h, hs'h_act, fun heq => hs'h_map τ hτ_gal heq⟩
  -- Step 7: Transport `hFull_k` and `hExt_k` back from `(Pk, M, N)` to `(P, MW, NW)`.
  refine ⟨hFaith, ?_, ?_⟩
  · intro α hα
    let αK : TcrisHom N Pk →+ TcrisHom M Pk :=
      (tcrisEquivK M).toAddMonoidHom.comp (α.comp (tcrisEquivK N).symm.toAddMonoidHom)
    have hαK : TcrisHom.UnramIsGaloisEquiv Pk αK := fun g t => by
      ext x; exact congrArg (fun f : TcrisHom MW P => f.toLinearMap x) (hα g ((tcrisEquivK N).symm t))
    obtain ⟨uK, huK⟩ := hFull_k αK hαK
    refine ⟨{
      toLinearMap :=
        { toFun := uK.toLinearMap
          map_add' := uK.toLinearMap.map_add'
          map_smul' := fun w (x : MW.Carrier) => uK.toLinearMap.map_smul (eq1 w) (x : M.Carrier) }
      map_fil := uK.map_fil
      comm_divFrob := uK.comm_divFrob }, ?_⟩
    ext t x
    exact congrArg (fun f : TcrisHom M Pk => f.toLinearMap x) (congrArg (fun psi => psi (tcrisEquivK N t)) huK)
  · intro EW SW ⟨τW, hτW_gal, hτW_sec⟩
    let EK : FLModule.{u, u} k (frobenius k p) p :=
      EW.restrictScalars eq1.symm.toRingHom (fun c => by
        apply eq1.injective
        change eq1 (eq1.symm (frobenius k p c)) = eq1 (WittMod.frob p k 1 (eq1.symm c))
        rw [eq1.apply_symm_apply, WittMod.equivModOne_frob p hperf, eq1.apply_symm_apply])
        (WittMod.frobEquiv p hperf 1).surjective
    let SK : FLModule.StrictShortExact N EK M :=
      { ι :=
          { toLinearMap :=
              { toFun := SW.ι.toLinearMap
                map_add' := SW.ι.toLinearMap.map_add'
                map_smul' := fun c (x : N.Carrier) => by
                  let xW : NW.Carrier := x
                  have h1 := SW.ι.toLinearMap.map_smul (eq1.symm c) xW
                  have h2 : (eq1.symm c : WittMod p k 1) • xW = c • x := by
                    change (eq1 (eq1.symm c)) • x = c • x; rw [eq1.apply_symm_apply]
                  rwa [h2] at h1 }
            map_fil := SW.ι.map_fil
            comm_divFrob := SW.ι.comm_divFrob }
        π :=
          { toLinearMap :=
              { toFun := SW.π.toLinearMap
                map_add' := SW.π.toLinearMap.map_add'
                map_smul' := fun c (x : EK.Carrier) => by
                  let xW : EW.Carrier := x
                  let yW : MW.Carrier := SW.π.toLinearMap xW
                  let y : M.Carrier := yW
                  have h1 := SW.π.toLinearMap.map_smul (eq1.symm c) xW
                  have h2 : (eq1.symm c : WittMod p k 1) • yW = c • y := by
                    change (eq1 (eq1.symm c)) • y = c • y; rw [eq1.apply_symm_apply]
                  rwa [h2] at h1 }
            map_fil := SW.π.map_fil
            comm_divFrob := SW.π.comm_divFrob }
        inj := SW.inj
        surj := SW.surj
        exact := by ext x; exact SetLike.ext_iff.mp SW.exact x
        strict_ι := fun i => by ext x; exact SetLike.ext_iff.mp (SW.strict_ι i) x
        strict_π := fun i => by ext x; exact SetLike.ext_iff.mp (SW.strict_π i) x }
    let tcrisEW : TcrisHom EW P ≃+ TcrisHom EK Pk :=
      { toFun := fun t =>
          { toLinearMap :=
              { toFun := t.toLinearMap
                map_add' := t.toLinearMap.map_add'
                map_smul' := fun c (x : EK.Carrier) => t.toLinearMap.map_smul (eq1.symm c) (x : EW.Carrier) }
            map_fil := fun i hi => by rintro _ ⟨x, hx, rfl⟩; exact t.map_fil i hi ⟨x, hx, rfl⟩
            comm_divFrob := fun i hi x => t.comm_divFrob i hi x }
        invFun := fun t =>
          { toLinearMap :=
              { toFun := t.toLinearMap
                map_add' := t.toLinearMap.map_add'
                map_smul' := fun w (x : EW.Carrier) => by
                  let xK : EK.Carrier := x
                  let tx : P.Carrier := t.toLinearMap xK
                  have h1 := t.toLinearMap.map_smul (eq1 w) xK
                  change t.toLinearMap ((eq1.symm (eq1 w) : WittMod p k 1) • x) =
                    (eq1.symm (eq1 w) : WittMod p k 1) • tx at h1
                  rwa [eq1.symm_apply_apply] at h1 }
            map_fil := fun i hi => by rintro _ ⟨x, hx, rfl⟩; exact t.map_fil i hi ⟨x, hx, rfl⟩
            comm_divFrob := fun i hi x => t.comm_divFrob i hi x }
        left_inv := fun _ => by ext _; rfl
        right_inv := fun _ => by ext _; rfl
        map_add' := fun _ _ => by ext _; rfl }
    let τK : TcrisHom EK Pk →+ TcrisHom M Pk :=
      (tcrisEquivK M).toAddMonoidHom.comp (τW.comp tcrisEW.symm.toAddMonoidHom)
    have hτK_gal : TcrisHom.UnramIsGaloisEquiv Pk τK := fun g t => by
      ext x; exact congrArg (fun f : TcrisHom MW P => f.toLinearMap x) (hτW_gal g (tcrisEW.symm t))
    have hτK_sec : ∀ f : TcrisHom M Pk, τK (TcrisHom.map Pk SK.π f) = f := fun f => by
      ext x; exact congrArg (fun h : TcrisHom MW P => h.toLinearMap x) (hτW_sec ((tcrisEquivK M).symm f))
    obtain ⟨sK, hsK⟩ := hExt_k EK SK ⟨τK, hτK_gal, hτK_sec⟩
    refine ⟨{
      toLinearMap :=
        { toFun := sK.toLinearMap
          map_add' := sK.toLinearMap.map_add'
          map_smul' := fun w (x : MW.Carrier) => by
            let xK : M.Carrier := x
            let yW : EW.Carrier := sK.toLinearMap xK
            have h1 := sK.toLinearMap.map_smul (eq1 w) xK
            change sK.toLinearMap ((eq1 w) • xK) = (eq1.symm (eq1 w) : WittMod p k 1) • yW at h1
            rwa [eq1.symm_apply_apply] at h1 }
      map_fil := sK.map_fil
      comm_divFrob := sK.comm_divFrob }, FLModule.Hom.ext fun x =>
        congrArg (fun f : FLModule.Hom M M => f.toLinearMap x) hsK⟩

end New.Congruences.FontaineLaffaille
