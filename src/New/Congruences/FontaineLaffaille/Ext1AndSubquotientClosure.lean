/-
Copyright (c) 2026 Park Junhu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Park Junhu
-/
import New.Congruences.FontaineLaffaille.GeneralUnramifiedFullFaithfulness
import New.Congruences.FontaineLaffaille.PrescribedLatticeRealization

/-!
# Simple-to-Simple `Ext¹` Injectivity, General Full Faithfulness, and Essential-Image Subquotient Closure
(Fontaine–Laffaille 1982, §§5–6, Lemmes 6.4–6.5 & Theorem 6.1(b–c))

This module contains the full-faithfulness and subquotient-closure results of
Fontaine–Laffaille (1982), §§5–6:

1. **General Unramified Fullness & `Ext¹` Propagation and Galois Descent:**
   - `TcrisHom.unram_full_of_strictShortExact_left` (via `FLModule.pushout_strictShortExact`, dual
     to `TcrisHom.unram_full_of_strictShortExact_right` over arbitrary `(R, σ, q)`).
   - `TcrisHom.unram_ext1Injective_of_strictShortExact_left` and
     `TcrisHom.unram_ext1Injective_of_strictShortExact_right` (dévissage propagation of
     `UnramExt1Injective` in both variables over arbitrary `(R, σ, q)`).
   - `TcrisHom.unram_ext1Injective_of_galoisDescent`: Galois descent of `UnramExt1Injective` from
     any flat splitting extension `R ↪ R'` via `FLModule.Hom.galoisDescent`.

2. **Simple-to-Simple `UnramExt1Injective` & General Full Faithfulness on `HasCyclicSimpleDevissage`:**
   - `UnramExt1Injective` for `FLModule.rankOneUnit` over `(WittMod p k 1, WittMod.frob)`
     when `s < r` (for arbitrary perfect field `k` and arbitrary units `u₁, u₂`), when `r = s` and
     `z ↦ u₁ σ(z) - u₂ z` is surjective, and for all `0 ≤ r ≤ s < p - 1` and arbitrary unit
     `u : (WittMod p (ZMod p) 1)ˣ` over `ZMod p` (lifting `Acris.p_dvd_of_divFrob_sub_self_mod_p_le`).
   - `TcrisHom.unram_ext1Injective_pi_of_rankOneUnit` and cyclic-simple `UnramExt1Injective` via
     `cyclicSimple_baseChange_iso_pi_rankOneUnit` + `unram_ext1Injective_of_galoisDescent`.
   - `TcrisHom.full_faithful_unram_of_cyclicSimpleDevissage` (general full faithfulness on
     `HasCyclicSimpleDevissage`, without assuming `HasTorsionRankOneDevissage`) and lift to
     `UnramCoeffRing`.

3. **Essential-Image Subquotient Closure (Fontaine–Laffaille 1982, Theorem 6.1(c)):**
   - `FLModule.StrictSubmodule` over arbitrary `(R, σ, q)` with `toFLModule`, `quotientFL`,
     `strictShortExact`, `bot`, `top`, `mapStrict`, `comapStrict`, and the bridge
     `toStrictFLSubmodule` to `PrescribedLatticeRealization.StrictFLSubmodule`.
   - `TcrisHom.subquotient_closure_of_strictShortExact`: Fontaine–Laffaille §6.5 inductive step
     lifting any `Γ`-stable submodule `W ⊆ T_cris^*(M, P)` to a strict FL submodule `K ⊆ M` via
     `UnramExt1Injective` and `UnramIsFullOn`.
   - `TcrisHom.subquotient_closure_of_cyclicSimpleDevissage` and
     `TcrisHom.subquotient_closure_of_torsionDevissage`.
   - Connection to `PrescribedLatticeRealization.pulledBackAcrisIntegralLift_evalL_bijective`:
     `exists_pulledBackAcrisIntegralLift_evalL_bijective_of_subquotientClosure`.

4. **Examples:**
   - Extended `FLModule.irredRankTwoModP` example and a nontrivial rank-2/rank-3 extension
     subquotient-closure example.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000

namespace New.Congruences.FontaineLaffaille

open New New.Period New.Variety Ideal Submodule Nat TensorProduct

/-! ============================================================================================
## Section 1: General Unramified Fullness & `Ext¹` Propagation and Galois Descent
============================================================================================ -/

section GeneralUnramPropagation

/-- Helper: `TcrisHom.galAction` preserves addition. -/
lemma TcrisHom.galAction_add {R : Type*} [CommRing R] {σ : R →+* R} {q : ℕ}
    {Γ : Type*} [Group Γ] (X : FLModule R σ q) (P : FLPeriodTarget R σ q Γ)
    (g : Γ) (t₁ t₂ : TcrisHom X P) :
    TcrisHom.galAction X P g (t₁ + t₂) =
      TcrisHom.galAction X P g t₁ + TcrisHom.galAction X P g t₂ := by
  ext x
  change P.galAct g (t₁.toLinearMap x + t₂.toLinearMap x) =
    P.galAct g (t₁.toLinearMap x) + P.galAct g (t₂.toLinearMap x)
  exact map_add (P.galAct g) _ _

/-- Helper: `TcrisHom.galAction` preserves subtraction. -/
lemma TcrisHom.galAction_sub {R : Type*} [CommRing R] {σ : R →+* R} {q : ℕ}
    {Γ : Type*} [Group Γ] (X : FLModule R σ q) (P : FLPeriodTarget R σ q Γ)
    (g : Γ) (t₁ t₂ : TcrisHom X P) :
    TcrisHom.galAction X P g (t₁ - t₂) =
      TcrisHom.galAction X P g t₁ - TcrisHom.galAction X P g t₂ :=
  eq_sub_of_add_eq (by rw [← TcrisHom.galAction_add, sub_add_cancel])

/-- Helper: `TcrisHom.galAction` preserves `0`. -/
lemma TcrisHom.galAction_zero {R : Type*} [CommRing R] {σ : R →+* R} {q : ℕ}
    {Γ : Type*} [Group Γ] (X : FLModule R σ q) (P : FLPeriodTarget R σ q Γ)
    (g : Γ) :
    TcrisHom.galAction X P g 0 = 0 := by
  ext x
  change P.galAct g 0 = 0
  exact map_zero (P.galAct g)

/-- Helper: `TcrisHom.galAction` preserves negation. -/
lemma TcrisHom.galAction_neg {R : Type*} [CommRing R] {σ : R →+* R} {q : ℕ}
    {Γ : Type*} [Group Γ] (X : FLModule R σ q) (P : FLPeriodTarget R σ q Γ)
    (g : Γ) (t : TcrisHom X P) :
    TcrisHom.galAction X P g (-t) = -(TcrisHom.galAction X P g t) := by
  have h := TcrisHom.galAction_sub X P g 0 t
  rwa [TcrisHom.galAction_zero, zero_sub, zero_sub] at h

/-- Helper: `TcrisHom.map P (FLModule.Hom.id M)` is the identity. -/
lemma TcrisHom.map_id_apply {R : Type*} [CommRing R] {σ : R →+* R} {q : ℕ}
    {Γ : Type*} [Group Γ] (P : FLPeriodTarget R σ q Γ) (M : FLModule R σ q)
    (t : TcrisHom M P) :
    TcrisHom.map P (FLModule.Hom.id M) t = t := by
  ext x; rfl

/-- Helper: `TcrisHom.map P S.π` is injective for any strict short exact sequence `S`. -/
lemma TcrisHom.map_π_injective {R : Type*} [CommRing R] {σ : R →+* R} {q : ℕ}
    {Γ : Type*} [Group Γ] (P : FLPeriodTarget R σ q Γ)
    {A E B : FLModule R σ q} (S : FLModule.StrictShortExact A E B) :
    Function.Injective (TcrisHom.map P S.π) := by
  intro f₁ f₂ h
  ext b
  obtain ⟨e, rfl⟩ := S.surj b
  exact congrArg (fun t : TcrisHom E P => t.toLinearMap e) h

/-- Helper: `ker (TcrisHom.map P S.ι) = range (TcrisHom.map P S.π)` for any strict short exact
sequence `S` over arbitrary `(R, σ, q)`. -/
lemma TcrisHom.map_ι_eq_zero_iff_exists_π {R : Type*} [CommRing R] {σ : R →+* R} {q : ℕ}
    {Γ : Type*} [Group Γ] (P : FLPeriodTarget R σ q Γ)
    {A E B : FLModule R σ q} (S : FLModule.StrictShortExact A E B)
    (g : TcrisHom E P) :
    TcrisHom.map P S.ι g = 0 ↔ ∃ h : TcrisHom B P, TcrisHom.map P S.π h = g := by
  classical
  constructor
  · intro hg0
    have hker : LinearMap.range S.ι.toLinearMap ≤ LinearMap.ker g.toLinearMap := by
      rintro _ ⟨a, rfl⟩
      exact congrArg (fun t : TcrisHom A P => t.toLinearMap a) hg0
    let hLin : B.Carrier →ₗ[R] P.Carrier :=
      { toFun := fun b => g.toLinearMap (S.surj b).choose
        map_add' := fun b₁ b₂ => by
          have hd : (S.surj (b₁ + b₂)).choose - ((S.surj b₁).choose + (S.surj b₂).choose) ∈
              LinearMap.range S.ι.toLinearMap := by
            rw [S.exact, LinearMap.mem_ker, map_sub, map_add, (S.surj _).choose_spec,
              (S.surj _).choose_spec, (S.surj _).choose_spec, sub_self]
          have h := LinearMap.mem_ker.mp (hker hd)
          rw [map_sub, map_add, sub_eq_zero] at h; exact h
        map_smul' := fun c b => by
          have hd : (S.surj (c • b)).choose - c • (S.surj b).choose ∈
              LinearMap.range S.ι.toLinearMap := by
            rw [S.exact, LinearMap.mem_ker, map_sub, map_smul, (S.surj _).choose_spec,
              (S.surj _).choose_spec, sub_self]
          have h := LinearMap.mem_ker.mp (hker hd)
          rw [map_sub, map_smul, sub_eq_zero] at h; exact h }
    have hhLin_π : ∀ e : E.Carrier, hLin (S.π.toLinearMap e) = g.toLinearMap e := fun e => by
      have hd : (S.surj (S.π.toLinearMap e)).choose - e ∈ LinearMap.range S.ι.toLinearMap := by
        rw [S.exact, LinearMap.mem_ker, map_sub, (S.surj _).choose_spec, sub_self]
      have h := LinearMap.mem_ker.mp (hker hd)
      rw [map_sub, sub_eq_zero] at h; exact h
    let h : TcrisHom B P :=
      { toLinearMap := hLin
        map_fil := fun i hi => by
          rintro _ ⟨b, hb, rfl⟩
          rw [← S.strict_π i] at hb
          rcases hb with ⟨e, he, rfl⟩
          rw [hhLin_π e]
          exact g.map_fil i hi ⟨e, he, rfl⟩
        comm_divFrob := fun i hi b => by
          have hb : b.1 ∈ Submodule.map S.π.toLinearMap (E.fil i) := by
            rw [S.strict_π i]; exact b.2
          rcases hb with ⟨e, he, hbe⟩
          have hb_eq : b = ⟨S.π.toLinearMap e, S.π.map_fil i ⟨e, he, rfl⟩⟩ := Subtype.ext hbe.symm
          conv_lhs => rw [hb_eq, ← S.π.comm_divFrob i ⟨e, he⟩]
          rw [hhLin_π (E.divFrob i ⟨e, he⟩)]
          have hsub : (⟨hLin b.1, by
              rw [← hbe, hhLin_π e]; exact g.map_fil i hi ⟨e, he, rfl⟩⟩ : P.fil i) =
              ⟨g.toLinearMap e, g.map_fil i hi ⟨e, he, rfl⟩⟩ :=
            Subtype.ext ((congrArg hLin hbe.symm).trans (hhLin_π e))
          change g.toLinearMap (E.divFrob i ⟨e, he⟩) = P.divFrob i hi _
          rw [g.comm_divFrob i hi ⟨e, he⟩]
          congr 1; exact hsub.symm }
    exact ⟨h, by ext e; exact hhLin_π e⟩
  · rintro ⟨h, rfl⟩
    ext a
    have h0 : S.π.toLinearMap (S.ι.toLinearMap a) = 0 :=
      LinearMap.mem_ker.mp (S.exact ▸ ⟨a, rfl⟩)
    change h.toLinearMap (S.π.toLinearMap (S.ι.toLinearMap a)) = 0
    rw [h0, map_zero]

/-- **General Pushout / 5-Lemma Fullness Propagation on the Source (over arbitrary `(R, σ, q)`):**
Given a strict short exact sequence `S : StrictShortExact A E B`, if `UnramIsFullOn P A N`,
`UnramIsFullOn P B N`, and `UnramExt1Injective P B N` hold, then `UnramIsFullOn P E N` holds. -/
theorem TcrisHom.unram_full_of_strictShortExact_left.{u, v, w, wP}
    {R : Type u} [CommRing R] {σ : R →+* R} {q : ℕ} {Γ : Type w} [Group Γ]
    (P : FLPeriodTarget.{u, w, wP} R σ q Γ)
    {A E B N : FLModule.{u, v} R σ q}
    (S : FLModule.StrictShortExact A E B)
    (hFullA : TcrisHom.UnramIsFullOn P A N)
    (hFullB : TcrisHom.UnramIsFullOn P B N)
    (hExt1 : TcrisHom.UnramExt1Injective P B N) :
    TcrisHom.UnramIsFullOn P E N := by
  classical
  intro α hαG
  have hSE_inj : Function.Injective (TcrisHom.map P S.π) := TcrisHom.map_π_injective P S
  have hSE_exact : ∀ g : TcrisHom E P,
      TcrisHom.map P S.ι g = 0 ↔ ∃ h : TcrisHom B P, TcrisHom.map P S.π h = g :=
    TcrisHom.map_ι_eq_zero_iff_exists_π P S
  -- Step 1: Restrict `α` along `T(S.ι)` to get `uA : Hom A N` with `T(uA) = T(S.ι) ∘ α`.
  let αA : TcrisHom N P →+ TcrisHom A P := (TcrisHom.map P S.ι).comp α
  have hαAG : TcrisHom.UnramIsGaloisEquiv P αA := fun g f => by
    change TcrisHom.map P S.ι (α (TcrisHom.galAction N P g f)) = _
    rw [hαG g f, TcrisHom.map_galAction]; rfl
  obtain ⟨uA, huA⟩ := hFullA αA hαAG
  -- Step 2: Form the pushout `E' = N ⊕_A E` and show `S' : 0 → N → E' → B → 0` is Galois-split.
  let E' := FLModule.pushout S uA
  let S' := FLModule.pushout_strictShortExact S uA
  let inr : FLModule.Hom E E' := FLModule.pushoutInr S uA
  have hcomm_po : FLModule.Hom.comp inr S.ι = FLModule.Hom.comp S'.ι uA :=
    FLModule.pushout_comm S uA
  have hπ_po : FLModule.Hom.comp S'.π inr = S.π := FLModule.pushout_π_inr S uA
  have hex_y : ∀ h : TcrisHom E' P,
      ∃ y : TcrisHom B P, TcrisHom.map P S.π y = TcrisHom.map P inr h - α (TcrisHom.map P S'.ι h) := by
    intro h
    apply (hSE_exact _).mp
    rw [map_sub, ← TcrisHom.map_comp, hcomm_po, TcrisHom.map_comp]
    have huA_h : TcrisHom.map P uA (TcrisHom.map P S'.ι h) =
        TcrisHom.map P S.ι (α (TcrisHom.map P S'.ι h)) :=
      congrArg (fun F : TcrisHom N P →+ TcrisHom A P => F (TcrisHom.map P S'.ι h)) huA
    rw [huA_h, sub_self]
  let τFun : TcrisHom E' P → TcrisHom B P := fun h => (hex_y h).choose
  have hτ_spec : ∀ h : TcrisHom E' P,
      TcrisHom.map P S.π (τFun h) = TcrisHom.map P inr h - α (TcrisHom.map P S'.ι h) :=
    fun h => (hex_y h).choose_spec
  let τ : TcrisHom E' P →+ TcrisHom B P :=
    { toFun := τFun
      map_zero' := hSE_inj (by rw [hτ_spec, map_zero, map_zero, map_zero, map_zero, sub_self])
      map_add' := fun h₁ h₂ => hSE_inj (by
        rw [map_add, hτ_spec, hτ_spec, hτ_spec, map_add, map_add, map_add]; abel) }
  have hτ_gal : TcrisHom.UnramIsGaloisEquiv P τ := fun gamma h => by
    apply hSE_inj
    rw [TcrisHom.map_galAction]
    change TcrisHom.map P S.π (τFun (TcrisHom.galAction E' P gamma h)) =
      TcrisHom.galAction E P gamma (TcrisHom.map P S.π (τFun h))
    rw [hτ_spec, hτ_spec, TcrisHom.map_galAction, TcrisHom.map_galAction, hαG gamma,
      TcrisHom.galAction_sub]
  have hτ_sec : ∀ f : TcrisHom B P, τ (TcrisHom.map P S'.π f) = f := fun f => by
    apply hSE_inj
    change TcrisHom.map P S.π (τFun (TcrisHom.map P S'.π f)) = TcrisHom.map P S.π f
    rw [hτ_spec, ← TcrisHom.map_comp, hπ_po]
    have h0 : TcrisHom.map P S'.ι (TcrisHom.map P S'.π f) = 0 :=
      (TcrisHom.map_ι_eq_zero_iff_exists_π P S' _).mpr ⟨f, rfl⟩
    rw [h0, map_zero, sub_zero]
  -- Step 3: Split `S'` via `hExt1`, take retraction `r : E' → N`, set `u₁ = r ∘ inr`.
  obtain ⟨σs, hσs⟩ := hExt1 E' S' ⟨τ, hτ_gal, hτ_sec⟩
  obtain ⟨r, hr⟩ := S'.retractionOfSplits σs hσs
  let u₁ : FLModule.Hom E N := FLModule.Hom.comp r inr
  have hu₁_ι : FLModule.Hom.comp u₁ S.ι = uA := by
    apply FLModule.Hom.ext
    intro a
    have h1 := congrArg (fun u : FLModule.Hom A E' => r.toLinearMap (u.toLinearMap a)) hcomm_po
    have h2 := congrArg (fun u : FLModule.Hom N N => u.toLinearMap (uA.toLinearMap a)) hr
    exact h1.trans h2
  -- Step 4: `β = α - T(u₁)` lands in `ker T(S.ι) = range T(S.π)`, giving `γ : T(N) → T(B)`.
  let β : TcrisHom N P →+ TcrisHom E P := α - TcrisHom.map P u₁
  have hex_γ : ∀ g : TcrisHom N P, ∃ y : TcrisHom B P, TcrisHom.map P S.π y = β g := by
    intro g
    apply (hSE_exact _).mp
    change TcrisHom.map P S.ι (α g - TcrisHom.map P u₁ g) = 0
    rw [map_sub, ← TcrisHom.map_comp, hu₁_ι]
    have huA_g : TcrisHom.map P uA g = TcrisHom.map P S.ι (α g) :=
      congrArg (fun F : TcrisHom N P →+ TcrisHom A P => F g) huA
    rw [huA_g, sub_self]
  let γFun : TcrisHom N P → TcrisHom B P := fun g => (hex_γ g).choose
  have hγ_spec : ∀ g : TcrisHom N P, TcrisHom.map P S.π (γFun g) = β g :=
    fun g => (hex_γ g).choose_spec
  let γ : TcrisHom N P →+ TcrisHom B P :=
    { toFun := γFun
      map_zero' := hSE_inj (by rw [hγ_spec, map_zero, map_zero])
      map_add' := fun g₁ g₂ => hSE_inj (by rw [map_add, hγ_spec, hγ_spec, hγ_spec, map_add]) }
  have hγG : TcrisHom.UnramIsGaloisEquiv P γ := fun gamma g => by
    apply hSE_inj
    rw [TcrisHom.map_galAction]
    change TcrisHom.map P S.π (γFun (TcrisHom.galAction N P gamma g)) =
      TcrisHom.galAction E P gamma (TcrisHom.map P S.π (γFun g))
    rw [hγ_spec, hγ_spec]
    change α (TcrisHom.galAction N P gamma g) - TcrisHom.map P u₁ (TcrisHom.galAction N P gamma g) =
      TcrisHom.galAction E P gamma (α g - TcrisHom.map P u₁ g)
    rw [hαG gamma g, TcrisHom.map_galAction, TcrisHom.galAction_sub]
  obtain ⟨uB, huB⟩ := hFullB γ hγG
  refine ⟨FLModule.Hom.add u₁ (FLModule.Hom.comp uB S.π), ?_⟩
  ext g x
  have hadd : TcrisHom.map P (FLModule.Hom.add u₁ (FLModule.Hom.comp uB S.π)) g =
      TcrisHom.map P u₁ g + TcrisHom.map P S.π (TcrisHom.map P uB g) := by
    ext y
    change g.toLinearMap (u₁.toLinearMap y + uB.toLinearMap (S.π.toLinearMap y)) =
      g.toLinearMap (u₁.toLinearMap y) + g.toLinearMap (uB.toLinearMap (S.π.toLinearMap y))
    exact map_add g.toLinearMap _ _
  rw [hadd, huB, show TcrisHom.map P S.π (γ g) = β g from hγ_spec g]
  change (TcrisHom.map P u₁ g + (α g - TcrisHom.map P u₁ g)).toLinearMap x = (α g).toLinearMap x
  rw [add_sub_cancel]

/-- Transport `UnramIsFullOn` along isomorphisms on both arguments. -/
lemma TcrisHom.unram_isFullOn_of_iso {R : Type*} [CommRing R] {σ : R →+* R} {q : ℕ}
    {Γ : Type*} [Group Γ] (P : FLPeriodTarget R σ q Γ)
    {M M' N N' : FLModule R σ q}
    (eM : FLModule.Iso M M') (eN : FLModule.Iso N N')
    (hFull : TcrisHom.UnramIsFullOn P M' N') :
    TcrisHom.UnramIsFullOn P M N := by
  intro α hαG
  let α' : TcrisHom N' P →+ TcrisHom M' P :=
    (TcrisHom.map P eM.inv).comp (α.comp (TcrisHom.map P eN.hom))
  have hα'G : TcrisHom.UnramIsGaloisEquiv P α' := fun g f => by
    change TcrisHom.map P eM.inv (α (TcrisHom.map P eN.hom (TcrisHom.galAction N' P g f))) = _
    rw [TcrisHom.map_galAction, hαG g, TcrisHom.map_galAction]; rfl
  obtain ⟨u', hu'⟩ := hFull α' hα'G
  refine ⟨FLModule.Hom.comp eN.inv (FLModule.Hom.comp u' eM.hom), ?_⟩
  ext f x
  have h1 : TcrisHom.map P (FLModule.Hom.comp eN.inv (FLModule.Hom.comp u' eM.hom)) f =
      TcrisHom.map P eM.hom (TcrisHom.map P u' (TcrisHom.map P eN.inv f)) := by
    rw [TcrisHom.map_comp, TcrisHom.map_comp]
  rw [h1, hu']
  change (TcrisHom.map P eM.hom (TcrisHom.map P eM.inv (α (TcrisHom.map P eN.hom (TcrisHom.map P eN.inv f))))).toLinearMap x =
    (α f).toLinearMap x
  rw [← TcrisHom.map_comp, eM.inv_hom, ← TcrisHom.map_comp, eN.inv_hom,
    TcrisHom.map_id_apply, TcrisHom.map_id_apply]

/-- Transport `UnramExt1Injective` along isomorphisms on both arguments. -/
lemma TcrisHom.unram_ext1Injective_of_iso.{u, v, w, wP}
    {R : Type u} [CommRing R] {σ : R →+* R} {q : ℕ}
    {Γ : Type w} [Group Γ] (P : FLPeriodTarget.{u, w, wP} R σ q Γ)
    {M M' A A' : FLModule.{u, v} R σ q}
    (eM : FLModule.Iso M M') (eA : FLModule.Iso A A')
    (hExt : TcrisHom.UnramExt1Injective P M' A') :
    TcrisHom.UnramExt1Injective P M A := by
  intro E S ⟨τ, hτG, hτ_sec⟩
  let eA_symm : FLModule.Iso A' A := ⟨eA.inv, eA.hom, eA.inv_hom, eA.hom_inv⟩
  let S' : FLModule.StrictShortExact A' E M' := (S.compIsoLeft eA_symm).compIsoRight eM
  let τ' : TcrisHom E P →+ TcrisHom M' P := (TcrisHom.map P eM.inv).comp τ
  have hτ'G : TcrisHom.UnramIsGaloisEquiv P τ' := fun g f => by
    change TcrisHom.map P eM.inv (τ (TcrisHom.galAction E P g f)) = _
    rw [hτG g f, TcrisHom.map_galAction]; rfl
  have hτ'_sec : ∀ f : TcrisHom M' P, τ' (TcrisHom.map P S'.π f) = f := fun f => by
    change TcrisHom.map P eM.inv (τ (TcrisHom.map P (FLModule.Hom.comp eM.hom S.π) f)) = f
    rw [TcrisHom.map_comp, hτ_sec, ← TcrisHom.map_comp, eM.hom_inv, TcrisHom.map_id_apply]
  obtain ⟨σ', hσ'⟩ := hExt E S' ⟨τ', hτ'G, hτ'_sec⟩
  refine ⟨FLModule.Hom.comp σ' eM.hom, ?_⟩
  apply FLModule.Hom.ext
  intro x
  have h1 := congrArg (fun u : FLModule.Hom M' M' => eM.inv.toLinearMap (u.toLinearMap (eM.hom.toLinearMap x))) hσ'
  have h2 := congrArg (fun u : FLModule.Hom M M => u.toLinearMap (S.π.toLinearMap (σ'.toLinearMap (eM.hom.toLinearMap x)))) eM.inv_hom
  have h3 := congrArg (fun u : FLModule.Hom M M => u.toLinearMap x) eM.inv_hom
  exact h2.symm.trans (h1.trans h3)

/-- `UnramIsFullOn` holds trivially when the source is `Subsingleton`. -/
lemma TcrisHom.unram_isFullOn_of_subsingleton_left {R : Type*} [CommRing R] {σ : R →+* R} {q : ℕ}
    {Γ : Type*} [Group Γ] (P : FLPeriodTarget R σ q Γ)
    {M N : FLModule R σ q} (hM : Subsingleton M.Carrier) :
    TcrisHom.UnramIsFullOn P M N := by
  intro α _
  refine ⟨FLModule.Hom.zero M N, ?_⟩
  ext f x
  have hx : x = 0 := hM.elim x 0
  rw [hx, map_zero, map_zero]

/-- `UnramIsFullOn` holds trivially when the target is `Subsingleton`. -/
lemma TcrisHom.unram_isFullOn_of_subsingleton_right {R : Type*} [CommRing R] {σ : R →+* R} {q : ℕ}
    {Γ : Type*} [Group Γ] (P : FLPeriodTarget R σ q Γ)
    {M N : FLModule R σ q} (hN : Subsingleton N.Carrier) :
    TcrisHom.UnramIsFullOn P M N := by
  intro α _
  refine ⟨FLModule.Hom.zero M N, ?_⟩
  ext f x
  have hf : f = 0 := by
    ext y
    have hy : y = 0 := hN.elim y 0
    rw [hy, map_zero]; rfl
  rw [hf, map_zero, map_zero]

/-- `UnramExt1Injective` holds trivially when the quotient is `Subsingleton`. -/
lemma TcrisHom.unram_ext1Injective_of_subsingleton_left.{u, v, w, wP}
    {R : Type u} [CommRing R] {σ : R →+* R} {q : ℕ}
    {Γ : Type w} [Group Γ] (P : FLPeriodTarget.{u, w, wP} R σ q Γ)
    {M A : FLModule.{u, v} R σ q} (hM : Subsingleton M.Carrier) :
    TcrisHom.UnramExt1Injective P M A := by
  intro E S _
  exact ⟨FLModule.Hom.zero M E, FLModule.Hom.ext fun x => hM.elim _ _⟩

/-- `UnramExt1Injective` holds trivially when the submodule is `Subsingleton`. -/
lemma TcrisHom.unram_ext1Injective_of_subsingleton_right.{u, v, w, wP}
    {R : Type u} [CommRing R] {σ : R →+* R} {q : ℕ}
    {Γ : Type w} [Group Γ] (P : FLPeriodTarget.{u, w, wP} R σ q Γ)
    {M A : FLModule.{u, v} R σ q} (hA : Subsingleton A.Carrier) :
    TcrisHom.UnramExt1Injective P M A := by
  classical
  intro E S _
  have hπ_inj : Function.Injective S.π.toLinearMap := by
    intro e₁ e₂ h
    have hker : e₁ - e₂ ∈ LinearMap.range S.ι.toLinearMap :=
      S.exact.symm ▸ LinearMap.mem_ker.mpr (by rw [map_sub, h, sub_self])
    rcases hker with ⟨a, ha⟩
    have ha0 : a = 0 := hA.elim a 0
    rw [ha0, map_zero] at ha
    exact sub_eq_zero.mp ha.symm
  let eEquiv : E.Carrier ≃ₗ[R] M.Carrier := LinearEquiv.ofBijective S.π.toLinearMap ⟨hπ_inj, S.surj⟩
  refine ⟨{
    toLinearMap := eEquiv.symm.toLinearMap
    map_fil := fun i => by
      rintro _ ⟨m, hm, rfl⟩
      rw [← S.strict_π i] at hm
      rcases hm with ⟨e, he, rfl⟩
      have heq : eEquiv.symm (S.π.toLinearMap e) = e := eEquiv.symm_apply_apply e
      change eEquiv.symm (S.π.toLinearMap e) ∈ E.fil i
      rw [heq]; exact he
    comm_divFrob := fun i x => by
      have hπ_symm : ∀ m : M.Carrier, S.π.toLinearMap (eEquiv.symm m) = m :=
        fun m => eEquiv.apply_symm_apply m
      apply hπ_inj
      change S.π.toLinearMap (eEquiv.symm (M.divFrob i x)) =
        S.π.toLinearMap (E.divFrob i ⟨eEquiv.symm x.1, _⟩)
      rw [hπ_symm, S.π.comm_divFrob]
      congr 1; exact Subtype.ext (hπ_symm x.1).symm
  }, FLModule.Hom.ext fun x => eEquiv.apply_symm_apply x⟩

/-- **General Dévissage Propagation of `UnramExt1Injective` in the Second Variable (Submodule):**
Given `SA : StrictShortExact A₁ A A₂` over arbitrary `(R, σ, q)`, if `TcrisHom (-, P)` is exact
on strict short exact sequences with quotient `M`, and `UnramIsFullOn P M A₂`,
`UnramExt1Injective P M A₁`, and `UnramExt1Injective P M A₂` hold, then
`UnramExt1Injective P M A` holds. -/
theorem TcrisHom.unram_ext1Injective_of_strictShortExact_right.{u, v, w, wP}
    {R : Type u} [CommRing R] {σ : R →+* R} {q : ℕ}
    {Γ : Type w} [Group Γ] (P : FLPeriodTarget.{u, w, wP} R σ q Γ)
    {M A₁ A A₂ : FLModule.{u, v} R σ q}
    (SA : FLModule.StrictShortExact A₁ A A₂)
    (hSA_surj : Function.Surjective (TcrisHom.map P SA.ι))
    (hM_surj : ∀ {X E : FLModule.{u, v} R σ q} (S : FLModule.StrictShortExact X E M),
      Function.Surjective (TcrisHom.map P S.ι))
    (hFull₂ : TcrisHom.UnramIsFullOn P M A₂)
    (hExt₁ : TcrisHom.UnramExt1Injective P M A₁)
    (hExt₂ : TcrisHom.UnramExt1Injective P M A₂) :
    TcrisHom.UnramExt1Injective P M A := by
  classical
  intro E S ⟨τ, hτG, hτ_sec⟩
  -- Step 1: Push out `S` along `SA.π` to get `S₂ : 0 → A₂ → E₂ → M → 0` and split it.
  let E₂ := FLModule.pushout S SA.π
  let S₂ := FLModule.pushout_strictShortExact S SA.π
  let inr : FLModule.Hom E E₂ := FLModule.pushoutInr S SA.π
  have hcomm_po : FLModule.Hom.comp inr S.ι = FLModule.Hom.comp S₂.ι SA.π :=
    FLModule.pushout_comm S SA.π
  have hπ_po : FLModule.Hom.comp S₂.π inr = S.π := FLModule.pushout_π_inr S SA.π
  have hS₂_exact := TcrisHom.map_ι_eq_zero_iff_exists_π P S₂
  have hS₂_surj : Function.Surjective (TcrisHom.map P S₂.ι) := hM_surj S₂
  let τ₂ : TcrisHom E₂ P →+ TcrisHom M P := τ.comp (TcrisHom.map P inr)
  have hτ₂G : TcrisHom.UnramIsGaloisEquiv P τ₂ := fun g f => by
    change τ (TcrisHom.map P inr (TcrisHom.galAction E₂ P g f)) = _
    rw [TcrisHom.map_galAction, hτG g]; rfl
  have hτ₂_sec : ∀ f : TcrisHom M P, τ₂ (TcrisHom.map P S₂.π f) = f := fun f => by
    change τ (TcrisHom.map P inr (TcrisHom.map P S₂.π f)) = f
    rw [← TcrisHom.map_comp, hπ_po, hτ_sec]
  obtain ⟨σ₂, hσ₂⟩ := hExt₂ E₂ S₂ ⟨τ₂, hτ₂G, hτ₂_sec⟩
  -- Step 2: Adjust `σ₂` using `hFull₂` so `T(σ₂') = τ₂ = τ ∘ T(inr)`.
  let diff : TcrisHom E₂ P →+ TcrisHom M P := τ₂ - TcrisHom.map P σ₂
  have hdiff_π : ∀ f : TcrisHom M P, diff (TcrisHom.map P S₂.π f) = 0 := fun f => by
    change τ₂ (TcrisHom.map P S₂.π f) - TcrisHom.map P σ₂ (TcrisHom.map P S₂.π f) = 0
    rw [hτ₂_sec f, ← TcrisHom.map_comp, hσ₂, TcrisHom.map_id_apply, sub_self]
  let δFun : TcrisHom A₂ P → TcrisHom M P := fun f => diff (hS₂_surj f).choose
  have hδ_val : ∀ {f : TcrisHom A₂ P} {g : TcrisHom E₂ P},
      TcrisHom.map P S₂.ι g = f → δFun f = diff g := by
    intro f g hg
    obtain ⟨z, hz⟩ := (hS₂_exact ((hS₂_surj f).choose - g)).mp (by
      rw [map_sub, (hS₂_surj f).choose_spec, hg, sub_self])
    have h0 : diff (hS₂_surj f).choose - diff g = 0 := by rw [← map_sub, ← hz, hdiff_π z]
    exact sub_eq_zero.mp h0
  let δ : TcrisHom A₂ P →+ TcrisHom M P :=
    { toFun := δFun
      map_zero' := by
        rw [hδ_val (map_zero (TcrisHom.map P S₂.ι)), map_zero]
      map_add' := fun f₁ f₂ => by
        obtain ⟨g₁, hg₁⟩ := hS₂_surj f₁
        obtain ⟨g₂, hg₂⟩ := hS₂_surj f₂
        rw [hδ_val hg₁, hδ_val hg₂,
          hδ_val (by rw [map_add, hg₁, hg₂] : TcrisHom.map P S₂.ι (g₁ + g₂) = f₁ + f₂), map_add] }
  have hδG : TcrisHom.UnramIsGaloisEquiv P δ := fun gamma f => by
    obtain ⟨g, hg⟩ := hS₂_surj f
    have hgg : TcrisHom.map P S₂.ι (TcrisHom.galAction E₂ P gamma g) = TcrisHom.galAction A₂ P gamma f := by
      rw [TcrisHom.map_galAction, hg]
    change δFun (TcrisHom.galAction A₂ P gamma f) = TcrisHom.galAction M P gamma (δFun f)
    rw [hδ_val hgg, hδ_val hg]
    change τ₂ (TcrisHom.galAction E₂ P gamma g) - TcrisHom.map P σ₂ (TcrisHom.galAction E₂ P gamma g) =
      TcrisHom.galAction M P gamma (τ₂ g - TcrisHom.map P σ₂ g)
    rw [hτ₂G gamma g, TcrisHom.map_galAction, TcrisHom.galAction_sub]
  obtain ⟨u, hu⟩ := hFull₂ δ hδG
  let σ₂' : FLModule.Hom M E₂ := FLModule.Hom.add σ₂ (FLModule.Hom.comp S₂.ι u)
  have hπσ₂' : FLModule.Hom.comp S₂.π σ₂' = FLModule.Hom.id M := by
    apply FLModule.Hom.ext; intro m
    change S₂.π.toLinearMap (σ₂.toLinearMap m + S₂.ι.toLinearMap (u.toLinearMap m)) = m
    have hπι : S₂.π.toLinearMap (S₂.ι.toLinearMap (u.toLinearMap m)) = 0 :=
      LinearMap.mem_ker.mp (S₂.exact ▸ ⟨u.toLinearMap m, rfl⟩)
    rw [map_add, hπι, add_zero]
    exact congrArg (fun v : FLModule.Hom M M => v.toLinearMap m) hσ₂
  have hTσ₂' : ∀ g : TcrisHom E₂ P, TcrisHom.map P σ₂' g = τ (TcrisHom.map P inr g) := fun g => by
    have hadd : TcrisHom.map P σ₂' g = TcrisHom.map P σ₂ g + TcrisHom.map P u (TcrisHom.map P S₂.ι g) := by
      ext x
      change g.toLinearMap (σ₂.toLinearMap x + S₂.ι.toLinearMap (u.toLinearMap x)) =
        g.toLinearMap (σ₂.toLinearMap x) + g.toLinearMap (S₂.ι.toLinearMap (u.toLinearMap x))
      exact map_add g.toLinearMap _ _
    rw [hadd, hu, show δ (TcrisHom.map P S₂.ι g) = diff g from hδ_val rfl]
    change TcrisHom.map P σ₂ g + (τ (TcrisHom.map P inr g) - TcrisHom.map P σ₂ g) = _
    abel
  -- Step 3: Build `S_mid : 0 → A₁ → E → E₂ → 0` and pull it back along `σ₂' : M → E₂`.
  let S_mid : FLModule.StrictShortExact A₁ E E₂ :=
    { ι := FLModule.Hom.comp S.ι SA.ι
      π := inr
      inj := S.inj.comp SA.inj
      surj := fun z => by
        obtain ⟨⟨a₂, e⟩, rfl⟩ := Submodule.mkQ_surjective (FLModule.pushoutRel S SA.π) z
        obtain ⟨a, ha⟩ := SA.surj a₂
        refine ⟨e + S.ι.toLinearMap a, ?_⟩
        change (FLModule.pushoutRel S SA.π).mkQ (0, e + S.ι.toLinearMap a) =
          (FLModule.pushoutRel S SA.π).mkQ (a₂, e)
        rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
        refine (FLModule.mem_pushoutRel S SA.π _).mpr ⟨-a, ?_⟩
        apply Prod.ext
        · change SA.π.toLinearMap (-a) = 0 - a₂; rw [map_neg, ha, zero_sub]
        · change -(S.ι.toLinearMap (-a)) = e + S.ι.toLinearMap a - e; rw [map_neg, neg_neg]; abel
      exact := by
        ext e
        constructor
        · rintro ⟨a₁, rfl⟩
          change (FLModule.pushoutRel S SA.π).mkQ (0, S.ι.toLinearMap (SA.ι.toLinearMap a₁)) = 0
          rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
          refine (FLModule.mem_pushoutRel S SA.π _).mpr ⟨-(SA.ι.toLinearMap a₁), ?_⟩
          apply Prod.ext
          · change SA.π.toLinearMap (-(SA.ι.toLinearMap a₁)) = 0
            rw [map_neg, LinearMap.mem_ker.mp (SA.exact ▸ ⟨a₁, rfl⟩), neg_zero]
          · change -(S.ι.toLinearMap (-(SA.ι.toLinearMap a₁))) = S.ι.toLinearMap (SA.ι.toLinearMap a₁)
            rw [map_neg, neg_neg]
        · intro hker
          change (FLModule.pushoutRel S SA.π).mkQ (0, e) = 0 at hker
          have hrel : ((0 : A₂.Carrier), e) ∈ FLModule.pushoutRel S SA.π :=
            (Submodule.Quotient.mk_eq_zero _).mp hker
          rcases (FLModule.mem_pushoutRel S SA.π _).mp hrel with ⟨a, ha⟩
          have h1 : SA.π.toLinearMap a = 0 := congrArg Prod.fst ha
          have h2 : -(S.ι.toLinearMap a) = e := congrArg Prod.snd ha
          have ha_range : -a ∈ LinearMap.range SA.ι.toLinearMap :=
            SA.exact.symm ▸ LinearMap.mem_ker.mpr (by rw [map_neg, h1, neg_zero])
          rcases ha_range with ⟨a₁, ha₁⟩
          refine ⟨a₁, ?_⟩
          change S.ι.toLinearMap (SA.ι.toLinearMap a₁) = e
          rw [ha₁, map_neg, h2]
      strict_ι := fun i => by
        apply le_antisymm
        · exact le_inf ((FLModule.Hom.comp S.ι SA.ι).map_fil i) (fun _ ⟨a₁, _, h⟩ => ⟨a₁, h⟩)
        · rintro _ ⟨he, ⟨a₁, rfl⟩⟩
          have h1 : S.ι.toLinearMap (SA.ι.toLinearMap a₁) ∈ E.fil i ⊓ LinearMap.range S.ι.toLinearMap :=
            ⟨he, ⟨SA.ι.toLinearMap a₁, rfl⟩⟩
          rw [← S.strict_ι i] at h1
          rcases h1 with ⟨a, ha_fil, ha_eq⟩
          have ha_mem : SA.ι.toLinearMap a₁ ∈ A.fil i ⊓ LinearMap.range SA.ι.toLinearMap :=
            ⟨S.inj ha_eq.symm ▸ ha_fil, ⟨a₁, rfl⟩⟩
          rw [← SA.strict_ι i] at ha_mem
          rcases ha_mem with ⟨a₁', ha₁'_fil, ha₁'_eq⟩
          exact ⟨a₁, SA.inj ha₁'_eq ▸ ha₁'_fil, rfl⟩
      strict_π := fun i => by
        ext z
        constructor
        · rintro ⟨e, he, rfl⟩
          exact ⟨(0, e), ⟨Submodule.zero_mem _, he⟩, rfl⟩
        · rintro ⟨⟨a₂, e⟩, ⟨ha₂, he⟩, rfl⟩
          rw [← SA.strict_π i] at ha₂
          rcases ha₂ with ⟨a, ha, rfl⟩
          refine ⟨e + S.ι.toLinearMap a, Submodule.add_mem _ he (S.ι.map_fil i ⟨a, ha, rfl⟩), ?_⟩
          change (FLModule.pushoutRel S SA.π).mkQ (0, e + S.ι.toLinearMap a) =
            (FLModule.pushoutRel S SA.π).mkQ (SA.π.toLinearMap a, e)
          rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
          refine (FLModule.mem_pushoutRel S SA.π _).mpr ⟨-a, ?_⟩
          apply Prod.ext
          · change SA.π.toLinearMap (-a) = 0 - SA.π.toLinearMap a; rw [map_neg, zero_sub]
          · change -(S.ι.toLinearMap (-a)) = e + S.ι.toLinearMap a - e; rw [map_neg, neg_neg]; abel }
  let E₁ := FLModule.pullback S_mid σ₂'
  let S₁ := FLModule.pullback_strictShortExact S_mid σ₂'
  let fst : FLModule.Hom E₁ E := FLModule.pullbackFst S_mid σ₂'
  have hcomm_pb : FLModule.Hom.comp inr fst = FLModule.Hom.comp σ₂' S₁.π :=
    FLModule.pullback_comm S_mid σ₂'
  have hι_pb : FLModule.Hom.comp fst S₁.ι = S_mid.ι := FLModule.Hom.ext fun _ => rfl
  have hS₁_inj := TcrisHom.map_π_injective P S₁
  have hS₁_exact := TcrisHom.map_ι_eq_zero_iff_exists_π P S₁
  have hS_surj : Function.Surjective (TcrisHom.map P S.ι) := hM_surj S
  have hS_mid_exact := TcrisHom.map_ι_eq_zero_iff_exists_π P S_mid
  -- Step 4: Show `S₁ : 0 → A₁ → E₁ → M → 0` is Galois-split.
  have hS_mid_surj : Function.Surjective (TcrisHom.map P S_mid.ι) := fun f₁ => by
    obtain ⟨fA, hfA⟩ := hSA_surj f₁
    obtain ⟨g, hg⟩ := hS_surj fA
    exact ⟨g, by rw [show S_mid.ι = FLModule.Hom.comp S.ι SA.ι from rfl, TcrisHom.map_comp, hg, hfA]⟩
  have hex_gy : ∀ h : TcrisHom E₁ P,
      ∃ (g : TcrisHom E P) (y : TcrisHom M P),
        TcrisHom.map P S_mid.ι g = TcrisHom.map P S₁.ι h ∧
        TcrisHom.map P S₁.π y = h - TcrisHom.map P fst g := by
    intro h
    obtain ⟨g, hg⟩ := hS_mid_surj (TcrisHom.map P S₁.ι h)
    obtain ⟨y, hy⟩ := (hS₁_exact (h - TcrisHom.map P fst g)).mp (by
      rw [map_sub, ← TcrisHom.map_comp, hι_pb, hg, sub_self])
    exact ⟨g, y, hg, hy⟩
  have hwell_gy : ∀ {h : TcrisHom E₁ P} {g₁ g₂ : TcrisHom E P} {y₁ y₂ : TcrisHom M P},
      TcrisHom.map P S_mid.ι g₁ = TcrisHom.map P S₁.ι h →
      TcrisHom.map P S₁.π y₁ = h - TcrisHom.map P fst g₁ →
      TcrisHom.map P S_mid.ι g₂ = TcrisHom.map P S₁.ι h →
      TcrisHom.map P S₁.π y₂ = h - TcrisHom.map P fst g₂ →
      y₁ + τ g₁ = y₂ + τ g₂ := by
    intro h g₁ g₂ y₁ y₂ hg₁ hy₁ hg₂ hy₂
    obtain ⟨z, hz⟩ := (hS_mid_exact (g₁ - g₂)).mp (by rw [map_sub, hg₁, hg₂, sub_self])
    have hy_diff : y₂ - y₁ = τ (g₁ - g₂) := by
      apply hS₁_inj
      rw [map_sub, hy₂, hy₁, ← hz, ← hTσ₂' z]
      have h1 : (h - TcrisHom.map P fst g₂) - (h - TcrisHom.map P fst g₁) =
          TcrisHom.map P fst (g₁ - g₂) := by rw [map_sub]; abel
      rw [h1, ← hz, ← TcrisHom.map_comp, hcomm_pb, TcrisHom.map_comp]
    rw [map_sub] at hy_diff
    exact eq_of_sub_eq_zero (by
      calc (y₁ + τ g₁) - (y₂ + τ g₂) = (τ g₁ - τ g₂) - (y₂ - y₁) := by abel
        _ = 0 := by rw [hy_diff, sub_self])
  let τ₁Fun : TcrisHom E₁ P → TcrisHom M P := fun h =>
    (hex_gy h).choose_spec.choose + τ (hex_gy h).choose
  have hτ₁_val : ∀ {h : TcrisHom E₁ P} {g : TcrisHom E P} {y : TcrisHom M P},
      TcrisHom.map P S_mid.ι g = TcrisHom.map P S₁.ι h →
      TcrisHom.map P S₁.π y = h - TcrisHom.map P fst g →
      τ₁Fun h = y + τ g := fun hg hy =>
    hwell_gy (hex_gy _).choose_spec.choose_spec.1 (hex_gy _).choose_spec.choose_spec.2 hg hy
  let τ₁ : TcrisHom E₁ P →+ TcrisHom M P :=
    { toFun := τ₁Fun
      map_zero' := by
        have hg0 : TcrisHom.map P S_mid.ι 0 = TcrisHom.map P S₁.ι 0 := by rw [map_zero, map_zero]
        have hy0 : TcrisHom.map P S₁.π 0 = 0 - TcrisHom.map P fst 0 := by rw [map_zero, map_zero, sub_zero]
        change τ₁Fun 0 = 0
        rw [hτ₁_val hg0 hy0, map_zero, add_zero]
      map_add' := fun h₁ h₂ => by
        obtain ⟨g₁, y₁, hg₁, hy₁⟩ := hex_gy h₁
        obtain ⟨g₂, y₂, hg₂, hy₂⟩ := hex_gy h₂
        change τ₁Fun (h₁ + h₂) = τ₁Fun h₁ + τ₁Fun h₂
        rw [hτ₁_val hg₁ hy₁, hτ₁_val hg₂ hy₂]
        have hg₁₂ : TcrisHom.map P S_mid.ι (g₁ + g₂) = TcrisHom.map P S₁.ι (h₁ + h₂) := by
          rw [map_add, map_add, hg₁, hg₂]
        have hy₁₂ : TcrisHom.map P S₁.π (y₁ + y₂) = (h₁ + h₂) - TcrisHom.map P fst (g₁ + g₂) := by
          rw [map_add, map_add, hy₁, hy₂]; abel
        rw [hτ₁_val hg₁₂ hy₁₂, map_add]
        abel }
  have hτ₁G : TcrisHom.UnramIsGaloisEquiv P τ₁ := fun gamma h => by
    obtain ⟨g, y, hg, hy⟩ := hex_gy h
    have hgg : TcrisHom.map P S_mid.ι (TcrisHom.galAction E P gamma g) =
        TcrisHom.map P S₁.ι (TcrisHom.galAction E₁ P gamma h) := by
      rw [TcrisHom.map_galAction, TcrisHom.map_galAction, hg]
    have hyg : TcrisHom.map P S₁.π (TcrisHom.galAction M P gamma y) =
        TcrisHom.galAction E₁ P gamma h - TcrisHom.map P fst (TcrisHom.galAction E P gamma g) := by
      rw [TcrisHom.map_galAction, TcrisHom.map_galAction, hy, TcrisHom.galAction_sub]
    change τ₁Fun (TcrisHom.galAction E₁ P gamma h) = TcrisHom.galAction M P gamma (τ₁Fun h)
    rw [hτ₁_val hgg hyg, hτ₁_val hg hy, hτG gamma g, TcrisHom.galAction_add]
  have hτ₁_sec : ∀ f : TcrisHom M P, τ₁ (TcrisHom.map P S₁.π f) = f := fun f => by
    have hg0 : TcrisHom.map P S_mid.ι 0 = TcrisHom.map P S₁.ι (TcrisHom.map P S₁.π f) := by
      rw [map_zero]; exact ((hS₁_exact _).mpr ⟨f, rfl⟩).symm
    have hy0 : TcrisHom.map P S₁.π f = TcrisHom.map P S₁.π f - TcrisHom.map P fst 0 := by
      rw [map_zero, sub_zero]
    change τ₁Fun (TcrisHom.map P S₁.π f) = f
    rw [hτ₁_val hg0 hy0, map_zero, add_zero]
  -- Step 5: Split `S₁` via `hExt₁` to get `σ₁ : M → E₁`, and compose with `fst : E₁ → E`.
  obtain ⟨σ₁, hσ₁⟩ := hExt₁ E₁ S₁ ⟨τ₁, hτ₁G, hτ₁_sec⟩
  refine ⟨FLModule.Hom.comp fst σ₁, ?_⟩
  apply FLModule.Hom.ext; intro m
  have h1 := congrArg (fun v : FLModule.Hom E₁ E₂ => S₂.π.toLinearMap (v.toLinearMap (σ₁.toLinearMap m))) hcomm_pb
  have h2 := congrArg (fun v : FLModule.Hom M M => v.toLinearMap m) hσ₁
  have h3 := congrArg (fun v : FLModule.Hom M M => v.toLinearMap m) hπσ₂'
  have h4 := congrArg (fun v : FLModule.Hom E M => v.toLinearMap (fst.toLinearMap (σ₁.toLinearMap m))) hπ_po
  exact h4.symm.trans (h1.trans ((congrArg (fun x => S₂.π.toLinearMap (σ₂'.toLinearMap x)) h2).trans h3))

/-! ### Strict FL Submodules & Quotient FL Modules over Arbitrary `(R, σ, q)` -/

/-- **Strict FL-Submodule of `M : FLModule R σ q`** over arbitrary `(R, σ, q)`:
a submodule `K` of `M.Carrier` closed under `Φ^i` on `K ∩ Fil^i M` and generated by
`⋃_{i < q - 1} Φ^i(K ∩ Fil^i M)`. Matches `PrescribedLatticeRealization.StrictFLSubmodule`. -/
structure FLModule.StrictSubmodule {R : Type*} [CommRing R] {σ : R →+* R} {q : ℕ}
    (M : FLModule R σ q) where
  carrier : Submodule R M.Carrier
  divFrob_mem : ∀ (i : ℕ) (x : M.fil i), x.1 ∈ carrier → M.divFrob i x ∈ carrier
  span_divFrob :
    Submodule.span R
      (⋃ i : Fin (q - 1),
        { y : M.Carrier | ∃ x : M.fil i.1, x.1 ∈ carrier ∧ y = M.divFrob i.1 x }) = carrier

/-- The induced `FLModule R σ q` structure on a `FLModule.StrictSubmodule M`. -/
def FLModule.StrictSubmodule.toFLModule {R : Type*} [CommRing R] {σ : R →+* R} {q : ℕ}
    {M : FLModule R σ q} (K : FLModule.StrictSubmodule M) : FLModule R σ q where
  Carrier := K.carrier
  fil i := Submodule.comap K.carrier.subtype (M.fil i)
  fil_zero := by
    rw [M.fil_zero, Submodule.comap_top]
  fil_top := by
    rw [M.fil_top]
    ext x
    simp only [Submodule.mem_comap, Submodule.coe_subtype, Submodule.mem_bot]
    exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  fil_antitone _ _ h _ hx := M.fil_antitone h hx
  divFrob i :=
    { toFun := fun x => ⟨M.divFrob i ⟨x.1.1, x.2⟩, K.divFrob_mem i ⟨x.1.1, x.2⟩ x.1.2⟩
      map_add' := fun x y => Subtype.ext (map_add (M.divFrob i) ⟨x.1.1, x.2⟩ ⟨y.1.1, y.2⟩)
      map_smul' := fun r x => Subtype.ext (map_smulₛₗ (M.divFrob i) r ⟨x.1.1, x.2⟩) }
  divFrob_succ i x := Subtype.ext (M.divFrob_succ i ⟨x.1.1, x.2⟩)
  span_range_divFrob := by
    apply Submodule.map_injective_of_injective (f := K.carrier.subtype) Subtype.val_injective
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype]
    have himg : K.carrier.subtype '' (⋃ i : Fin (q - 1),
          Set.range (fun x : ↥(Submodule.comap K.carrier.subtype (M.fil i.1)) =>
            (⟨M.divFrob i.1 ⟨x.1.1, x.2⟩, K.divFrob_mem i.1 ⟨x.1.1, x.2⟩ x.1.2⟩ : K.carrier))) =
        ⋃ i : Fin (q - 1),
          { y : M.Carrier | ∃ x : M.fil i.1, x.1 ∈ K.carrier ∧ y = M.divFrob i.1 x } := by
      ext y
      simp only [Set.mem_image, Set.mem_iUnion, Set.mem_range, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨_, ⟨i, ⟨⟨⟨x, hxK⟩, hxF⟩, rfl⟩⟩, rfl⟩
        exact ⟨i, ⟨x, hxF⟩, hxK, rfl⟩
      · rintro ⟨i, ⟨x, hxF⟩, hxK, rfl⟩
        exact ⟨⟨M.divFrob i.1 ⟨x, hxF⟩, K.divFrob_mem i.1 ⟨x, hxF⟩ hxK⟩,
          ⟨i, ⟨⟨⟨x, hxK⟩, hxF⟩, rfl⟩⟩, rfl⟩
    exact (congrArg (Submodule.span R) himg).trans K.span_divFrob

/-- Canonical inclusion `K.toFLModule → M`. -/
def FLModule.StrictSubmodule.subtypeHom {R : Type*} [CommRing R] {σ : R →+* R} {q : ℕ}
    {M : FLModule R σ q} (K : FLModule.StrictSubmodule M) :
    FLModule.Hom K.toFLModule M where
  toLinearMap := K.carrier.subtype
  map_fil _ := by rintro _ ⟨x, hx, rfl⟩; exact hx
  comm_divFrob _ _ := rfl

private lemma FLModule.StrictSubmodule.quot_divFrob_wellDef {R : Type*} [CommRing R]
    {σ : R →+* R} {q : ℕ} {M : FLModule R σ q} (K : FLModule.StrictSubmodule M) (i : ℕ)
    {x₁ x₂ : M.Carrier} (hx₁ : x₁ ∈ M.fil i) (hx₂ : x₂ ∈ M.fil i)
    (heq : K.carrier.mkQ x₁ = K.carrier.mkQ x₂) :
    K.carrier.mkQ (M.divFrob i ⟨x₁, hx₁⟩) = K.carrier.mkQ (M.divFrob i ⟨x₂, hx₂⟩) := by
  have hmem : x₁ - x₂ ∈ K.carrier := (Submodule.Quotient.eq K.carrier).mp heq
  rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq, ← map_sub (M.divFrob i)]
  exact K.divFrob_mem i ⟨x₁ - x₂, Submodule.sub_mem _ hx₁ hx₂⟩ hmem

/-- The quotient `FLModule R σ q` structure on `M.Carrier ⧸ K.carrier` (works over arbitrary
`(R, σ, q)`, without assuming `σ` is an equivalence). -/
def FLModule.StrictSubmodule.quotientFL {R : Type*} [CommRing R] {σ : R →+* R} {q : ℕ}
    {M : FLModule R σ q} (K : FLModule.StrictSubmodule M) : FLModule R σ q where
  Carrier := M.Carrier ⧸ K.carrier
  fil i := Submodule.map K.carrier.mkQ (M.fil i)
  fil_zero := by
    rw [M.fil_zero, Submodule.map_top, LinearMap.range_eq_top.mpr (Submodule.mkQ_surjective _)]
  fil_top := by rw [M.fil_top, Submodule.map_bot]
  fil_antitone _ _ h := Submodule.map_mono (M.fil_antitone h)
  divFrob i := by
    classical
    refine
      { toFun := fun y => K.carrier.mkQ (M.divFrob i ⟨y.2.choose, y.2.choose_spec.1⟩)
        map_add' := fun y₁ y₂ => by
          have hsum : K.carrier.mkQ (y₁ + y₂).2.choose =
              K.carrier.mkQ (y₁.2.choose + y₂.2.choose) := by
            rw [map_add, y₁.2.choose_spec.2, y₂.2.choose_spec.2, (y₁ + y₂).2.choose_spec.2]; rfl
          rw [K.quot_divFrob_wellDef i (y₁ + y₂).2.choose_spec.1
            (Submodule.add_mem _ y₁.2.choose_spec.1 y₂.2.choose_spec.1) hsum]
          have hadd : M.divFrob i ⟨y₁.2.choose + y₂.2.choose,
              Submodule.add_mem _ y₁.2.choose_spec.1 y₂.2.choose_spec.1⟩ =
              M.divFrob i ⟨y₁.2.choose, y₁.2.choose_spec.1⟩ +
              M.divFrob i ⟨y₂.2.choose, y₂.2.choose_spec.1⟩ :=
            map_add (M.divFrob i) ⟨y₁.2.choose, y₁.2.choose_spec.1⟩ ⟨y₂.2.choose, y₂.2.choose_spec.1⟩
          rw [hadd, map_add]
        map_smul' := fun r y => by
          have hsm : K.carrier.mkQ (r • y).2.choose = K.carrier.mkQ (r • y.2.choose) := by
            rw [map_smul, y.2.choose_spec.2, (r • y).2.choose_spec.2]; rfl
          rw [K.quot_divFrob_wellDef i (r • y).2.choose_spec.1
            (Submodule.smul_mem _ r y.2.choose_spec.1) hsm]
          have hsm' : M.divFrob i ⟨r • y.2.choose, Submodule.smul_mem _ r y.2.choose_spec.1⟩ =
              σ r • M.divFrob i ⟨y.2.choose, y.2.choose_spec.1⟩ :=
            map_smulₛₗ (M.divFrob i) r ⟨y.2.choose, y.2.choose_spec.1⟩
          rw [hsm', map_smul] }
  divFrob_succ i y := by
    classical
    let x1 := y.2.choose
    have hx1 : x1 ∈ M.fil (i + 1) := y.2.choose_spec.1
    have hx1_eq : K.carrier.mkQ x1 = y.1 := y.2.choose_spec.2
    let y0 : Submodule.map K.carrier.mkQ (M.fil i) :=
      ⟨y.1, Submodule.map_mono (M.fil_antitone (Nat.le_succ i)) y.2⟩
    let x0 := y0.2.choose
    have hx0 : x0 ∈ M.fil i := y0.2.choose_spec.1
    have hx0_eq : K.carrier.mkQ x0 = y.1 := y0.2.choose_spec.2
    have hx1_i : x1 ∈ M.fil i := M.fil_antitone (Nat.le_succ i) hx1
    change K.carrier.mkQ (M.divFrob i ⟨x0, hx0⟩) = q • K.carrier.mkQ (M.divFrob (i + 1) ⟨x1, hx1⟩)
    rw [K.quot_divFrob_wellDef i hx0 hx1_i (hx0_eq.trans hx1_eq.symm),
      M.divFrob_succ i ⟨x1, hx1⟩, map_nsmul]
  span_range_divFrob := by
    classical
    let Sp : Submodule R (M.Carrier ⧸ K.carrier) :=
      Submodule.span R (⋃ i : Fin (q - 1),
        Set.range (fun y : ↥(Submodule.map K.carrier.mkQ (M.fil i.1)) =>
          K.carrier.mkQ (M.divFrob i.1 ⟨y.2.choose, y.2.choose_spec.1⟩)))
    change Sp = ⊤
    have hmem : ∀ m ∈ Submodule.span R (⋃ i : Fin (q - 1), Set.range (M.divFrob i.1)),
        K.carrier.mkQ m ∈ Sp := by
      intro m hm
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hm
      · rintro _ ⟨_, ⟨i, rfl⟩, ⟨x, rfl⟩⟩
        let y : ↥(Submodule.map K.carrier.mkQ (M.fil i.1)) :=
          ⟨K.carrier.mkQ x.1, ⟨x.1, x.2, rfl⟩⟩
        rw [K.quot_divFrob_wellDef i.1 x.2 y.2.choose_spec.1 y.2.choose_spec.2.symm]
        exact Submodule.subset_span (Set.mem_iUnion.mpr ⟨i, ⟨y, rfl⟩⟩)
      · rw [map_zero]; exact Submodule.zero_mem Sp
      · intro a b _ _ ha hb; rw [map_add]; exact Submodule.add_mem Sp ha hb
      · intro r a _ ha; rw [map_smul]; exact Submodule.smul_mem Sp r ha
    rw [eq_top_iff]
    intro z _
    obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective K.carrier z
    exact hmem m (by rw [M.span_range_divFrob]; trivial)

/-- Canonical quotient morphism `M → K.quotientFL`. -/
def FLModule.StrictSubmodule.mkQHom {R : Type*} [CommRing R] {σ : R →+* R} {q : ℕ}
    {M : FLModule R σ q} (K : FLModule.StrictSubmodule M) :
    FLModule.Hom M K.quotientFL where
  toLinearMap := K.carrier.mkQ
  map_fil i := le_refl _
  comm_divFrob i x := by
    classical
    let y : ↥(K.quotientFL.fil i) := ⟨K.carrier.mkQ x.1, ⟨x.1, x.2, rfl⟩⟩
    exact K.quot_divFrob_wellDef i x.2 y.2.choose_spec.1 y.2.choose_spec.2.symm

/-- Canonical strict short exact sequence `0 → K.toFLModule → M → K.quotientFL → 0`. -/
def FLModule.StrictSubmodule.strictShortExact {R : Type*} [CommRing R] {σ : R →+* R} {q : ℕ}
    {M : FLModule R σ q} (K : FLModule.StrictSubmodule M) :
    FLModule.StrictShortExact K.toFLModule M K.quotientFL where
  ι := K.subtypeHom
  π := K.mkQHom
  inj := Subtype.val_injective
  surj := Submodule.mkQ_surjective K.carrier
  exact := by
    change LinearMap.range K.carrier.subtype = LinearMap.ker K.carrier.mkQ
    rw [Submodule.range_subtype, Submodule.ker_mkQ]
  strict_ι i := by
    ext x
    simp only [FLModule.StrictSubmodule.toFLModule, FLModule.StrictSubmodule.subtypeHom, Submodule.mem_inf]
    constructor
    · rintro ⟨⟨y, hyK⟩, hyF, rfl⟩
      exact ⟨hyF, ⟨⟨y, hyK⟩, rfl⟩⟩
    · rintro ⟨hxF, ⟨⟨y, hyK⟩, rfl⟩⟩
      exact ⟨⟨y, hyK⟩, hxF, rfl⟩
  strict_π _ := rfl

/-- The strict image of any strict FL morphism `f : Hom A M` is a `FLModule.StrictSubmodule M`. -/
def FLModule.StrictSubmodule.ofStrictHom {R : Type*} [CommRing R] {σ : R →+* R} {q : ℕ}
    {A M : FLModule R σ q} (f : FLModule.Hom A M)
    (hf_strict : ∀ i : ℕ, Submodule.map f.toLinearMap (A.fil i) = M.fil i ⊓ LinearMap.range f.toLinearMap) :
    FLModule.StrictSubmodule M where
  carrier := LinearMap.range f.toLinearMap
  divFrob_mem i x hx := by
    have hmem : x.1 ∈ M.fil i ⊓ LinearMap.range f.toLinearMap := ⟨x.2, hx⟩
    rw [← hf_strict i] at hmem
    rcases hmem with ⟨a, ha, hax⟩
    have hx_eq : x = ⟨f.toLinearMap a, f.map_fil i ⟨a, ha, rfl⟩⟩ := Subtype.ext hax.symm
    rw [hx_eq]
    exact ⟨A.divFrob i ⟨a, ha⟩, f.comm_divFrob i ⟨a, ha⟩⟩
  span_divFrob := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨_, ⟨i, rfl⟩, ⟨x, hx, rfl⟩⟩
      have hmem : x.1 ∈ M.fil i.1 ⊓ LinearMap.range f.toLinearMap := ⟨x.2, hx⟩
      rw [← hf_strict i.1] at hmem
      rcases hmem with ⟨a, ha, hax⟩
      have hx_eq : x = ⟨f.toLinearMap a, f.map_fil i.1 ⟨a, ha, rfl⟩⟩ := Subtype.ext hax.symm
      rw [hx_eq]
      exact ⟨A.divFrob i.1 ⟨a, ha⟩, f.comm_divFrob i.1 ⟨a, ha⟩⟩
    · rintro _ ⟨a, rfl⟩
      have ha : a ∈ Submodule.span R (⋃ i : Fin (q - 1), Set.range (A.divFrob i.1)) := by
        rw [A.span_range_divFrob]; trivial
      refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
      · rintro _ ⟨_, ⟨i, rfl⟩, ⟨x, rfl⟩⟩
        rw [f.comm_divFrob i.1 x]
        exact Submodule.subset_span (Set.mem_iUnion.mpr
          ⟨i, ⟨f.toLinearMap x.1, f.map_fil i.1 ⟨x.1, x.2, rfl⟩⟩, ⟨x.1, rfl⟩, rfl⟩)
      · rw [map_zero]; exact Submodule.zero_mem _
      · intro x y _ _ hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
      · intro r x _ hx; rw [map_smul]; exact Submodule.smul_mem _ r hx

/-- **General Dévissage Propagation of `UnramExt1Injective` in the First Variable (Quotient):**
Given `SM : StrictShortExact M₁ M M₂` over arbitrary `(R, σ, q)`, if `TcrisHom (-, P)` is exact
on strict short exact sequences with quotient `M`, and `UnramIsFullOn P M₁ A`,
`UnramExt1Injective P M₁ A`, and `UnramExt1Injective P M₂ A` hold, then
`UnramExt1Injective P M A` holds. -/
theorem TcrisHom.unram_ext1Injective_of_strictShortExact_left.{u, v, w, wP}
    {R : Type u} [CommRing R] {σ : R →+* R} {q : ℕ}
    {Γ : Type w} [Group Γ] (P : FLPeriodTarget.{u, w, wP} R σ q Γ)
    {M₁ M M₂ A : FLModule.{u, v} R σ q}
    (SM : FLModule.StrictShortExact M₁ M M₂)
    (hM_surj : ∀ {X E : FLModule.{u, v} R σ q} (S : FLModule.StrictShortExact X E M),
      Function.Surjective (TcrisHom.map P S.ι))
    (hFull₁ : TcrisHom.UnramIsFullOn P M₁ A)
    (hExt₁ : TcrisHom.UnramExt1Injective P M₁ A)
    (hExt₂ : TcrisHom.UnramExt1Injective P M₂ A) :
    TcrisHom.UnramExt1Injective P M A := by
  classical
  intro E S ⟨τ, hτG, hτ_sec⟩
  have hS_exact := TcrisHom.map_ι_eq_zero_iff_exists_π P S
  have hS_surj : Function.Surjective (TcrisHom.map P S.ι) := hM_surj S
  have hSM_inj := TcrisHom.map_π_injective P SM
  have hSM_exact := TcrisHom.map_ι_eq_zero_iff_exists_π P SM
  -- Step 1: Pull back `S` along `SM.ι` to get `S₁ : 0 → A → E₁ → M₁ → 0` and split it.
  let E₁ := FLModule.pullback S SM.ι
  let S₁ := FLModule.pullback_strictShortExact S SM.ι
  let fst : FLModule.Hom E₁ E := FLModule.pullbackFst S SM.ι
  have hcomm_pb : FLModule.Hom.comp S.π fst = FLModule.Hom.comp SM.ι S₁.π :=
    FLModule.pullback_comm S SM.ι
  have hι_pb : FLModule.Hom.comp fst S₁.ι = S.ι := FLModule.Hom.ext fun _ => rfl
  have hS₁_inj := TcrisHom.map_π_injective P S₁
  have hS₁_exact := TcrisHom.map_ι_eq_zero_iff_exists_π P S₁
  have hex_gy : ∀ h : TcrisHom E₁ P,
      ∃ (g : TcrisHom E P) (y : TcrisHom M₁ P),
        TcrisHom.map P S.ι g = TcrisHom.map P S₁.ι h ∧
        TcrisHom.map P S₁.π y = h - TcrisHom.map P fst g := by
    intro h
    obtain ⟨g, hg⟩ := hS_surj (TcrisHom.map P S₁.ι h)
    obtain ⟨y, hy⟩ := (hS₁_exact (h - TcrisHom.map P fst g)).mp (by
      rw [map_sub, ← TcrisHom.map_comp, hι_pb, hg, sub_self])
    exact ⟨g, y, hg, hy⟩
  have hwell_gy : ∀ {h : TcrisHom E₁ P} {g₁ g₂ : TcrisHom E P} {y₁ y₂ : TcrisHom M₁ P},
      TcrisHom.map P S.ι g₁ = TcrisHom.map P S₁.ι h →
      TcrisHom.map P S₁.π y₁ = h - TcrisHom.map P fst g₁ →
      TcrisHom.map P S.ι g₂ = TcrisHom.map P S₁.ι h →
      TcrisHom.map P S₁.π y₂ = h - TcrisHom.map P fst g₂ →
      y₁ + TcrisHom.map P SM.ι (τ g₁) = y₂ + TcrisHom.map P SM.ι (τ g₂) := by
    intro h g₁ g₂ y₁ y₂ hg₁ hy₁ hg₂ hy₂
    obtain ⟨z, hz⟩ := (hS_exact (g₁ - g₂)).mp (by rw [map_sub, hg₁, hg₂, sub_self])
    have hy_diff : y₂ - y₁ = TcrisHom.map P SM.ι (τ (g₁ - g₂)) := by
      apply hS₁_inj
      rw [map_sub, hy₂, hy₁, ← hz, hτ_sec z]
      have h1 : (h - TcrisHom.map P fst g₂) - (h - TcrisHom.map P fst g₁) =
          TcrisHom.map P fst (g₁ - g₂) := by rw [map_sub]; abel
      rw [h1, ← hz, ← TcrisHom.map_comp, hcomm_pb, TcrisHom.map_comp]
    rw [map_sub, map_sub] at hy_diff
    exact eq_of_sub_eq_zero (by
      calc (y₁ + TcrisHom.map P SM.ι (τ g₁)) - (y₂ + TcrisHom.map P SM.ι (τ g₂))
          = (TcrisHom.map P SM.ι (τ g₁) - TcrisHom.map P SM.ι (τ g₂)) - (y₂ - y₁) := by abel
        _ = 0 := by rw [hy_diff, sub_self])
  let τ₁Fun : TcrisHom E₁ P → TcrisHom M₁ P := fun h =>
    (hex_gy h).choose_spec.choose + TcrisHom.map P SM.ι (τ (hex_gy h).choose)
  have hτ₁_val : ∀ {h : TcrisHom E₁ P} {g : TcrisHom E P} {y : TcrisHom M₁ P},
      TcrisHom.map P S.ι g = TcrisHom.map P S₁.ι h →
      TcrisHom.map P S₁.π y = h - TcrisHom.map P fst g →
      τ₁Fun h = y + TcrisHom.map P SM.ι (τ g) := fun hg hy =>
    hwell_gy (hex_gy _).choose_spec.choose_spec.1 (hex_gy _).choose_spec.choose_spec.2 hg hy
  let τ₁ : TcrisHom E₁ P →+ TcrisHom M₁ P :=
    { toFun := τ₁Fun
      map_zero' := by
        have hg0 : TcrisHom.map P S.ι 0 = TcrisHom.map P S₁.ι 0 := by rw [map_zero, map_zero]
        have hy0 : TcrisHom.map P S₁.π 0 = 0 - TcrisHom.map P fst 0 := by rw [map_zero, map_zero, sub_zero]
        change τ₁Fun 0 = 0
        rw [hτ₁_val hg0 hy0, map_zero, map_zero, add_zero]
      map_add' := fun h₁ h₂ => by
        obtain ⟨g₁, y₁, hg₁, hy₁⟩ := hex_gy h₁
        obtain ⟨g₂, y₂, hg₂, hy₂⟩ := hex_gy h₂
        change τ₁Fun (h₁ + h₂) = τ₁Fun h₁ + τ₁Fun h₂
        rw [hτ₁_val hg₁ hy₁, hτ₁_val hg₂ hy₂]
        have hg₁₂ : TcrisHom.map P S.ι (g₁ + g₂) = TcrisHom.map P S₁.ι (h₁ + h₂) := by
          rw [map_add, map_add, hg₁, hg₂]
        have hy₁₂ : TcrisHom.map P S₁.π (y₁ + y₂) = (h₁ + h₂) - TcrisHom.map P fst (g₁ + g₂) := by
          rw [map_add, map_add, hy₁, hy₂]; abel
        rw [hτ₁_val hg₁₂ hy₁₂, map_add, map_add]
        abel }
  have hτ₁G : TcrisHom.UnramIsGaloisEquiv P τ₁ := fun gamma h => by
    obtain ⟨g, y, hg, hy⟩ := hex_gy h
    have hgg : TcrisHom.map P S.ι (TcrisHom.galAction E P gamma g) =
        TcrisHom.map P S₁.ι (TcrisHom.galAction E₁ P gamma h) := by
      rw [TcrisHom.map_galAction, TcrisHom.map_galAction, hg]
    have hyg : TcrisHom.map P S₁.π (TcrisHom.galAction M₁ P gamma y) =
        TcrisHom.galAction E₁ P gamma h - TcrisHom.map P fst (TcrisHom.galAction E P gamma g) := by
      rw [TcrisHom.map_galAction, TcrisHom.map_galAction, hy, TcrisHom.galAction_sub]
    change τ₁Fun (TcrisHom.galAction E₁ P gamma h) = TcrisHom.galAction M₁ P gamma (τ₁Fun h)
    rw [hτ₁_val hgg hyg, hτ₁_val hg hy, hτG gamma g, TcrisHom.map_galAction, TcrisHom.galAction_add]
  have hτ₁_sec : ∀ f : TcrisHom M₁ P, τ₁ (TcrisHom.map P S₁.π f) = f := fun f => by
    have hg0 : TcrisHom.map P S.ι 0 = TcrisHom.map P S₁.ι (TcrisHom.map P S₁.π f) := by
      rw [map_zero]; exact ((hS₁_exact _).mpr ⟨f, rfl⟩).symm
    have hy0 : TcrisHom.map P S₁.π f = TcrisHom.map P S₁.π f - TcrisHom.map P fst 0 := by
      rw [map_zero, sub_zero]
    change τ₁Fun (TcrisHom.map P S₁.π f) = f
    rw [hτ₁_val hg0 hy0, map_zero, map_zero, add_zero]
  -- Step 2: Split `S₁` to get `j₁ : M₁ → E`, and adjust `j₁` via `hFull₁` so `T(j₁') = T(SM.ι) ∘ τ`.
  obtain ⟨σ₁, hσ₁⟩ := hExt₁ E₁ S₁ ⟨τ₁, hτ₁G, hτ₁_sec⟩
  let j₁ : FLModule.Hom M₁ E := FLModule.Hom.comp fst σ₁
  have hπj₁ : FLModule.Hom.comp S.π j₁ = SM.ι := by
    apply FLModule.Hom.ext; intro m₁
    have h1 := congrArg (fun u : FLModule.Hom E₁ M => u.toLinearMap (σ₁.toLinearMap m₁)) hcomm_pb
    have h2 := congrArg (fun u : FLModule.Hom M₁ M₁ => u.toLinearMap m₁) hσ₁
    exact h1.trans (congrArg SM.ι.toLinearMap h2)
  let diff : TcrisHom E P →+ TcrisHom M₁ P := (TcrisHom.map P SM.ι).comp τ - TcrisHom.map P j₁
  have hdiff_π : ∀ z : TcrisHom M P, diff (TcrisHom.map P S.π z) = 0 := fun z => by
    change TcrisHom.map P SM.ι (τ (TcrisHom.map P S.π z)) -
      TcrisHom.map P j₁ (TcrisHom.map P S.π z) = 0
    rw [hτ_sec z, ← TcrisHom.map_comp, hπj₁, sub_self]
  let δFun : TcrisHom A P → TcrisHom M₁ P := fun f => diff (hS_surj f).choose
  have hδ_val : ∀ {f : TcrisHom A P} {g : TcrisHom E P},
      TcrisHom.map P S.ι g = f → δFun f = diff g := by
    intro f g hg
    obtain ⟨z, hz⟩ := (hS_exact ((hS_surj f).choose - g)).mp (by
      rw [map_sub, (hS_surj f).choose_spec, hg, sub_self])
    have h0 : diff (hS_surj f).choose - diff g = 0 := by rw [← map_sub, ← hz, hdiff_π z]
    exact sub_eq_zero.mp h0
  let δ : TcrisHom A P →+ TcrisHom M₁ P :=
    { toFun := δFun
      map_zero' := by rw [hδ_val (map_zero (TcrisHom.map P S.ι)), map_zero]
      map_add' := fun f₁ f₂ => by
        obtain ⟨g₁, hg₁⟩ := hS_surj f₁
        obtain ⟨g₂, hg₂⟩ := hS_surj f₂
        rw [hδ_val hg₁, hδ_val hg₂,
          hδ_val (by rw [map_add, hg₁, hg₂] : TcrisHom.map P S.ι (g₁ + g₂) = f₁ + f₂), map_add] }
  have hδG : TcrisHom.UnramIsGaloisEquiv P δ := fun gamma f => by
    obtain ⟨g, hg⟩ := hS_surj f
    have hgg : TcrisHom.map P S.ι (TcrisHom.galAction E P gamma g) = TcrisHom.galAction A P gamma f := by
      rw [TcrisHom.map_galAction, hg]
    change δFun (TcrisHom.galAction A P gamma f) = TcrisHom.galAction M₁ P gamma (δFun f)
    rw [hδ_val hgg, hδ_val hg]
    change TcrisHom.map P SM.ι (τ (TcrisHom.galAction E P gamma g)) -
        TcrisHom.map P j₁ (TcrisHom.galAction E P gamma g) =
      TcrisHom.galAction M₁ P gamma (TcrisHom.map P SM.ι (τ g) - TcrisHom.map P j₁ g)
    rw [hτG gamma g, TcrisHom.map_galAction, TcrisHom.map_galAction, TcrisHom.galAction_sub]
  obtain ⟨u, hu⟩ := hFull₁ δ hδG
  let j₁' : FLModule.Hom M₁ E := FLModule.Hom.add j₁ (FLModule.Hom.comp S.ι u)
  have hπj₁' : FLModule.Hom.comp S.π j₁' = SM.ι := by
    apply FLModule.Hom.ext; intro m₁
    change S.π.toLinearMap (j₁.toLinearMap m₁ + S.ι.toLinearMap (u.toLinearMap m₁)) = SM.ι.toLinearMap m₁
    have hπι : S.π.toLinearMap (S.ι.toLinearMap (u.toLinearMap m₁)) = 0 :=
      LinearMap.mem_ker.mp (S.exact ▸ ⟨u.toLinearMap m₁, rfl⟩)
    rw [map_add, hπι, add_zero]
    exact congrArg (fun v : FLModule.Hom M₁ M => v.toLinearMap m₁) hπj₁
  have hTj₁' : ∀ g : TcrisHom E P, TcrisHom.map P j₁' g = TcrisHom.map P SM.ι (τ g) := fun g => by
    have hadd : TcrisHom.map P j₁' g = TcrisHom.map P j₁ g + TcrisHom.map P u (TcrisHom.map P S.ι g) := by
      ext x
      change g.toLinearMap (j₁.toLinearMap x + S.ι.toLinearMap (u.toLinearMap x)) =
        g.toLinearMap (j₁.toLinearMap x) + g.toLinearMap (S.ι.toLinearMap (u.toLinearMap x))
      exact map_add g.toLinearMap _ _
    rw [hadd, hu, show δ (TcrisHom.map P S.ι g) = diff g from hδ_val rfl]
    change TcrisHom.map P j₁ g + (TcrisHom.map P SM.ι (τ g) - TcrisHom.map P j₁ g) = _
    abel
  -- Step 3: Form `K₁ = ofStrictHom j₁'`, `E₂ = K₁.quotientFL`, and `S₂ : 0 → A → E₂ → M₂ → 0`.
  have hj₁'_strict : ∀ i : ℕ, Submodule.map j₁'.toLinearMap (M₁.fil i) =
      E.fil i ⊓ LinearMap.range j₁'.toLinearMap := by
    intro i
    apply le_antisymm
    · exact le_inf (j₁'.map_fil i) (fun _ ⟨m₁, _, h⟩ => ⟨m₁, h⟩)
    · rintro _ ⟨he, ⟨m₁, rfl⟩⟩
      have hm : SM.ι.toLinearMap m₁ ∈ M.fil i ⊓ LinearMap.range SM.ι.toLinearMap := by
        refine ⟨?_, ⟨m₁, rfl⟩⟩
        have h1 : S.π.toLinearMap (j₁'.toLinearMap m₁) = SM.ι.toLinearMap m₁ :=
          congrArg (fun v : FLModule.Hom M₁ M => v.toLinearMap m₁) hπj₁'
        rw [← h1]
        exact S.π.map_fil i ⟨j₁'.toLinearMap m₁, he, rfl⟩
      rw [← SM.strict_ι i] at hm
      rcases hm with ⟨m₁', hm₁'_fil, hm₁'_eq⟩
      exact ⟨m₁, SM.inj hm₁'_eq ▸ hm₁'_fil, rfl⟩
  let K₁ : FLModule.StrictSubmodule E := FLModule.StrictSubmodule.ofStrictHom j₁' hj₁'_strict
  let E₂ := K₁.quotientFL
  let qHom : FLModule.Hom E E₂ := K₁.mkQHom
  let π₂Lin : E₂.Carrier →ₗ[R] M₂.Carrier :=
    Submodule.liftQ K₁.carrier (SM.π.toLinearMap.comp S.π.toLinearMap) (by
      rintro _ ⟨m₁, rfl⟩
      rw [LinearMap.mem_ker, LinearMap.comp_apply]
      have h1 : S.π.toLinearMap (j₁'.toLinearMap m₁) = SM.ι.toLinearMap m₁ :=
        congrArg (fun v : FLModule.Hom M₁ M => v.toLinearMap m₁) hπj₁'
      rw [h1]
      exact LinearMap.mem_ker.mp (SM.exact ▸ ⟨m₁, rfl⟩))
  let π₂ : FLModule.Hom E₂ M₂ :=
    { toLinearMap := π₂Lin
      map_fil := fun i => by
        rintro _ ⟨_, ⟨e, he, rfl⟩, rfl⟩
        exact SM.π.map_fil i ⟨S.π.toLinearMap e, S.π.map_fil i ⟨e, he, rfl⟩, rfl⟩
      comm_divFrob := fun i y => by
        let e : E.Carrier := y.2.choose
        have he : e ∈ E.fil i := y.2.choose_spec.1
        have he_eq : K₁.carrier.mkQ e = y.1 := y.2.choose_spec.2
        change SM.π.toLinearMap (S.π.toLinearMap (E.divFrob i ⟨e, he⟩)) =
          M₂.divFrob i ⟨π₂Lin y.1, _⟩
        rw [S.π.comm_divFrob i ⟨e, he⟩, SM.π.comm_divFrob i ⟨S.π.toLinearMap e, S.π.map_fil i ⟨e, he, rfl⟩⟩]
        congr 1; exact Subtype.ext (congrArg π₂Lin he_eq) }
  let S₂ : FLModule.StrictShortExact A E₂ M₂ :=
    { ι := FLModule.Hom.comp qHom S.ι
      π := π₂
      inj := fun a₁ a₂ h => by
        change K₁.carrier.mkQ (S.ι.toLinearMap a₁) = K₁.carrier.mkQ (S.ι.toLinearMap a₂) at h
        have hsub : S.ι.toLinearMap (a₁ - a₂) ∈ LinearMap.range j₁'.toLinearMap := by
          rw [map_sub]; exact (Submodule.Quotient.eq K₁.carrier).mp h
        rcases hsub with ⟨m₁, hm₁⟩
        have hm₁0 : m₁ = 0 := by
          apply SM.inj; rw [map_zero]
          have h1 : S.π.toLinearMap (j₁'.toLinearMap m₁) = SM.ι.toLinearMap m₁ :=
            congrArg (fun v : FLModule.Hom M₁ M => v.toLinearMap m₁) hπj₁'
          rw [← h1, hm₁]
          exact LinearMap.mem_ker.mp (S.exact ▸ ⟨a₁ - a₂, rfl⟩)
        rw [hm₁0, map_zero] at hm₁
        exact sub_eq_zero.mp (S.inj (hm₁.symm.trans (map_zero S.ι.toLinearMap).symm))
      surj := fun m₂ => by
        obtain ⟨m, rfl⟩ := SM.surj m₂
        obtain ⟨e, rfl⟩ := S.surj m
        exact ⟨K₁.carrier.mkQ e, rfl⟩
      exact := by
        ext z
        obtain ⟨e, rfl⟩ := Submodule.mkQ_surjective K₁.carrier z
        constructor
        · rintro ⟨a, ha⟩
          change SM.π.toLinearMap (S.π.toLinearMap e) = 0
          have hsub : S.ι.toLinearMap a - e ∈ LinearMap.range j₁'.toLinearMap :=
            (Submodule.Quotient.eq K₁.carrier).mp ha
          rcases hsub with ⟨m₁, hm₁⟩
          have he_eq : e = S.ι.toLinearMap a - j₁'.toLinearMap m₁ := eq_sub_of_add_eq (by
            calc e + j₁'.toLinearMap m₁ = e + (S.ι.toLinearMap a - e) := by rw [hm₁]
              _ = S.ι.toLinearMap a := by abel)
          rw [he_eq, map_sub, map_sub]
          have h1 : S.π.toLinearMap (S.ι.toLinearMap a) = 0 :=
            LinearMap.mem_ker.mp (S.exact ▸ ⟨a, rfl⟩)
          have h2 : S.π.toLinearMap (j₁'.toLinearMap m₁) = SM.ι.toLinearMap m₁ :=
            congrArg (fun v : FLModule.Hom M₁ M => v.toLinearMap m₁) hπj₁'
          have h3 : SM.π.toLinearMap (SM.ι.toLinearMap m₁) = 0 :=
            LinearMap.mem_ker.mp (SM.exact ▸ ⟨m₁, rfl⟩)
          rw [h1, map_zero, h2, h3, sub_self]
        · intro hker
          change SM.π.toLinearMap (S.π.toLinearMap e) = 0 at hker
          have hmem : S.π.toLinearMap e ∈ LinearMap.range SM.ι.toLinearMap :=
            SM.exact.symm ▸ LinearMap.mem_ker.mpr hker
          rcases hmem with ⟨m₁, hm₁⟩
          have hdiff : e - j₁'.toLinearMap m₁ ∈ LinearMap.range S.ι.toLinearMap := by
            rw [S.exact, LinearMap.mem_ker, map_sub]
            have h1 : S.π.toLinearMap (j₁'.toLinearMap m₁) = SM.ι.toLinearMap m₁ :=
              congrArg (fun v : FLModule.Hom M₁ M => v.toLinearMap m₁) hπj₁'
            rw [h1, hm₁, sub_self]
          rcases hdiff with ⟨a, ha⟩
          refine ⟨a, ?_⟩
          change K₁.carrier.mkQ (S.ι.toLinearMap a) = K₁.carrier.mkQ e
          rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
          refine ⟨-m₁, ?_⟩
          rw [map_neg, ha]; abel
      strict_ι := fun i => by
        ext z
        constructor
        · rintro ⟨a, ha, rfl⟩
          exact ⟨⟨S.ι.toLinearMap a, S.ι.map_fil i ⟨a, ha, rfl⟩, rfl⟩, ⟨a, rfl⟩⟩
        · rintro ⟨⟨e, he, hze⟩, ⟨a, hza⟩⟩
          have hsub : S.ι.toLinearMap a - e ∈ LinearMap.range j₁'.toLinearMap :=
            (Submodule.Quotient.eq K₁.carrier).mp (hza.trans hze.symm)
          rcases hsub with ⟨m₁, hm₁⟩
          have hm₁_fil : m₁ ∈ M₁.fil i := by
            have hmem : SM.ι.toLinearMap m₁ ∈ M.fil i ⊓ LinearMap.range SM.ι.toLinearMap := by
              refine ⟨?_, ⟨m₁, rfl⟩⟩
              have h1 : S.π.toLinearMap (j₁'.toLinearMap m₁) = SM.ι.toLinearMap m₁ :=
                congrArg (fun v : FLModule.Hom M₁ M => v.toLinearMap m₁) hπj₁'
              rw [← h1, hm₁, map_sub, LinearMap.mem_ker.mp (S.exact ▸ ⟨a, rfl⟩), zero_sub]
              exact Submodule.neg_mem _ (S.π.map_fil i ⟨e, he, rfl⟩)
            rw [← SM.strict_ι i] at hmem
            rcases hmem with ⟨m₁', hm₁'_fil, hm₁'_eq⟩
            exact SM.inj hm₁'_eq ▸ hm₁'_fil
          have ha_mem : S.ι.toLinearMap a ∈ E.fil i ⊓ LinearMap.range S.ι.toLinearMap := by
            refine ⟨?_, ⟨a, rfl⟩⟩
            have heq : S.ι.toLinearMap a = e + j₁'.toLinearMap m₁ := by
              rw [hm₁]; abel
            rw [heq]
            exact Submodule.add_mem _ he (j₁'.map_fil i ⟨m₁, hm₁_fil, rfl⟩)
          rw [← S.strict_ι i] at ha_mem
          rcases ha_mem with ⟨a', ha'_fil, ha'_eq⟩
          exact ⟨a, S.inj ha'_eq ▸ ha'_fil, hza⟩
      strict_π := fun i => by
        ext m₂
        constructor
        · rintro ⟨_, ⟨e, he, rfl⟩, rfl⟩
          exact SM.π.map_fil i ⟨S.π.toLinearMap e, S.π.map_fil i ⟨e, he, rfl⟩, rfl⟩
        · intro hm₂
          rw [← SM.strict_π i] at hm₂
          rcases hm₂ with ⟨m, hm, rfl⟩
          rw [← S.strict_π i] at hm
          rcases hm with ⟨e, he, rfl⟩
          exact ⟨K₁.carrier.mkQ e, ⟨e, he, rfl⟩, rfl⟩ }
  -- Step 4: Show `S₂` is Galois-split.
  have hex_τ₂ : ∀ h : TcrisHom E₂ P, ∃ z : TcrisHom M₂ P,
      TcrisHom.map P SM.π z = τ (TcrisHom.map P qHom h) := fun h => by
    apply (hSM_exact _).mp
    rw [← hTj₁']
    ext m₁
    change h.toLinearMap (K₁.carrier.mkQ (j₁'.toLinearMap m₁)) = 0
    have h0 : K₁.carrier.mkQ (j₁'.toLinearMap m₁) = 0 :=
      (Submodule.Quotient.mk_eq_zero K₁.carrier).mpr ⟨m₁, rfl⟩
    rw [h0]; exact map_zero h.toLinearMap
  let τ₂Fun : TcrisHom E₂ P → TcrisHom M₂ P := fun h => (hex_τ₂ h).choose
  have hτ₂_spec : ∀ h : TcrisHom E₂ P,
      TcrisHom.map P SM.π (τ₂Fun h) = τ (TcrisHom.map P qHom h) :=
    fun h => (hex_τ₂ h).choose_spec
  let τ₂ : TcrisHom E₂ P →+ TcrisHom M₂ P :=
    { toFun := τ₂Fun
      map_zero' := hSM_inj (by rw [hτ₂_spec, map_zero, map_zero, map_zero])
      map_add' := fun h₁ h₂ => hSM_inj (by
        rw [map_add, hτ₂_spec, hτ₂_spec, hτ₂_spec, map_add, map_add]) }
  have hτ₂G : TcrisHom.UnramIsGaloisEquiv P τ₂ := fun gamma h => by
    apply hSM_inj
    rw [TcrisHom.map_galAction]
    change TcrisHom.map P SM.π (τ₂Fun (TcrisHom.galAction E₂ P gamma h)) =
      TcrisHom.galAction M P gamma (TcrisHom.map P SM.π (τ₂Fun h))
    rw [hτ₂_spec, hτ₂_spec, TcrisHom.map_galAction, hτG gamma]
  have hτ₂_sec : ∀ z : TcrisHom M₂ P, τ₂ (TcrisHom.map P S₂.π z) = z := fun z => by
    apply hSM_inj
    change TcrisHom.map P SM.π (τ₂Fun (TcrisHom.map P S₂.π z)) = TcrisHom.map P SM.π z
    rw [hτ₂_spec]
    have hcomp : FLModule.Hom.comp S₂.π qHom = FLModule.Hom.comp SM.π S.π := FLModule.Hom.ext fun _ => rfl
    rw [← TcrisHom.map_comp, hcomp, TcrisHom.map_comp, hτ_sec]
  -- Step 5: Split `S₂` via `hExt₂` to get `σ₂ : M₂ → E₂`, and glue with `j₁'` to split `S`.
  obtain ⟨σ₂, hσ₂⟩ := hExt₂ E₂ S₂ ⟨τ₂, hτ₂G, hτ₂_sec⟩
  -- For every `m : M.Carrier`, `∃! e : E.Carrier, S.π e = m ∧ qHom e = σ₂ (SM.π m)`.
  have hex_σ : ∀ m : M.Carrier, ∃ e : E.Carrier,
      S.π.toLinearMap e = m ∧ qHom.toLinearMap e = σ₂.toLinearMap (SM.π.toLinearMap m) := by
    intro m
    obtain ⟨e₀, he₀⟩ := Submodule.mkQ_surjective K₁.carrier (σ₂.toLinearMap (SM.π.toLinearMap m))
    have hdiff : m - S.π.toLinearMap e₀ ∈ LinearMap.range SM.ι.toLinearMap := by
      rw [SM.exact, LinearMap.mem_ker, map_sub]
      have h1 : SM.π.toLinearMap (S.π.toLinearMap e₀) = S₂.π.toLinearMap (qHom.toLinearMap e₀) := rfl
      have h2 : S₂.π.toLinearMap (σ₂.toLinearMap (SM.π.toLinearMap m)) = SM.π.toLinearMap m :=
        congrArg (fun v : FLModule.Hom M₂ M₂ => v.toLinearMap (SM.π.toLinearMap m)) hσ₂
      rw [h1, show qHom.toLinearMap e₀ = σ₂.toLinearMap (SM.π.toLinearMap m) from he₀, h2, sub_self]
    rcases hdiff with ⟨m₁, hm₁⟩
    refine ⟨e₀ + j₁'.toLinearMap m₁, ?_, ?_⟩
    · have h1 : S.π.toLinearMap (j₁'.toLinearMap m₁) = SM.ι.toLinearMap m₁ :=
        congrArg (fun v : FLModule.Hom M₁ M => v.toLinearMap m₁) hπj₁'
      rw [map_add, h1, hm₁]; abel
    · change K₁.carrier.mkQ (e₀ + j₁'.toLinearMap m₁) = σ₂.toLinearMap (SM.π.toLinearMap m)
      have h0 : K₁.carrier.mkQ (j₁'.toLinearMap m₁) = 0 :=
        (Submodule.Quotient.mk_eq_zero K₁.carrier).mpr ⟨m₁, rfl⟩
      rw [map_add, h0, add_zero]
      exact he₀
  have huniq_σ : ∀ {m : M.Carrier} {e₁ e₂ : E.Carrier},
      S.π.toLinearMap e₁ = m → qHom.toLinearMap e₁ = σ₂.toLinearMap (SM.π.toLinearMap m) →
      S.π.toLinearMap e₂ = m → qHom.toLinearMap e₂ = σ₂.toLinearMap (SM.π.toLinearMap m) →
      e₁ = e₂ := by
    intro m e₁ e₂ hπ1 hq1 hπ2 hq2
    have hsub : e₁ - e₂ ∈ LinearMap.range j₁'.toLinearMap :=
      (Submodule.Quotient.eq K₁.carrier).mp (hq1.trans hq2.symm)
    rcases hsub with ⟨m₁, hm₁⟩
    have hm₁0 : m₁ = 0 := by
      apply SM.inj; rw [map_zero]
      have h1 : S.π.toLinearMap (j₁'.toLinearMap m₁) = SM.ι.toLinearMap m₁ :=
        congrArg (fun v : FLModule.Hom M₁ M => v.toLinearMap m₁) hπj₁'
      rw [← h1, hm₁, map_sub, hπ1, hπ2, sub_self]
    rw [hm₁0, map_zero] at hm₁
    exact sub_eq_zero.mp hm₁.symm
  let σLin : M.Carrier →ₗ[R] E.Carrier :=
    { toFun := fun m => (hex_σ m).choose
      map_add' := fun m₁ m₂ => huniq_σ (hex_σ (m₁ + m₂)).choose_spec.1 (hex_σ (m₁ + m₂)).choose_spec.2
        (by rw [map_add, (hex_σ m₁).choose_spec.1, (hex_σ m₂).choose_spec.1])
        (by rw [map_add, (hex_σ m₁).choose_spec.2, (hex_σ m₂).choose_spec.2, map_add, map_add])
      map_smul' := fun r m => huniq_σ (hex_σ (r • m)).choose_spec.1 (hex_σ (r • m)).choose_spec.2
        (by rw [map_smul, (hex_σ m).choose_spec.1]; rfl)
        (by rw [map_smul, (hex_σ m).choose_spec.2, map_smul, map_smul]; rfl) }
  have hσ_π : ∀ m : M.Carrier, S.π.toLinearMap (σLin m) = m := fun m => (hex_σ m).choose_spec.1
  have hσ_q : ∀ m : M.Carrier, qHom.toLinearMap (σLin m) = σ₂.toLinearMap (SM.π.toLinearMap m) :=
    fun m => (hex_σ m).choose_spec.2
  have hσ_fil : ∀ i : ℕ, Submodule.map σLin (M.fil i) ≤ E.fil i := fun i => by
    rintro _ ⟨m, hm, rfl⟩
    have hq_fil : qHom.toLinearMap (σLin m) ∈ E₂.fil i := by
      rw [hσ_q m]; exact σ₂.map_fil i ⟨SM.π.toLinearMap m, SM.π.map_fil i ⟨m, hm, rfl⟩, rfl⟩
    rcases hq_fil with ⟨e₀, he₀, he₀_q⟩
    have hsub : σLin m - e₀ ∈ LinearMap.range j₁'.toLinearMap :=
      (Submodule.Quotient.eq K₁.carrier).mp he₀_q.symm
    rcases hsub with ⟨m₁, hm₁⟩
    have hm₁_fil : m₁ ∈ M₁.fil i := by
      have hmem : SM.ι.toLinearMap m₁ ∈ M.fil i ⊓ LinearMap.range SM.ι.toLinearMap := by
        refine ⟨?_, ⟨m₁, rfl⟩⟩
        have h1 : S.π.toLinearMap (j₁'.toLinearMap m₁) = SM.ι.toLinearMap m₁ :=
          congrArg (fun v : FLModule.Hom M₁ M => v.toLinearMap m₁) hπj₁'
        rw [← h1, hm₁, map_sub, hσ_π m]
        exact Submodule.sub_mem _ hm (S.π.map_fil i ⟨e₀, he₀, rfl⟩)
      rw [← SM.strict_ι i] at hmem
      rcases hmem with ⟨m₁', hm₁'_fil, hm₁'_eq⟩
      exact SM.inj hm₁'_eq ▸ hm₁'_fil
    have heq : σLin m = e₀ + j₁'.toLinearMap m₁ := by
      rw [hm₁]; abel
    rw [heq]
    exact Submodule.add_mem _ he₀ (j₁'.map_fil i ⟨m₁, hm₁_fil, rfl⟩)
  refine ⟨{
    toLinearMap := σLin
    map_fil := hσ_fil
    comm_divFrob := fun i x => huniq_σ
      (hσ_π (M.divFrob i x))
      (hσ_q (M.divFrob i x))
      (by rw [S.π.comm_divFrob]; congr 1; exact Subtype.ext (hσ_π x.1))
      (by
        rw [qHom.comm_divFrob, SM.π.comm_divFrob, σ₂.comm_divFrob]
        congr 1; exact Subtype.ext (hσ_q x.1))
  }, FLModule.Hom.ext hσ_π⟩

/-- **Galois Descent of `UnramExt1Injective` along a Flat Splitting Extension `R ↪ R'`:**
Suppose `(R', σ')` is a flat extension of `(R, σ)` with Galois group `H` acting by `R`-algebra
automorphisms satisfying `FLModule.Hom.galoisDescent` (`hret`, `hfixed`), and we have period
targets `P` over `R` and `P'` over `R'` intertwined by base change.
If `UnramExt1Injective P' M' A'` and `UnramIsFullOn P' M' A'` hold over `R'`, and `TcrisHom.map P'`
is faithful on `(M', E')` for every extension `E' = E.baseChange`, then `UnramExt1Injective P M A`
holds over `R`. -/
theorem TcrisHom.unram_ext1Injective_of_galoisDescent.{u, v, w, wP}
    {R : Type u} [CommRing R] {σ : R →+* R} {q : ℕ}
    (R' : Type u) [CommRing R'] [Algebra R R'] [Module.Flat R R']
    (σ' : R' →+* R') (hσ : ∀ r : R, algebraMap R R' (σ r) = σ' (algebraMap R R' r))
    {H : Type*} [Group H] (act : H →* (R' ≃ₐ[R] R'))
    {Γ Γ' : Type w} [Group Γ] [Group Γ']
    (P : FLPeriodTarget.{u, w, wP} R σ q Γ)
    (P' : FLPeriodTarget.{u, w, wP} R' σ' q Γ')
    {M A : FLModule.{u, v} R σ q}
    (hret : ∃ ρ : R' →ₗ[R] R, ρ 1 = 1)
    (hfixed : ∀ (N : FLModule.{u, v} R σ q) (z : R' ⊗[R] N.Carrier),
      (∀ h : H, LinearMap.rTensor N.Carrier (act h).toLinearMap z = z) →
        ∃ y : N.Carrier, (1 : R') ⊗ₜ[R] y = z)
    (hbc_split : ∀ (E : FLModule.{u, v} R σ q) (S : FLModule.StrictShortExact A E M),
      TcrisHom.UnramGaloisSplits P S →
      ∃ (S' : FLModule.StrictShortExact (A.baseChange R' σ' hσ) (E.baseChange R' σ' hσ) (M.baseChange R' σ' hσ))
        (τ' : TcrisHom (E.baseChange R' σ' hσ) P' →+ TcrisHom (M.baseChange R' σ' hσ) P'),
        S'.ι = S.ι.baseChange R' σ' hσ ∧
        S'.π = S.π.baseChange R' σ' hσ ∧
        TcrisHom.UnramIsGaloisEquiv P' τ' ∧
        (∀ f : TcrisHom (M.baseChange R' σ' hσ) P', τ' (TcrisHom.map P' S'.π f) = f) ∧
        Function.Surjective (TcrisHom.map P' S'.ι) ∧
        Function.Injective (TcrisHom.map P' (M := M.baseChange R' σ' hσ) (N := E.baseChange R' σ' hσ)) ∧
        (∀ (h : H) (s' : FLModule.Hom (M.baseChange R' σ' hσ) (E.baseChange R' σ' hσ)),
          ∃ s'h : FLModule.Hom (M.baseChange R' σ' hσ) (E.baseChange R' σ' hσ),
            (∀ z, s'h.toLinearMap (LinearMap.rTensor M.Carrier (act h).toLinearMap z) =
              LinearMap.rTensor E.Carrier (act h).toLinearMap (s'.toLinearMap z)) ∧
            (TcrisHom.map P' s' = τ' → TcrisHom.map P' s'h = τ')))
    (hExt' : TcrisHom.UnramExt1Injective P' (M.baseChange R' σ' hσ) (A.baseChange R' σ' hσ))
    (hFull' : TcrisHom.UnramIsFullOn P' (M.baseChange R' σ' hσ) (A.baseChange R' σ' hσ)) :
    TcrisHom.UnramExt1Injective P M A := by
  classical
  intro E S hGalSplit
  obtain ⟨S', τ', hS'ι, hS'π, hτ'G, hτ'_sec, hS'_surj, hFaith', hConj'⟩ :=
    hbc_split E S hGalSplit
  -- Step 1: Split `S'` in `FLModule R' σ' q` via `hExt'`.
  obtain ⟨s₀', hs₀'⟩ := hExt' (E.baseChange R' σ' hσ) S' ⟨τ', hτ'G, hτ'_sec⟩
  -- Step 2: Adjust `s₀'` using `hFull'` so that `T'(s') = τ'`.
  have hS'_exact := TcrisHom.map_ι_eq_zero_iff_exists_π P' S'
  let diff : TcrisHom (E.baseChange R' σ' hσ) P' →+ TcrisHom (M.baseChange R' σ' hσ) P' :=
    τ' - TcrisHom.map P' s₀'
  have hdiff_π : ∀ f : TcrisHom (M.baseChange R' σ' hσ) P', diff (TcrisHom.map P' S'.π f) = 0 := fun f => by
    change τ' (TcrisHom.map P' S'.π f) - TcrisHom.map P' s₀' (TcrisHom.map P' S'.π f) = 0
    rw [hτ'_sec f, ← TcrisHom.map_comp, hs₀', TcrisHom.map_id_apply, sub_self]
  let δFun : TcrisHom (A.baseChange R' σ' hσ) P' → TcrisHom (M.baseChange R' σ' hσ) P' :=
    fun f => diff (hS'_surj f).choose
  have hδ_val : ∀ {f : TcrisHom (A.baseChange R' σ' hσ) P'} {g : TcrisHom (E.baseChange R' σ' hσ) P'},
      TcrisHom.map P' S'.ι g = f → δFun f = diff g := by
    intro f g hg
    obtain ⟨z, hz⟩ := (hS'_exact ((hS'_surj f).choose - g)).mp (by
      rw [map_sub, (hS'_surj f).choose_spec, hg, sub_self])
    have h0 : diff (hS'_surj f).choose - diff g = 0 := by rw [← map_sub, ← hz, hdiff_π z]
    exact sub_eq_zero.mp h0
  let δ : TcrisHom (A.baseChange R' σ' hσ) P' →+ TcrisHom (M.baseChange R' σ' hσ) P' :=
    { toFun := δFun
      map_zero' := by rw [hδ_val (map_zero (TcrisHom.map P' S'.ι)), map_zero]
      map_add' := fun f₁ f₂ => by
        obtain ⟨g₁, hg₁⟩ := hS'_surj f₁
        obtain ⟨g₂, hg₂⟩ := hS'_surj f₂
        rw [hδ_val hg₁, hδ_val hg₂,
          hδ_val (by rw [map_add, hg₁, hg₂] : TcrisHom.map P' S'.ι (g₁ + g₂) = f₁ + f₂), map_add] }
  have hδG : TcrisHom.UnramIsGaloisEquiv P' δ := fun gamma f => by
    obtain ⟨g, hg⟩ := hS'_surj f
    have hgg : TcrisHom.map P' S'.ι (TcrisHom.galAction _ P' gamma g) =
        TcrisHom.galAction _ P' gamma f := by
      rw [TcrisHom.map_galAction, hg]
    change δFun (TcrisHom.galAction _ P' gamma f) = TcrisHom.galAction _ P' gamma (δFun f)
    rw [hδ_val hgg, hδ_val hg]
    change τ' (TcrisHom.galAction _ P' gamma g) - TcrisHom.map P' s₀' (TcrisHom.galAction _ P' gamma g) =
      TcrisHom.galAction _ P' gamma (τ' g - TcrisHom.map P' s₀' g)
    rw [hτ'G gamma g, TcrisHom.map_galAction, TcrisHom.galAction_sub]
  obtain ⟨v', hv'⟩ := hFull' δ hδG
  let s' : FLModule.Hom (M.baseChange R' σ' hσ) (E.baseChange R' σ' hσ) :=
    FLModule.Hom.add s₀' (FLModule.Hom.comp S'.ι v')
  have hs'_map : TcrisHom.map P' s' = τ' := by
    ext g x
    have hadd : TcrisHom.map P' s' g = TcrisHom.map P' s₀' g + TcrisHom.map P' v' (TcrisHom.map P' S'.ι g) := by
      ext y
      change g.toLinearMap (s₀'.toLinearMap y + S'.ι.toLinearMap (v'.toLinearMap y)) =
        g.toLinearMap (s₀'.toLinearMap y) + g.toLinearMap (S'.ι.toLinearMap (v'.toLinearMap y))
      exact map_add g.toLinearMap _ _
    rw [hadd, hv', show δ (TcrisHom.map P' S'.ι g) = diff g from hδ_val rfl]
    change (TcrisHom.map P' s₀' g + (τ' g - TcrisHom.map P' s₀' g)).toLinearMap x = (τ' g).toLinearMap x
    rw [add_sub_cancel]
  have hπs' : FLModule.Hom.comp S'.π s' = FLModule.Hom.id (M.baseChange R' σ' hσ) := by
    apply FLModule.Hom.ext; intro z
    change S'.π.toLinearMap (s₀'.toLinearMap z + S'.ι.toLinearMap (v'.toLinearMap z)) = z
    have hπι : S'.π.toLinearMap (S'.ι.toLinearMap (v'.toLinearMap z)) = 0 :=
      LinearMap.mem_ker.mp (S'.exact ▸ ⟨v'.toLinearMap z, rfl⟩)
    rw [map_add, hπι, add_zero]
    exact congrArg (fun u : FLModule.Hom _ _ => u.toLinearMap z) hs₀'
  -- Step 3: `s'` is `H`-equivariant by faithfulness of `TcrisHom.map P'`, hence descends to `s : M → E`.
  have hs'_H : ∀ (h : H) (z : R' ⊗[R] M.Carrier),
      s'.toLinearMap (LinearMap.rTensor M.Carrier (act h).toLinearMap z) =
        LinearMap.rTensor E.Carrier (act h).toLinearMap (s'.toLinearMap z) := by
    intro h z
    obtain ⟨s'h, hs'h_act, hs'h_map⟩ := hConj' h s'
    have heq : s'h = s' := hFaith' ((hs'h_map hs'_map).trans hs'_map.symm)
    exact (congrArg (fun u : FLModule.Hom _ _ =>
      u.toLinearMap (LinearMap.rTensor M.Carrier (act h).toLinearMap z)) heq.symm).trans (hs'h_act z)
  obtain ⟨s, hs_bc, _⟩ := FLModule.Hom.galoisDescent R' σ' hσ act hret (hfixed E) s' hs'_H
  refine ⟨s, ?_⟩
  -- Check `S.π ∘ s = id M` by faithfulness of `baseChange` (`galoisDescent` uniqueness).
  have hcomp_bc : (FLModule.Hom.comp S.π s).baseChange R' σ' hσ =
      (FLModule.Hom.id M).baseChange R' σ' hσ := by
    apply FLModule.Hom.ext; intro z
    induction z using TensorProduct.inductionOn with
    | tmul r' m =>
      have h1 : (FLModule.Hom.comp S'.π s').toLinearMap (r' ⊗ₜ[R] m) = r' ⊗ₜ[R] m :=
        congrArg (fun u : FLModule.Hom _ _ => u.toLinearMap (r' ⊗ₜ[R] m)) hπs'
      have hs_val : s'.toLinearMap (r' ⊗ₜ[R] m) = r' ⊗ₜ[R] s.toLinearMap m :=
        congrArg (fun u : FLModule.Hom _ _ => u.toLinearMap (r' ⊗ₜ[R] m)) hs_bc.symm
      have hπ_val : S'.π.toLinearMap (r' ⊗ₜ[R] s.toLinearMap m) = r' ⊗ₜ[R] S.π.toLinearMap (s.toLinearMap m) :=
        congrArg (fun u : FLModule.Hom _ _ => u.toLinearMap (r' ⊗ₜ[R] s.toLinearMap m)) hS'π
      change r' ⊗ₜ[R] S.π.toLinearMap (s.toLinearMap m) = r' ⊗ₜ[R] m
      rw [← hπ_val, ← hs_val]
      exact h1
    | add z₁ z₂ hz₁ hz₂ => rw [map_add, map_add, hz₁, hz₂]
  obtain ⟨u, _, huniq⟩ := FLModule.Hom.galoisDescent R' σ' hσ act hret (hfixed M)
    ((FLModule.Hom.id M).baseChange R' σ' hσ) (fun h z => by
      induction z using TensorProduct.inductionOn with
      | tmul r' m => rfl
      | add z₁ z₂ hz₁ hz₂ => rw [map_add, map_add, map_add, map_add, hz₁, hz₂])
  exact (huniq (FLModule.Hom.comp S.π s) hcomp_bc).trans (huniq (FLModule.Hom.id M) rfl).symm

end GeneralUnramPropagation

/-! ============================================================================================
## Section 2: Simple-to-Simple `UnramExt1Injective` & General Full Faithfulness on `HasCyclicSimpleDevissage`
============================================================================================ -/

section RankOneUnitAndCyclicExt1

variable {p : ℕ} [hp : ThePrime p]

/-- Helper: in `WittMod p k 1`, `p • x = 0` for every `x`. -/
lemma WittMod.modOne_p_smul {k : Type*} [CommRing k] [CharP k p]
    (x : @WittMod p ⟨hp.out⟩ k _ 1) :
    p • x = 0 := by
  have : Fact p.Prime := ⟨hp.out⟩
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective (I := Ideal.span {(p : WittVector p k) ^ 1}) x
  rw [← Nat.cast_smul_eq_nsmul (WittMod p k 1), smul_eq_mul]
  change Ideal.Quotient.mk (Ideal.span {(p : WittVector p k) ^ 1}) (p : WittVector p k) *
    Ideal.Quotient.mk (Ideal.span {(p : WittVector p k) ^ 1}) w = 0
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, pow_one]
  exact ⟨w, rfl⟩

/-- Helper: constructing an FL splitting `rankOneUnit s u₂ → E` from a fixed filtered lift
`e₀ ∈ E.fil s` with `S.π e₀ = 1` and `E.divFrob s e₀ = u₂ • e₀`. -/
private theorem FLModule.rankOneUnit_splitOfFixed {k : Type*} [Field k] [CharP k p]
    {s : ℕ} (hs : s < p - 1) (u₂ : (@WittMod p ⟨hp.out⟩ k _ 1)ˣ)
    {A E : FLModule (@WittMod p ⟨hp.out⟩ k _ 1) (@WittMod.frob p ⟨hp.out⟩ k _ _ 1) p}
    (S : FLModule.StrictShortExact A E
      (FLModule.rankOneUnit (@WittMod p ⟨hp.out⟩ k _ 1) (@WittMod.frob p ⟨hp.out⟩ k _ _ 1) p s hs u₂))
    (e₀ : E.Carrier) (he₀_fil : e₀ ∈ E.fil s)
    (he₀_π : S.π.toLinearMap e₀ = 1)
    (he₀_fix : E.divFrob s ⟨e₀, he₀_fil⟩ = u₂.val • e₀) :
    S.Splits := by
  have : Fact p.Prime := ⟨hp.out⟩
  let R := WittMod p k 1
  let σ := WittMod.frob p k 1
  let B := FLModule.rankOneUnit R σ p s hs u₂
  have hdiv_iter : ∀ (m j : ℕ) (hjm : j + m = s),
      E.divFrob j ⟨e₀, E.fil_antitone (by omega) he₀_fil⟩ = p ^ m • (u₂.val • e₀) := by
    intro m
    induction m with
    | zero =>
      intro j hjm
      have hjs : j = s := by omega
      subst hjs
      simpa using he₀_fix
    | succ m ih =>
      intro j hjm
      rw [E.divFrob_succ j ⟨e₀, E.fil_antitone (by omega) he₀_fil⟩,
        ih (j + 1) (by omega), ← mul_nsmul', ← _root_.pow_succ']
  let sLin : R →ₗ[R] E.Carrier :=
    { toFun := fun c => c • e₀
      map_add' := fun c₁ c₂ => add_smul c₁ c₂ e₀
      map_smul' := fun c₁ c₂ => mul_smul c₁ c₂ e₀ }
  refine ⟨{
    toLinearMap := sLin
    map_fil := fun j => by
      rintro _ ⟨c, hc, rfl⟩
      by_cases hj : j ≤ s
      · exact Submodule.smul_mem _ c (E.fil_antitone hj he₀_fil)
      · simp only [FLModule.rankOneUnit, hj, ↓reduceIte] at hc
        rw [(Submodule.mem_bot R).mp hc, map_zero]; exact Submodule.zero_mem _
    comm_divFrob := fun j c => by
      by_cases hj : j ≤ s
      · have hB : B.divFrob j c = p ^ (s - j) • (u₂.val * σ c.1) := by
          simp [B, FLModule.rankOneUnit, hj]
        change (B.divFrob j c) • e₀ = E.divFrob j ⟨c.1 • e₀, _⟩
        rw [hB]
        have hE : E.divFrob j ⟨c.1 • e₀, Submodule.smul_mem _ c.1 (E.fil_antitone hj he₀_fil)⟩ =
            σ c.1 • E.divFrob j ⟨e₀, E.fil_antitone hj he₀_fil⟩ :=
          map_smulₛₗ (E.divFrob j) c.1 ⟨e₀, E.fil_antitone hj he₀_fil⟩
        rw [hE, hdiv_iter (s - j) j (by omega), ← Nat.cast_smul_eq_nsmul R,
          ← Nat.cast_smul_eq_nsmul R, smul_eq_mul, smul_smul, smul_smul]
        congr 1; ring
      · have hc0 : c.1 = 0 := by
          have hc := c.2
          simp only [FLModule.rankOneUnit, hj, ↓reduceIte] at hc
          exact (Submodule.mem_bot R).mp hc
        have hB : B.divFrob j c = 0 := by simp [B, FLModule.rankOneUnit, hj]
        change (B.divFrob j c) • e₀ = E.divFrob j ⟨c.1 • e₀, _⟩
        have hsub0 : (⟨c.1 • e₀, by rw [hc0, zero_smul]; exact Submodule.zero_mem _⟩ : E.fil j) = 0 :=
          Subtype.ext (by change c.1 • e₀ = 0; rw [hc0, zero_smul])
        rw [hB, zero_smul]
        exact ((congrArg (E.divFrob j) hsub0).trans (map_zero _)).symm
  }, FLModule.Hom.ext fun c => by
    change S.π.toLinearMap (c • e₀) = c
    rw [map_smul, he₀_π, smul_eq_mul, mul_one]⟩

/-- **`UnramExt1Injective` for `FLModule.rankOneUnit` when `s < r`:**
For any field `k` of char `p`, any `s < r < p - 1`, any units `u₁, u₂ : (WittMod p k 1)ˣ`, and
any period target `P`, every strict short exact sequence
`0 → rankOneUnit r u₁ → E → rankOneUnit s u₂ → 0` splits in `FLModule`. -/
theorem TcrisHom.unram_ext1Injective_rankOneUnit_of_lt
    {k : Type*} [Field k] [CharP k p]
    {r s : ℕ} (hsr : s < r) (hr : r < p - 1)
    (u₁ u₂ : (@WittMod p ⟨hp.out⟩ k _ 1)ˣ)
    {Γ : Type*} [Group Γ]
    (P : FLPeriodTarget (@WittMod p ⟨hp.out⟩ k _ 1) (@WittMod.frob p ⟨hp.out⟩ k _ _ 1) p Γ) :
    TcrisHom.UnramExt1Injective P
      (FLModule.rankOneUnit (@WittMod p ⟨hp.out⟩ k _ 1) (@WittMod.frob p ⟨hp.out⟩ k _ _ 1) p s (lt_trans hsr hr) u₂)
      (FLModule.rankOneUnit (@WittMod p ⟨hp.out⟩ k _ 1) (@WittMod.frob p ⟨hp.out⟩ k _ _ 1) p r hr u₁) := by
  have : Fact p.Prime := ⟨hp.out⟩
  let R := WittMod p k 1
  let σ := WittMod.frob p k 1
  let A := FLModule.rankOneUnit R σ p r hr u₁
  let B := FLModule.rankOneUnit R σ p s (lt_trans hsr hr) u₂
  intro E S _
  have h1_mem : (1 : R) ∈ Submodule.map S.π.toLinearMap (E.fil s) := by
    rw [S.strict_π s]; simp [FLModule.rankOneUnit]
  rcases h1_mem with ⟨e₀, he₀_fil, he₀_π⟩
  have hdiff_ker : E.divFrob s ⟨e₀, he₀_fil⟩ - u₂.val • e₀ ∈ LinearMap.ker S.π.toLinearMap := by
    rw [LinearMap.mem_ker, map_sub, map_smul, S.π.comm_divFrob s ⟨e₀, he₀_fil⟩]
    have hsub : (⟨S.π.toLinearMap e₀, S.π.map_fil s ⟨e₀, he₀_fil, rfl⟩⟩ : B.fil s) =
        ⟨(1 : R), by simp [B, FLModule.rankOneUnit]⟩ := Subtype.ext he₀_π
    rw [hsub, he₀_π]
    simp [B, FLModule.rankOneUnit]
  rw [← S.exact] at hdiff_ker
  rcases hdiff_ker with ⟨a₀, ha₀⟩
  let z : R := u₂.inv * a₀
  have hz_fil : z ∈ A.fil s := by simp [A, FLModule.rankOneUnit, Nat.le_of_lt hsr]
  have hAz0 : A.divFrob s ⟨z, hz_fil⟩ = 0 := by
    simp only [A, FLModule.rankOneUnit, Nat.le_of_lt hsr, dite_true, LinearMap.coe_mk, AddHom.coe_mk]
    have hpow : p ^ (r - s) = p * p ^ (r - s - 1) := by
      rw [← _root_.pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ r - s)]
    rw [hpow, mul_nsmul', WittMod.modOne_p_smul]
  let e₀' : E.Carrier := e₀ + S.ι.toLinearMap z
  have he₀'_fil : e₀' ∈ E.fil s := Submodule.add_mem _ he₀_fil (S.ι.map_fil s ⟨z, hz_fil, rfl⟩)
  have he₀'_π : S.π.toLinearMap e₀' = 1 := by
    have hπι : S.π.toLinearMap (S.ι.toLinearMap z) = 0 :=
      LinearMap.mem_ker.mp (S.exact ▸ ⟨z, rfl⟩)
    rw [map_add, he₀_π, hπι, add_zero]
  have he₀'_fix : E.divFrob s ⟨e₀', he₀'_fil⟩ = u₂.val • e₀' := by
    have hsub : (⟨e₀', he₀'_fil⟩ : E.fil s) =
        ⟨e₀, he₀_fil⟩ + ⟨S.ι.toLinearMap z, S.ι.map_fil s ⟨z, hz_fil, rfl⟩⟩ := Subtype.ext rfl
    rw [hsub, map_add, ← S.ι.comm_divFrob s ⟨z, hz_fil⟩, hAz0, map_zero, add_zero]
    have h1 : E.divFrob s ⟨e₀, he₀_fil⟩ = u₂.val • e₀ + S.ι.toLinearMap a₀ := by
      rw [ha₀]; abel
    have h2 : u₂.val • S.ι.toLinearMap z = S.ι.toLinearMap a₀ := by
      rw [← map_smul, smul_eq_mul, ← mul_assoc, u₂.val_inv, one_mul]
    rw [h1, smul_add, h2]
  exact FLModule.rankOneUnit_splitOfFixed (lt_trans hsr hr) u₂ S e₀' he₀'_fil he₀'_π he₀'_fix

/-- **`UnramExt1Injective` for `FLModule.rankOneUnit` when `r = s` and
`z ↦ u₁ σ(z) - u₂ z` is surjective** (e.g., `k = ZMod p` and `u₁ ≠ u₂`, or finite field `k`
with `N_{k/𝔽_p}(u₂/u₁) ≠ 1`): every strict short exact sequence splits in `FLModule`. -/
theorem TcrisHom.unram_ext1Injective_rankOneUnit_eq_of_surj
    {k : Type*} [Field k] [CharP k p]
    {r : ℕ} (hr : r < p - 1)
    (u₁ u₂ : (@WittMod p ⟨hp.out⟩ k _ 1)ˣ)
    (hsurj : Function.Surjective (fun z : @WittMod p ⟨hp.out⟩ k _ 1 =>
      u₁.val * @WittMod.frob p ⟨hp.out⟩ k _ _ 1 z - u₂.val * z))
    {Γ : Type*} [Group Γ]
    (P : FLPeriodTarget (@WittMod p ⟨hp.out⟩ k _ 1) (@WittMod.frob p ⟨hp.out⟩ k _ _ 1) p Γ) :
    TcrisHom.UnramExt1Injective P
      (FLModule.rankOneUnit (@WittMod p ⟨hp.out⟩ k _ 1) (@WittMod.frob p ⟨hp.out⟩ k _ _ 1) p r hr u₂)
      (FLModule.rankOneUnit (@WittMod p ⟨hp.out⟩ k _ 1) (@WittMod.frob p ⟨hp.out⟩ k _ _ 1) p r hr u₁) := by
  have : Fact p.Prime := ⟨hp.out⟩
  let R := WittMod p k 1
  let σ := WittMod.frob p k 1
  let A := FLModule.rankOneUnit R σ p r hr u₁
  let B := FLModule.rankOneUnit R σ p r hr u₂
  intro E S _
  have h1_mem : (1 : R) ∈ Submodule.map S.π.toLinearMap (E.fil r) := by
    rw [S.strict_π r]; simp [FLModule.rankOneUnit]
  rcases h1_mem with ⟨e₀, he₀_fil, he₀_π⟩
  have hdiff_ker : E.divFrob r ⟨e₀, he₀_fil⟩ - u₂.val • e₀ ∈ LinearMap.ker S.π.toLinearMap := by
    rw [LinearMap.mem_ker, map_sub, map_smul, S.π.comm_divFrob r ⟨e₀, he₀_fil⟩]
    have hsub : (⟨S.π.toLinearMap e₀, S.π.map_fil r ⟨e₀, he₀_fil, rfl⟩⟩ : B.fil r) =
        ⟨(1 : R), by simp [B, FLModule.rankOneUnit]⟩ := Subtype.ext he₀_π
    rw [hsub, he₀_π]
    simp [B, FLModule.rankOneUnit]
  rw [← S.exact] at hdiff_ker
  rcases hdiff_ker with ⟨a₀, ha₀⟩
  obtain ⟨z, hz⟩ := hsurj (-a₀)
  have hz_fil : z ∈ A.fil r := by simp [A, FLModule.rankOneUnit]
  have hAz : A.divFrob r ⟨z, hz_fil⟩ = u₁.val * σ z := by simp [A, FLModule.rankOneUnit]
  let e₀' : E.Carrier := e₀ + S.ι.toLinearMap z
  have he₀'_fil : e₀' ∈ E.fil r := Submodule.add_mem _ he₀_fil (S.ι.map_fil r ⟨z, hz_fil, rfl⟩)
  have he₀'_π : S.π.toLinearMap e₀' = 1 := by
    have hπι : S.π.toLinearMap (S.ι.toLinearMap z) = 0 :=
      LinearMap.mem_ker.mp (S.exact ▸ ⟨z, rfl⟩)
    rw [map_add, he₀_π, hπι, add_zero]
  have he₀'_fix : E.divFrob r ⟨e₀', he₀'_fil⟩ = u₂.val • e₀' := by
    have hsub : (⟨e₀', he₀'_fil⟩ : E.fil r) =
        ⟨e₀, he₀_fil⟩ + ⟨S.ι.toLinearMap z, S.ι.map_fil r ⟨z, hz_fil, rfl⟩⟩ := Subtype.ext rfl
    rw [hsub, map_add, ← S.ι.comm_divFrob r ⟨z, hz_fil⟩, hAz]
    have h1 : E.divFrob r ⟨e₀, he₀_fil⟩ = u₂.val • e₀ + S.ι.toLinearMap a₀ := by
      rw [ha₀]; abel
    have h2 : a₀ + u₁.val * σ z = u₂.val * z := by
      have : u₁.val * σ z - u₂.val * z = -a₀ := hz
      linear_combination this
    rw [h1, add_assoc, ← map_add, h2, ← smul_eq_mul, map_smul, ← smul_add]
  exact FLModule.rankOneUnit_splitOfFixed hr u₂ S e₀' he₀'_fil he₀'_π he₀'_fix

/-- Helper: in `OFlat`, any element `x` with `x ^ p = x` is `(m.val : OFlat)` for some `m : Fin p`. -/
private lemma oflat_eq_natCast_of_pow_prime_eq_self (x : OFlat (p := p)) (hx : x ^ p = x) :
    ∃ m : Fin p, (m.val : OFlat (p := p)) = x := by
  have : Fact p.Prime := ⟨hp.out⟩
  let K := FractionRing (OFlat (p := p))
  have hpowK : (algebraMap (OFlat (p := p)) K x) ^ p = algebraMap (OFlat (p := p)) K x := by
    rw [← map_pow, hx]
  obtain ⟨m, hm⟩ := eq_natCast_of_pow_prime_eq_self (p := p) (algebraMap (OFlat (p := p)) K x) hpowK
  refine ⟨m, IsFractionRing.injective (OFlat (p := p)) K ?_⟩
  simpa using hm

/-- Helper: in `Ainf`, `WittVector.teichmuller p (m : OFlat) - (m : Ainf)` is divisible by `p`. -/
private lemma ainf_p_dvd_teichmuller_natCast_sub (m : ℕ) :
    (p : Ainf (p := p)) ∣ WittVector.teichmuller p (m : OFlat (p := p)) - (m : Ainf (p := p)) := by
  have : Fact p.Prime := ⟨hp.out⟩
  have hconst : WittVector.constantCoeff (WittVector.teichmuller p (m : OFlat (p := p)) - (m : Ainf (p := p))) = 0 := by
    rw [map_sub]
    change (WittVector.teichmuller p (m : OFlat (p := p))).coeff 0 -
      WittVector.constantCoeff (m : Ainf (p := p)) = 0
    rw [WittVector.teichmuller_coeff_zero, map_natCast, sub_self]
  let w : Ainf (p := p) := WittVector.teichmuller p (m : OFlat (p := p)) - (m : Ainf (p := p))
  let w' : Ainf (p := p) := WittVector.mk p (fun i => w.coeff (i + 1))
  have hwV : WittVector.verschiebung w' = w := by
    ext i
    cases i with
    | zero => rw [WittVector.verschiebung_coeff_zero]; exact hconst.symm
    | succ i => rw [WittVector.verschiebung_coeff_succ, WittVector.coeff_mk]
  have hperf : Function.Surjective (frobenius (OFlat (p := p)) p) := by
    intro z
    have : IsAbsIntegrallyClosed (OFlat (p := p)) := OFlat.isAbsIntegrallyClosed
    let Q : Polynomial (OFlat (p := p)) := Polynomial.X ^ p - Polynomial.C z
    have hQm : Q.Monic :=
      (Polynomial.monic_X_pow p).sub_of_left
        (lt_of_le_of_lt Polynomial.degree_C_le (by simp; exact_mod_cast hp.out.pos))
    have hQnd : Q.natDegree = p := by
      refine Polynomial.natDegree_eq_of_degree_eq_some ?_
      rw [Polynomial.degree_sub_eq_left_of_degree_lt]
      · simp
      · exact lt_of_le_of_lt Polynomial.degree_C_le (by simp; exact_mod_cast hp.out.pos)
    have hQd : 0 < Q.natDegree := by rw [hQnd]; exact hp.out.pos
    obtain ⟨r₀, hr₀⟩ := IsAbsIntegrallyClosed.exists_root Q hQm hQd
    exact ⟨r₀, sub_eq_zero.mp (by simpa [Q, Polynomial.IsRoot.def, frobenius_def] using hr₀)⟩
  obtain ⟨w'', hw''⟩ := WittVector.frobenius_surjective_of_perfect p hperf w'
  refine ⟨w'', ?_⟩
  change w = (p : Ainf (p := p)) * w''
  rw [← hwV, ← hw'', WittVector.verschiebung_frobenius, mul_comm]

set_option maxHeartbeats 2400000 in
/-- **Rank-1 Unit `UnramExt1Injective` over `(WittMod p (ZMod p) 1, WittMod.frob)` for all
`0 ≤ r ≤ s < p - 1` and any unit `u : (WittMod p (ZMod p) 1)ˣ`:**
Lifts `Acris.p_dvd_of_divFrob_sub_self_mod_p_le` from `u = 1` to arbitrary unit `u`. -/
theorem TcrisHom.unram_ext1Injective_rankOneUnit_self_zmod
    (ι : ZMod p →+* OFlat (p := p))
    {Γ : Type*} [Group Γ] (ψ : Γ →* Gp p) (hψ : Function.Surjective ψ)
    (hfix : ∀ (g : Γ) (x : ZMod p), ψ g • ι x = ι x)
    {r s : ℕ} (hrs : r ≤ s) (hs : s < p - 1)
    (u : (@WittMod p ⟨hp.out⟩ (ZMod p) _ 1)ˣ) :
    letI : Fact p.Prime := ⟨hp.out⟩
    let P := AcrisModUnramTarget (p := p) ι 1 ψ hfix
    TcrisHom.UnramExt1Injective P
      (FLModule.rankOneUnit (WittMod p (ZMod p) 1) (WittMod.frob p (ZMod p) 1) p s hs u)
      (FLModule.rankOneUnit (WittMod p (ZMod p) 1) (WittMod.frob p (ZMod p) 1) p r (lt_of_le_of_lt hrs hs) u) := by
  classical
  have : Fact p.Prime := ⟨hp.out⟩
  let R := WittMod p (ZMod p) 1
  let σ := WittMod.frob p (ZMod p) 1
  let hperf : Function.Surjective (frobenius (ZMod p) p) :=
    Finite.surjective_of_injective (frobenius_inj (ZMod p) p)
  let eq1 : R ≃+* ZMod p := WittMod.equivModOne p hperf
  let P := AcrisModUnramTarget (p := p) ι 1 ψ hfix
  let hr : r < p - 1 := lt_of_le_of_lt hrs hs
  let A := FLModule.rankOneUnit R σ p r hr u
  let B := FLModule.rankOneUnit R σ p s hs u
  dsimp only
  intro E S ⟨τ, hτ_gal, hτ_sec⟩
  -- Step 1: Exactness of `TcrisHom` on `S`.
  have hB_dev : FLModule.HasCyclicSimpleDevissage (p := p) hperf B :=
    FLModule.HasCyclicSimpleDevissage.rankOneUnit B s hs u
      ⟨FLModule.Hom.id B, FLModule.Hom.id B, FLModule.Hom.ext (fun _ => rfl), FLModule.Hom.ext (fun _ => rfl)⟩
  obtain ⟨_, hSE_exact, hSE_surj⟩ :=
    TcrisHom.shortExact_unram_of_cyclicSimpleDevissage (p := p) hperf ι ψ hfix S hB_dev
  have hkill : ∀ h : TcrisHom E P, TcrisHom.map P S.ι h = 0 → τ h = 0 → h = 0 := by
    intro h hι hτ
    obtain ⟨f, rfl⟩ := (hSE_exact h).mp hι
    have hf0 : f = 0 := by rw [← hτ_sec f, hτ]
    rw [hf0, map_zero]
  -- Step 2: Construct the twisted generator `genA : TcrisHom A P` with `genA 1 = [α] * tPrim^r`.
  obtain ⟨α, hα_pow, _, _⟩ :=
    TcrisHom.exists_linearEquiv_rankOneUnit_zpModOne (p := p) hperf ι r hr u ψ hfix
  let tαA : Acris (p := p) := Acris.ofAinf (WittVector.teichmuller p α.val)
  let tαInvA : Acris (p := p) := Acris.ofAinf (WittVector.teichmuller p α.inv)
  have htα_inv : tαA * tαInvA = 1 := by
    simp only [tαA, tαInvA, ← map_mul, α.val_inv, map_one]
  let u₀ : (ZMod p)ˣ := Units.map eq1.toMonoidHom u
  have hα_frob : α.val ^ p = ι u₀.val * α.val := by
    have hp_eq : p = (p - 1) + 1 := by have := hp.out.two_le; omega
    calc α.val ^ p = α.val ^ ((p - 1) + 1) := congrArg (α.val ^ ·) hp_eq
      _ = α.val ^ (p - 1) * α.val := pow_succ _ _
      _ = ι u₀.val * α.val := by rw [hα_pow]; rfl
  have htα_frob : Acris.frob tαA = Acris.ofWitt ι (WittVector.teichmuller p u₀.val) * tαA := by
    have hfrob_t : Acris.frob tαA = Acris.ofAinf (frobEnd (WittVector.teichmuller p α.val)) :=
      Acris.act_ofAinf (Multiplicative.ofAdd 1, 1) (WittVector.teichmuller p α.val)
    rw [hfrob_t]
    change Acris.ofAinf (frobEnd (WittVector.teichmuller p α.val)) =
      Acris.ofAinf (WittVector.map ι (WittVector.teichmuller p u₀.val)) *
        Acris.ofAinf (WittVector.teichmuller p α.val)
    rw [← map_mul]; congr 1
    rw [frobEnd_eq_frobenius, WittVector.map_teichmuller]
    ext m
    by_cases hm : m = 0
    · subst hm
      rw [WittVector.coeff_frobenius_charP, WittVector.teichmuller_coeff_zero,
        WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero, WittVector.teichmuller_coeff_zero]
      exact hα_frob
    · have htmul : WittVector.teichmuller p (ι u₀.val) * WittVector.teichmuller p α.val =
          WittVector.teichmuller p (ι u₀.val * α.val) :=
        (map_mul (WittVector.teichmuller p) (ι u₀.val) α.val).symm
      rw [htmul, WittVector.coeff_frobenius_charP, WittVector.teichmuller_coeff_pos p α.val m (by omega),
        zero_pow hp.out.ne_zero, WittVector.teichmuller_coeff_pos p _ m (by omega)]
  have hu_mk : AcrisMod.ofWittMod (p := p) ι 1 u.val =
      AcrisMod.mk 1 (Acris.ofWitt ι (WittVector.teichmuller p u₀.val)) := by
    have heq : u.val = WittMod.mk p (ZMod p) 1 (WittVector.teichmuller p u₀.val) := by
      apply eq1.injective
      rw [WittMod.equivModOne_mk, WittVector.teichmuller_coeff_zero]; rfl
    rw [heq, AcrisMod.ofWittMod_mk]
  have htαInv_frob : Acris.frob tαInvA * Acris.ofWitt ι (WittVector.teichmuller p u₀.val) = tαInvA := by
    have h1 := congrArg (Acris.frob (p := p)) htα_inv
    rw [map_mul, map_one, htα_frob] at h1
    have h2 : (Acris.frob tαInvA * Acris.ofWitt ι (WittVector.teichmuller p u₀.val)) * tαA = 1 := by
      linear_combination h1
    calc Acris.frob tαInvA * Acris.ofWitt ι (WittVector.teichmuller p u₀.val)
        = (Acris.frob tαInvA * Acris.ofWitt ι (WittVector.teichmuller p u₀.val)) * (tαA * tαInvA) := by
            rw [htα_inv, mul_one]
      _ = ((Acris.frob tαInvA * Acris.ofWitt ι (WittVector.teichmuller p u₀.val)) * tαA) * tαInvA := by ring
      _ = tαInvA := by rw [h2, one_mul]
  let xgen : AcrisMod (p := p) 1 := AcrisMod.mk 1 (tαA * Acris.tPrim (p := p) ^ r)
  have hgen_fil : xgen ∈ P.fil r := by
    change xgen ∈ AcrisMod.fil (p := p) 1 r
    exact Ideal.mem_map_of_mem _ (Ideal.mul_mem_left _ _ (Acris.tPrim_pow_mem_pdFil r))
  have hgen_fix : P.divFrob r (Nat.le_of_lt hr) ⟨xgen, hgen_fil⟩ =
      @HSMul.hSMul R P.Carrier P.Carrier instHSMul u.val xgen := by
    change AcrisMod.divFrob 1 r (Nat.le_of_lt hr) ⟨xgen, hgen_fil⟩ =
      AcrisMod.ofWittMod (p := p) ι 1 u.val * xgen
    have hsub : (⟨xgen, hgen_fil⟩ : (AcrisMod.fil (p := p) 1 r).restrictScalars ℤ_[p]) =
        ⟨AcrisMod.mk 1 (Acris.tPrim (p := p) ^ r * tαA),
          Ideal.mem_map_of_mem _ (Ideal.mul_mem_right _ _ (Acris.tPrim_pow_mem_pdFil r))⟩ :=
      Subtype.ext (congrArg (AcrisMod.mk 1) (mul_comm _ _))
    have hdiv_gen : AcrisMod.divFrob 1 r (Nat.le_of_lt hr) ⟨xgen, hgen_fil⟩ =
        AcrisMod.mk 1 (Acris.divFrob r (Nat.le_of_lt hr)
          ⟨Acris.tPrim (p := p) ^ r * tαA, Ideal.mul_mem_right _ _ (Acris.tPrim_pow_mem_pdFil r)⟩) :=
      (congrArg (AcrisMod.divFrob 1 r (Nat.le_of_lt hr)) hsub).trans
        (AcrisMod.divFrob_mk 1 r (Nat.le_of_lt hr)
          ⟨Acris.tPrim (p := p) ^ r * tαA, Ideal.mul_mem_right _ _ (Acris.tPrim_pow_mem_pdFil r)⟩)
    rw [hdiv_gen,
      Acris.divFrob_mul_right r (Nat.le_of_lt hr) ⟨Acris.tPrim (p := p) ^ r, Acris.tPrim_pow_mem_pdFil r⟩ tαA,
      Acris.divFrob_tPrim_pow r (Nat.le_of_lt hr), htα_frob, hu_mk]
    change AcrisMod.mk 1 (Acris.tPrim (p := p) ^ r * (Acris.ofWitt ι (WittVector.teichmuller p u₀.val) * tαA)) =
      AcrisMod.mk 1 (Acris.ofWitt ι (WittVector.teichmuller p u₀.val)) *
        AcrisMod.mk 1 (tαA * Acris.tPrim (p := p) ^ r)
    rw [← map_mul]; congr 1; ring
  let genA : TcrisHom A P := (TcrisHom.equivRankOneUnit P r hr u).symm ⟨⟨xgen, hgen_fil⟩, hgen_fix⟩
  have hgenA_one : (genA.toLinearMap 1 : AcrisMod (p := p) 1) = xgen := by
    change AcrisMod.ofWittMod (p := p) ι 1 (1 : R) * xgen = xgen
    rw [map_one, one_mul]
  -- Step 3: Lift `genA` to `f ∈ TcrisHom E P` with `T(S.ι) f = genA` and `τ f = 0`.
  obtain ⟨f₀, hf₀⟩ := hSE_surj genA
  let f : TcrisHom E P := f₀ - TcrisHom.map P S.π (τ f₀)
  have hf_ι : TcrisHom.map P S.ι f = genA := by
    change TcrisHom.map P S.ι (f₀ - TcrisHom.map P S.π (τ f₀)) = genA
    rw [map_sub, hf₀, (hSE_exact _).mpr ⟨τ f₀, rfl⟩, sub_zero]
  have hf_τ : τ f = 0 := by
    change τ (f₀ - TcrisHom.map P S.π (τ f₀)) = 0
    rw [map_sub, hτ_sec, sub_self]
  -- Step 4: For every `g : Gp p`, find `m : Fin p` with `g • α = m * α` and `g • α⁻¹ = m⁻¹ * α⁻¹`,
  -- and deduce `g • (tαInvA * f e₀) = χ(g)^r • (tαInvA * f e₀)` in `AcrisMod 1`.
  have hgal_α : ∀ g : Gp p, ∃ m : Fin p, m.val ≠ 0 ∧
      g • α.val = (m.val : OFlat (p := p)) * α.val ∧
      AcrisMod.galAct 1 g (AcrisMod.mk 1 tαA) = m.val • AcrisMod.mk 1 tαA ∧
      (∀ γ : Γ, ψ γ = g →
        TcrisHom.galAction E P γ f = m.val • (((PadicInt.toZModPow (p := p) 1 ((cyclotomicGp g : ℤ_[p]) ^ r)).val) • f)) := by
    intro g
    obtain ⟨γ₀, hγ₀⟩ := hψ g
    have hpow_g : (g • α.val * α.inv) ^ p = g • α.val * α.inv := by
      have h1 : (g • α.val) ^ (p - 1) = α.val ^ (p - 1) := by
        have hsm : (g • α.val) ^ (p - 1) = g • (α.val ^ (p - 1)) := by
          change (MulSemiringAction.toRingHom (Gp p) (OFlat (p := p)) g α.val) ^ (p - 1) =
            MulSemiringAction.toRingHom (Gp p) (OFlat (p := p)) g (α.val ^ (p - 1))
          exact (map_pow _ _ _).symm
        rw [hsm, hα_pow, ← hγ₀, hfix γ₀ (eq1 u.val)]
      have h2 : (g • α.val * α.inv) ^ (p - 1) = 1 := by
        rw [mul_pow, h1, ← mul_pow, α.val_inv, one_pow]
      have hp_eq : p = (p - 1) + 1 := by have := hp.out.two_le; omega
      calc (g • α.val * α.inv) ^ p = (g • α.val * α.inv) ^ ((p - 1) + 1) := congrArg (_ ^ ·) hp_eq
        _ = (g • α.val * α.inv) ^ (p - 1) * (g • α.val * α.inv) := pow_succ _ _
        _ = g • α.val * α.inv := by rw [h2, one_mul]
    obtain ⟨m, hm⟩ := oflat_eq_natCast_of_pow_prime_eq_self (p := p) (g • α.val * α.inv) hpow_g
    have hm_mul : g • α.val = (m.val : OFlat (p := p)) * α.val := by
      calc g • α.val = (g • α.val * α.inv) * α.val := by rw [mul_assoc, α.inv_val, mul_one]
        _ = (m.val : OFlat (p := p)) * α.val := by rw [hm]
    have hm_ne : m.val ≠ 0 := by
      intro h0
      have hga0 : g • α.val = 0 := by rw [hm_mul, h0, Nat.cast_zero, zero_mul]
      have h1 : g • (α.val * α.inv) = 0 := by rw [smul_mul', hga0, zero_mul]
      rw [α.val_inv, smul_one] at h1
      exact one_ne_zero h1
    have htα_gal : AcrisMod.galAct 1 g (AcrisMod.mk 1 tαA) = m.val • AcrisMod.mk 1 tαA := by
      rw [AcrisMod.galAct_mk]
      have hact : Acris.galAct g tαA = Acris.ofAinf (WittVector.teichmuller p (m.val : OFlat (p := p))) * tαA := by
        rw [show Acris.galAct g tαA = Acris.ofAinf (g • WittVector.teichmuller p α.val) from
          Acris.act_ofAinf (1, g) (WittVector.teichmuller p α.val)]
        rw [← map_mul]; congr 1
        have h1 : g • WittVector.teichmuller p α.val = WittVector.teichmuller p (g • α.val) :=
          WittVector.map_teichmuller p (MulSemiringAction.toRingHom (Gp p) (OFlat (p := p)) g) α.val
        rw [h1, hm_mul, map_mul]
      rw [hact, map_mul]
      have htm : AcrisMod.mk (p := p) 1 (Acris.ofAinf (WittVector.teichmuller p (m.val : OFlat (p := p)))) =
          (m.val : AcrisMod (p := p) 1) := by
        rw [← sub_eq_zero, ← map_natCast (AcrisMod.mk (p := p) 1), ← map_sub]
        change Ideal.Quotient.mk (Ideal.span {(p : Acris (p := p)) ^ 1}) _ = 0
        rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, pow_one]
        rcases ainf_p_dvd_teichmuller_natCast_sub (p := p) m.val with ⟨w, hw⟩
        refine ⟨Acris.ofAinf w, ?_⟩
        have := congrArg (Acris.ofAinf (p := p)) hw
        simpa [map_sub, map_mul, map_natCast] using this
      rw [htm, nsmul_eq_mul]
    refine ⟨m, hm_ne, hm_mul, htα_gal, fun γ hγ => ?_⟩
    set kC : ℕ := (PadicInt.toZModPow (p := p) 1 ((cyclotomicGp g : ℤ_[p]) ^ r)).val
    have hkC_eq : AcrisMod.mk (p := p) 1 (((cyclotomicGp g : ℤ_[p]) ^ r) • Acris.tPrim (p := p) ^ r) =
        kC • AcrisMod.mk (p := p) 1 (Acris.tPrim (p := p) ^ r) := by
      rw [map_smul, ← Nat.cast_smul_eq_nsmul ℤ_[p], ← sub_eq_zero, ← sub_smul]
      have hdvd : (p : ℤ_[p]) ∣ ((cyclotomicGp g : ℤ_[p]) ^ r - (kC : ℤ_[p])) := by
        have hker : ((cyclotomicGp g : ℤ_[p]) ^ r - (kC : ℤ_[p])) ∈
            RingHom.ker (PadicInt.toZModPow (p := p) 1) := by
          rw [RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
        rw [PadicInt.ker_toZModPow (p := p) 1, Ideal.mem_span_singleton, pow_one] at hker
        exact hker
      rcases hdvd with ⟨q, hq⟩
      rw [hq, mul_smul, Algebra.smul_def, map_natCast,
        show (p : AcrisMod (p := p) 1) = 0 from by
          simpa [pow_one] using AcrisMod.natCast_p_pow_eq_zero' (p := p) 1, zero_mul]
    have hgenA_gal : TcrisHom.galAction A P γ genA = m.val • (kC • genA) := by
      apply (TcrisHom.equivRankOneUnit P r hr u).injective
      apply Subtype.ext; apply Subtype.ext
      change AcrisMod.galAct 1 (ψ γ) (genA.toLinearMap 1) = ((m.val • (kC • genA)).toLinearMap 1 : AcrisMod (p := p) 1)
      have hnsmul_eval : ∀ (n : ℕ) (h : TcrisHom A P),
          ((n • h).toLinearMap 1 : AcrisMod (p := p) 1) = n • (h.toLinearMap 1 : AcrisMod (p := p) 1) := by
        intro n h
        induction n with
        | zero => simp; rfl
        | succ n ih => rw [succ_nsmul, succ_nsmul, ← ih]; rfl
      rw [hnsmul_eval, hnsmul_eval, hgenA_one, hγ]
      change AcrisMod.galAct 1 g (AcrisMod.mk 1 (tαA * Acris.tPrim (p := p) ^ r)) =
        m.val • (kC • AcrisMod.mk 1 (tαA * Acris.tPrim (p := p) ^ r))
      rw [map_mul (AcrisMod.mk (p := p) 1), map_mul (AcrisMod.galAct (p := p) 1 g),
        htα_gal, AcrisMod.galAct_mk, Acris.galAct_tPrim_pow r g, hkC_eq,
        smul_mul_assoc, mul_smul_comm]
    apply sub_eq_zero.mp
    apply hkill
    · rw [map_sub, TcrisHom.map_galAction, hf_ι, map_nsmul, map_nsmul, hf_ι, hgenA_gal, sub_self]
    · rw [map_sub, hτ_gal γ f, map_nsmul, map_nsmul, hf_τ, smul_zero, smul_zero, sub_zero,
        TcrisHom.galAction_zero]
  -- Step 5: Pick filtered lift `e₀ ∈ E.fil s` of `1 ∈ B.fil s`, extract `a₀ : R` with
  -- `S.ι a₀ = E.divFrob s ⟨e₀, he₀_fil⟩ - u • e₀`, and show `a₀ = 0` via `Acris.p_dvd_of_divFrob_sub_self_mod_p_le`.
  have h1_mem : (1 : R) ∈ Submodule.map S.π.toLinearMap (E.fil s) := by
    rw [S.strict_π s]; simp [FLModule.rankOneUnit]
  rcases h1_mem with ⟨e₀, he₀_fil, he₀_π⟩
  have hdiff_ker : E.divFrob s ⟨e₀, he₀_fil⟩ - u.val • e₀ ∈ LinearMap.ker S.π.toLinearMap := by
    rw [LinearMap.mem_ker, map_sub, map_smul, S.π.comm_divFrob s ⟨e₀, he₀_fil⟩]
    have hsub : (⟨S.π.toLinearMap e₀, S.π.map_fil s ⟨e₀, he₀_fil, rfl⟩⟩ : B.fil s) =
        ⟨(1 : R), by simp [B, FLModule.rankOneUnit]⟩ := Subtype.ext he₀_π
    rw [hsub, he₀_π]
    simp [B, FLModule.rankOneUnit]
  rw [← S.exact] at hdiff_ker
  rcases hdiff_ker with ⟨a₀, ha₀⟩
  -- Let `c₀ : ZMod p := eq1 (u.inv * a₀)`, lift to `c : ℤ_[p] := (c₀.val : ℤ_[p])`.
  let c₀ : ZMod p := eq1 (u.inv * a₀)
  let c : ℤ_[p] := (c₀.val : ℤ_[p])
  -- Untwisted element `y := [α⁻¹] * f(e₀) ∈ AcrisMod.fil 1 s`.
  let fe₀ : AcrisMod (p := p) 1 := f.toLinearMap e₀
  have hfe₀_fil : fe₀ ∈ AcrisMod.fil (p := p) 1 s :=
    f.map_fil s (Nat.le_of_lt hs) ⟨e₀, he₀_fil, rfl⟩
  let y : AcrisMod (p := p) 1 := AcrisMod.mk 1 tαInvA * fe₀
  have hy_fil : y ∈ AcrisMod.fil (p := p) 1 s := Ideal.mul_mem_left _ _ hfe₀_fil
  obtain ⟨x, hx_pd, hx_mk⟩ := (AcrisMod.mem_fil_iff 1 s y).mp hy_fil
  -- Frobenius congruence on `x`: `(p : Acris) ∣ Acris.divFrob s x - x - c • tPrim^r`.
  have hfrob_x : (p : Acris (p := p)) ∣
      Acris.divFrob s (Nat.le_of_lt hs) ⟨x, hx_pd⟩ - x - c • Acris.tPrim (p := p) ^ r := by
    have hdiv_tαInv : AcrisMod.divFrob 1 s (Nat.le_of_lt hs) ⟨y, hy_fil⟩ =
        AcrisMod.mk 1 (Acris.frob tαInvA) *
          AcrisMod.divFrob 1 s (Nat.le_of_lt hs) ⟨fe₀, hfe₀_fil⟩ := by
      obtain ⟨a, ha, hax⟩ := (AcrisMod.mem_fil_iff 1 s fe₀).mp hfe₀_fil
      have hL : (⟨y, hy_fil⟩ : (AcrisMod.fil (p := p) 1 s).restrictScalars ℤ_[p]) =
          ⟨AcrisMod.mk 1 (a * tαInvA), Ideal.mem_map_of_mem _ (Ideal.mul_mem_right _ _ ha)⟩ :=
        Subtype.ext (by change AcrisMod.mk 1 tαInvA * fe₀ = AcrisMod.mk 1 (a * tαInvA)
                        rw [← hax, mul_comm, map_mul])
      have hR : (⟨fe₀, hfe₀_fil⟩ : (AcrisMod.fil (p := p) 1 s).restrictScalars ℤ_[p]) =
          ⟨AcrisMod.mk 1 a, Ideal.mem_map_of_mem _ ha⟩ := Subtype.ext hax.symm
      rw [(congrArg (AcrisMod.divFrob 1 s (Nat.le_of_lt hs)) hL).trans
            (AcrisMod.divFrob_mk 1 s (Nat.le_of_lt hs) ⟨a * tαInvA, Ideal.mul_mem_right _ _ ha⟩),
          (congrArg (AcrisMod.divFrob 1 s (Nat.le_of_lt hs)) hR).trans
            (AcrisMod.divFrob_mk 1 s (Nat.le_of_lt hs) ⟨a, ha⟩),
          Acris.divFrob_mul_right s (Nat.le_of_lt hs) ⟨a, ha⟩ tαInvA, map_mul, mul_comm]
    have hdiv_f : AcrisMod.divFrob 1 s (Nat.le_of_lt hs) ⟨fe₀, hfe₀_fil⟩ =
        AcrisMod.ofWittMod (p := p) ι 1 u.val * fe₀ +
          AcrisMod.ofWittMod (p := p) ι 1 a₀ * xgen := by
      have hc : AcrisMod.divFrob 1 s (Nat.le_of_lt hs) ⟨fe₀, hfe₀_fil⟩ =
          f.toLinearMap (E.divFrob s ⟨e₀, he₀_fil⟩) := (f.comm_divFrob s (Nat.le_of_lt hs) ⟨e₀, he₀_fil⟩).symm
      have he : E.divFrob s ⟨e₀, he₀_fil⟩ = u.val • e₀ + S.ι.toLinearMap a₀ := by
        rw [ha₀]; abel
      rw [hc, he, map_add, map_smul]
      have hfa : f.toLinearMap (S.ι.toLinearMap a₀) = genA.toLinearMap a₀ :=
        congrArg (fun t : TcrisHom A P => t.toLinearMap a₀) hf_ι
      rw [hfa]
      have hgen_a : (genA.toLinearMap a₀ : AcrisMod (p := p) 1) =
          AcrisMod.ofWittMod (p := p) ι 1 a₀ * xgen := by
        let g1 : AcrisMod (p := p) 1 := genA.toLinearMap 1
        have h1 : genA.toLinearMap (a₀ * (1 : R)) = a₀ • genA.toLinearMap 1 :=
          map_smul genA.toLinearMap a₀ (1 : R)
        rw [mul_one] at h1
        have h2 : (genA.toLinearMap a₀ : AcrisMod (p := p) 1) =
            AcrisMod.ofWittMod (p := p) ι 1 a₀ * g1 := h1
        rw [h2]
        exact congrArg (AcrisMod.ofWittMod (p := p) ι 1 a₀ * ·) hgenA_one
      rw [hgen_a]; rfl
    have hmk_eq : AcrisMod.divFrob 1 s (Nat.le_of_lt hs) ⟨y, hy_fil⟩ - y =
        c • AcrisMod.mk (p := p) 1 (Acris.tPrim (p := p) ^ r) := by
      rw [hdiv_tαInv, hdiv_f, mul_add, hu_mk]
      have hterm1 : AcrisMod.mk 1 (Acris.frob tαInvA) *
          (AcrisMod.mk 1 (Acris.ofWitt ι (WittVector.teichmuller p u₀.val)) * fe₀) = y := by
        rw [← mul_assoc, ← map_mul, htαInv_frob]
      rw [hterm1, add_sub_cancel_left]
      have huInv_mk : AcrisMod.ofWittMod (p := p) ι 1 u.inv *
          AcrisMod.mk 1 (Acris.ofWitt ι (WittVector.teichmuller p u₀.val)) = 1 := by
        rw [← hu_mk, ← map_mul, u.inv_val, map_one]
      have hfrob_inv : AcrisMod.mk (p := p) 1 (Acris.frob tαInvA) =
          AcrisMod.mk 1 tαInvA * AcrisMod.ofWittMod (p := p) ι 1 u.inv := by
        have h1 : AcrisMod.mk 1 (Acris.ofWitt ι (WittVector.teichmuller p u₀.val)) *
            AcrisMod.ofWittMod (p := p) ι 1 u.inv = 1 := by
          rw [mul_comm, huInv_mk]
        calc AcrisMod.mk (p := p) 1 (Acris.frob tαInvA)
            = AcrisMod.mk 1 (Acris.frob tαInvA) *
                (AcrisMod.mk 1 (Acris.ofWitt ι (WittVector.teichmuller p u₀.val)) *
                  AcrisMod.ofWittMod (p := p) ι 1 u.inv) := by
                rw [h1, mul_one]
          _ = (AcrisMod.mk 1 (Acris.frob tαInvA) *
                AcrisMod.mk 1 (Acris.ofWitt ι (WittVector.teichmuller p u₀.val))) *
                AcrisMod.ofWittMod (p := p) ι 1 u.inv := by ring
          _ = AcrisMod.mk 1 tαInvA * AcrisMod.ofWittMod (p := p) ι 1 u.inv := by
                rw [← map_mul, htαInv_frob]
      rw [hfrob_inv]
      have hnat_u : AcrisMod.ofWittMod (p := p) ι 1 (u.inv * a₀) = (c₀.val : AcrisMod (p := p) 1) := by
        have h1 : u.inv * a₀ = (c₀.val : R) := by
          apply eq1.injective
          rw [map_natCast, ZMod.natCast_zmod_val]
        rw [h1, map_natCast]
      have hxgen_eq : xgen = AcrisMod.mk 1 tαA * AcrisMod.mk 1 (Acris.tPrim (p := p) ^ r) :=
        map_mul (AcrisMod.mk (p := p) 1) tαA (Acris.tPrim (p := p) ^ r)
      rw [hxgen_eq]
      have hprod : AcrisMod.mk (p := p) 1 tαInvA * AcrisMod.mk 1 tαA = 1 := by
        rw [← map_mul, mul_comm tαInvA tαA, htα_inv, map_one]
      calc (AcrisMod.mk 1 tαInvA * AcrisMod.ofWittMod (p := p) ι 1 u.inv) *
            (AcrisMod.ofWittMod (p := p) ι 1 a₀ * (AcrisMod.mk 1 tαA * AcrisMod.mk 1 (Acris.tPrim (p := p) ^ r)))
          = (AcrisMod.mk 1 tαInvA * AcrisMod.mk 1 tαA) *
              (AcrisMod.ofWittMod (p := p) ι 1 u.inv * AcrisMod.ofWittMod (p := p) ι 1 a₀) *
              AcrisMod.mk 1 (Acris.tPrim (p := p) ^ r) := by ring
        _ = AcrisMod.ofWittMod (p := p) ι 1 (u.inv * a₀) * AcrisMod.mk 1 (Acris.tPrim (p := p) ^ r) := by
              rw [hprod, one_mul, ← map_mul]
        _ = (c₀.val : AcrisMod (p := p) 1) * AcrisMod.mk 1 (Acris.tPrim (p := p) ^ r) := by rw [hnat_u]
        _ = c • AcrisMod.mk 1 (Acris.tPrim (p := p) ^ r) := by
              rw [Algebra.smul_def, map_natCast]
    have hmk0 : AcrisMod.mk (p := p) 1
        (Acris.divFrob s (Nat.le_of_lt hs) ⟨x, hx_pd⟩ - x - c • Acris.tPrim (p := p) ^ r) = 0 := by
      have hsub : (⟨y, hy_fil⟩ : (AcrisMod.fil (p := p) 1 s).restrictScalars ℤ_[p]) =
          ⟨AcrisMod.mk 1 x, Ideal.mem_map_of_mem (AcrisMod.mk (p := p) 1).toRingHom hx_pd⟩ :=
        Subtype.ext hx_mk.symm
      have hdiv_x : AcrisMod.mk (p := p) 1 (Acris.divFrob s (Nat.le_of_lt hs) ⟨x, hx_pd⟩) =
          AcrisMod.divFrob 1 s (Nat.le_of_lt hs) ⟨y, hy_fil⟩ := by
        rw [hsub, AcrisMod.divFrob_mk 1 s (Nat.le_of_lt hs) ⟨x, hx_pd⟩]
      have hs1 := RingHom.map_sub (AcrisMod.mk (p := p) 1).toRingHom
        (Acris.divFrob s (Nat.le_of_lt hs) ⟨x, hx_pd⟩ - x) (c • Acris.tPrim (p := p) ^ r)
      have hs2 := RingHom.map_sub (AcrisMod.mk (p := p) 1).toRingHom
        (Acris.divFrob s (Nat.le_of_lt hs) ⟨x, hx_pd⟩) x
      change (AcrisMod.mk (p := p) 1).toRingHom _ = 0
      rw [hs1, hs2]
      change AcrisMod.mk 1 (Acris.divFrob s (Nat.le_of_lt hs) ⟨x, hx_pd⟩) - AcrisMod.mk 1 x -
        AcrisMod.mk 1 (c • Acris.tPrim (p := p) ^ r) = 0
      have hsm_mk : AcrisMod.mk (p := p) 1 (c • Acris.tPrim (p := p) ^ r) =
          c • AcrisMod.mk (p := p) 1 (Acris.tPrim (p := p) ^ r) := by
        rw [Algebra.smul_def, Algebra.smul_def, map_mul, AlgHom.commutes]
      exact (congrArg₂ (· - ·) ((congrArg₂ (· - ·) hdiv_x hx_mk).trans hmk_eq) hsm_mk).trans (sub_self _)
    change Ideal.Quotient.mk (Ideal.span {(p : Acris (p := p)) ^ 1}) _ = 0 at hmk0
    simpa [pow_one] using Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hmk0)
  -- Galois congruence on `x`: `∀ g : Gp p, (p : Acris) ∣ Acris.galAct g x - χ(g)^r • x`.
  have hgal_x : ∀ g : Gp p, (p : Acris (p := p)) ∣
      Acris.galAct g x - ((cyclotomicGp g : ℤ_[p]) ^ r) • x := by
    intro g
    obtain ⟨γ, hγ⟩ := hψ g
    obtain ⟨m, _, _, htα_gal, hf_gal⟩ := hgal_α g
    have hf_g := hf_gal γ hγ
    set kC : ℕ := (PadicInt.toZModPow (p := p) 1 ((cyclotomicGp g : ℤ_[p]) ^ r)).val
    have hfe₀_gal : AcrisMod.galAct 1 g fe₀ = m.val • (kC • fe₀) := by
      have h1 := congrArg (fun t : TcrisHom E P => (t.toLinearMap e₀ : AcrisMod (p := p) 1)) hf_g
      have hnsmul_eval : ∀ (n : ℕ) (h : TcrisHom E P),
          ((n • h).toLinearMap e₀ : AcrisMod (p := p) 1) = n • (h.toLinearMap e₀ : AcrisMod (p := p) 1) := by
        intro n h
        induction n with
        | zero => simp; rfl
        | succ n ih => rw [succ_nsmul, succ_nsmul, ← ih]; rfl
      rw [hnsmul_eval, hnsmul_eval] at h1
      change AcrisMod.galAct 1 (ψ γ) fe₀ = m.val • (kC • fe₀) at h1
      rwa [hγ] at h1
    have htαInv_gal : m.val • AcrisMod.galAct 1 g (AcrisMod.mk 1 tαInvA) = AcrisMod.mk 1 tαInvA := by
      have hprod1 : AcrisMod.mk (p := p) 1 tαA * AcrisMod.mk 1 tαInvA = 1 := by
        rw [← map_mul, htα_inv, map_one]
      have hprod2 : AcrisMod.mk (p := p) 1 tαInvA * AcrisMod.mk 1 tαA = 1 := by
        rw [← map_mul, mul_comm tαInvA tαA, htα_inv, map_one]
      have h1 : AcrisMod.galAct 1 g (AcrisMod.mk 1 tαA) * AcrisMod.galAct 1 g (AcrisMod.mk 1 tαInvA) = 1 := by
        rw [← map_mul (AcrisMod.galAct (p := p) 1 g), hprod1, map_one]
      rw [htα_gal, nsmul_eq_mul] at h1
      rw [nsmul_eq_mul]
      calc (m.val : AcrisMod (p := p) 1) * AcrisMod.galAct 1 g (AcrisMod.mk 1 tαInvA)
          = (AcrisMod.mk 1 tαInvA * AcrisMod.mk 1 tαA) *
              ((m.val : AcrisMod (p := p) 1) * AcrisMod.galAct 1 g (AcrisMod.mk 1 tαInvA)) := by
              rw [hprod2, one_mul]
        _ = AcrisMod.mk 1 tαInvA *
              (((m.val : AcrisMod (p := p) 1) * AcrisMod.mk 1 tαA) *
                AcrisMod.galAct 1 g (AcrisMod.mk 1 tαInvA)) := by ring
        _ = AcrisMod.mk 1 tαInvA := by rw [h1, mul_one]
    have hy_gal : AcrisMod.galAct 1 g y = kC • y := by
      have hm1 : AcrisMod.galAct 1 g y =
          AcrisMod.galAct 1 g (AcrisMod.mk 1 tαInvA) * AcrisMod.galAct 1 g fe₀ :=
        map_mul (AcrisMod.galAct (p := p) 1 g) (AcrisMod.mk 1 tαInvA) fe₀
      rw [hm1, hfe₀_gal, nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul]
      have ht2 : (m.val : AcrisMod (p := p) 1) * AcrisMod.galAct 1 g (AcrisMod.mk 1 tαInvA) =
          AcrisMod.mk 1 tαInvA := by rwa [← nsmul_eq_mul]
      calc AcrisMod.galAct 1 g (AcrisMod.mk 1 tαInvA) * ((m.val : AcrisMod (p := p) 1) * ((kC : AcrisMod (p := p) 1) * fe₀))
          = (kC : AcrisMod (p := p) 1) * (((m.val : AcrisMod (p := p) 1) * AcrisMod.galAct 1 g (AcrisMod.mk 1 tαInvA)) * fe₀) := by ring
        _ = (kC : AcrisMod (p := p) 1) * y := by rw [ht2]
    have hkC_smul : kC • y = ((cyclotomicGp g : ℤ_[p]) ^ r) • y := by
      rw [← Nat.cast_smul_eq_nsmul ℤ_[p], ← sub_eq_zero, ← sub_smul]
      have hdvd : (p : ℤ_[p]) ∣ ((kC : ℤ_[p]) - (cyclotomicGp g : ℤ_[p]) ^ r) := by
        have hker : ((kC : ℤ_[p]) - (cyclotomicGp g : ℤ_[p]) ^ r) ∈
            RingHom.ker (PadicInt.toZModPow (p := p) 1) := by
          rw [RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
        rw [PadicInt.ker_toZModPow (p := p) 1, Ideal.mem_span_singleton, pow_one] at hker
        exact hker
      rcases hdvd with ⟨q, hq⟩
      rw [hq, mul_smul, Algebra.smul_def, map_natCast,
        show (p : AcrisMod (p := p) 1) = 0 from by
          simpa [pow_one] using AcrisMod.natCast_p_pow_eq_zero' (p := p) 1, zero_mul]
    have hmk0 : AcrisMod.mk (p := p) 1 (Acris.galAct g x - ((cyclotomicGp g : ℤ_[p]) ^ r) • x) = 0 := by
      have hs1 := RingHom.map_sub (AcrisMod.mk (p := p) 1).toRingHom
        (Acris.galAct g x) (((cyclotomicGp g : ℤ_[p]) ^ r) • x)
      change (AcrisMod.mk (p := p) 1).toRingHom _ = 0
      rw [hs1]
      change AcrisMod.mk 1 (Acris.galAct g x) - AcrisMod.mk 1 (((cyclotomicGp g : ℤ_[p]) ^ r) • x) = 0
      have hsm_mk : AcrisMod.mk (p := p) 1 (((cyclotomicGp g : ℤ_[p]) ^ r) • x) =
          ((cyclotomicGp g : ℤ_[p]) ^ r) • AcrisMod.mk (p := p) 1 x := by
        rw [Algebra.smul_def, Algebra.smul_def, map_mul, AlgHom.commutes]
      exact (congrArg₂ (· - ·) ((AcrisMod.galAct_mk 1 g x).symm.trans ((congrArg (AcrisMod.galAct 1 g) hx_mk).trans (hy_gal.trans hkC_smul)))
        (hsm_mk.trans (congrArg (((cyclotomicGp g : ℤ_[p]) ^ r) • ·) hx_mk))).trans (sub_self _)
    change Ideal.Quotient.mk (Ideal.span {(p : Acris (p := p)) ^ 1}) _ = 0 at hmk0
    simpa [pow_one] using Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hmk0)
  -- Step 6: Apply `Acris.p_dvd_of_divFrob_sub_self_mod_p_le` to conclude `p ∣ c`, hence `a₀ = 0`.
  have hp_dvd_c : (p : ℤ_[p]) ∣ c :=
    Acris.p_dvd_of_divFrob_sub_self_mod_p_le hrs hs hx_pd hfrob_x hgal_x
  have hc₀_zero : c₀ = 0 := by
    rcases hp_dvd_c with ⟨q, hq⟩
    have h0 : PadicInt.toZModPow (p := p) 1 c = 0 := by
      rw [hq, map_mul, map_natCast, show (p : ZMod (p ^ 1)) = 0 from by
        rw [pow_one]; exact ZMod.natCast_self p, zero_mul]
    rw [map_natCast] at h0
    have hdvd : p ∣ c₀.val := by simpa [pow_one] using (ZMod.natCast_eq_zero_iff c₀.val (p ^ 1)).mp h0
    have hval0 : c₀.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd c₀.val_lt
    rw [← ZMod.natCast_zmod_val c₀, hval0, Nat.cast_zero]
  have ha₀_zero : a₀ = 0 := by
    have h1 : u.inv * a₀ = 0 := eq1.injective (hc₀_zero.trans (map_zero eq1).symm)
    calc a₀ = u.val * (u.inv * a₀) := by rw [← mul_assoc, u.val_inv, one_mul]
      _ = 0 := by rw [h1, mul_zero]
  have he₀_fix : E.divFrob s ⟨e₀, he₀_fil⟩ = u.val • e₀ := by
    rw [ha₀_zero, map_zero] at ha₀
    exact sub_eq_zero.mp ha₀.symm
  exact FLModule.rankOneUnit_splitOfFixed hs u S e₀ he₀_fil he₀_π he₀_fix

/-- **Equal-Weight `UnramExt1Injective` for `FLModule.rankOneUnit` over `ZMod p`:**
For all `r < p - 1` and all units `u₁, u₂ : (WittMod p (ZMod p) 1)ˣ` (whether `u₁ = u₂` or `u₁ ≠ u₂`),
`UnramExt1Injective P (rankOneUnit ... r u₂) (rankOneUnit ... r u₁)` holds. -/
theorem TcrisHom.unram_ext1Injective_rankOneUnit_eq_zmod
    (ι : ZMod p →+* OFlat (p := p))
    {Γ : Type*} [Group Γ] (ψ : Γ →* Gp p) (hψ : Function.Surjective ψ)
    (hfix : ∀ (g : Γ) (x : ZMod p), ψ g • ι x = ι x)
    {r : ℕ} (hr : r < p - 1)
    (u₁ u₂ : (@WittMod p ⟨hp.out⟩ (ZMod p) _ 1)ˣ) :
    letI : Fact p.Prime := ⟨hp.out⟩
    let P := AcrisModUnramTarget (p := p) ι 1 ψ hfix
    TcrisHom.UnramExt1Injective P
      (FLModule.rankOneUnit (WittMod p (ZMod p) 1) (WittMod.frob p (ZMod p) 1) p r hr u₂)
      (FLModule.rankOneUnit (WittMod p (ZMod p) 1) (WittMod.frob p (ZMod p) 1) p r hr u₁) := by
  have : Fact p.Prime := ⟨hp.out⟩
  by_cases hu : u₁ = u₂
  · subst hu
    exact TcrisHom.unram_ext1Injective_rankOneUnit_self_zmod ι ψ hψ hfix le_rfl hr u₁
  · apply TcrisHom.unram_ext1Injective_rankOneUnit_eq_of_surj hr u₁ u₂
    let hperf : Function.Surjective (frobenius (ZMod p) p) :=
      Finite.surjective_of_injective (frobenius_inj (ZMod p) p)
    let eq1 : WittMod p (ZMod p) 1 ≃+* ZMod p := WittMod.equivModOne p hperf
    have hfrob_id : ∀ z : WittMod p (ZMod p) 1, WittMod.frob p (ZMod p) 1 z = z := fun z => by
      apply eq1.injective
      rw [WittMod.equivModOne_frob p hperf, frobenius_def, ZMod.pow_card]
    have hdiff_ne : eq1 u₁.val - eq1 u₂.val ≠ 0 := by
      intro h0
      exact hu (Units.ext (eq1.injective (sub_eq_zero.mp h0)))
    intro y
    let c : WittMod p (ZMod p) 1 := eq1.symm ((eq1 u₁.val - eq1 u₂.val)⁻¹)
    refine ⟨c * y, ?_⟩
    dsimp only
    rw [hfrob_id]
    apply eq1.injective
    simp only [map_sub, map_mul, c, RingEquiv.apply_symm_apply]
    have h1 : eq1 u₁.val * ((eq1 u₁.val - eq1 u₂.val)⁻¹ * eq1 y) -
        eq1 u₂.val * ((eq1 u₁.val - eq1 u₂.val)⁻¹ * eq1 y) =
        ((eq1 u₁.val - eq1 u₂.val) * (eq1 u₁.val - eq1 u₂.val)⁻¹) * eq1 y := by ring
    rw [h1, mul_inv_cancel₀ hdiff_ne, one_mul]

/-! ### Section 2b: Finite Direct Sums `FLModule.pi` & General Full Faithfulness on `HasCyclicSimpleDevissage` -/

/-- Canonical strict short exact sequence `0 → M 0 → FLModule.pi M → FLModule.pi (M ∘ Fin.succ) → 0`. -/
def FLModule.pi_strictShortExact_fin_succ {R : Type*} [CommRing R] {σ : R →+* R} {q : ℕ}
    {d : ℕ} (M : Fin (d + 1) → FLModule R σ q) :
    FLModule.StrictShortExact (M 0) (FLModule.pi M) (FLModule.pi (fun j : Fin d => M j.succ)) where
  ι :=
    { toLinearMap :=
        { toFun := fun x => Pi.single 0 x
          map_add' := fun x y => by rw [Pi.single_add]
          map_smul' := fun r x => by rw [Pi.single_smul]; rfl }
      map_fil := fun i => by
        rintro _ ⟨x, hx, rfl⟩ j _
        by_cases hj : j = 0
        · subst hj; simpa using hx
        · simp [Pi.single_eq_of_ne hj]
      comm_divFrob := fun i x => by
        funext j
        by_cases hj : j = 0
        · subst hj
          simp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.single_eq_same]
        · simp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.single_eq_of_ne hj]
          exact (map_zero ((M j).divFrob i)).symm }
  π :=
    { toLinearMap :=
        { toFun := fun v j => v j.succ
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      map_fil := fun i => by rintro _ ⟨v, hv, rfl⟩ j _; exact hv j.succ trivial
      comm_divFrob := fun _ _ => rfl }
  inj := fun x₁ x₂ h => by
    have := congrFun h 0
    simpa using this
  surj := fun w =>
    ⟨Fin.cons 0 w, funext fun j => by simp⟩
  exact := by
    ext v
    constructor
    · rintro ⟨x, rfl⟩
      funext j
      change (Pi.single 0 x : ∀ m, (M m).Carrier) j.succ = 0
      exact Pi.single_eq_of_ne (Fin.succ_ne_zero j) x
    · intro hker
      refine ⟨v 0, funext fun j => ?_⟩
      refine Fin.cases ?_ ?_ j
      · simp
      · intro k
        have hk : v k.succ = 0 := congrFun hker k
        rw [hk]
        exact Pi.single_eq_of_ne (Fin.succ_ne_zero k) (v 0)
  strict_ι := fun i => by
    ext v
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨fun j _ => ?_, ⟨x, rfl⟩⟩
      by_cases hj : j = 0
      · subst hj; simpa using hx
      · simp [Pi.single_eq_of_ne hj]
    · rintro ⟨hv, ⟨x, rfl⟩⟩
      refine ⟨x, ?_, rfl⟩
      simpa using hv 0 trivial
  strict_π := fun i => by
    ext w
    constructor
    · rintro ⟨v, hv, rfl⟩ j _; exact hv j.succ trivial
    · intro hw
      refine ⟨Fin.cons 0 w, fun j _ => ?_, funext fun k => by simp⟩
      refine Fin.cases ?_ ?_ j
      · simp
      · intro k; simp [hw k trivial]

/-- **Simultaneous Fullness and `Ext¹`-Injectivity on `HasCyclicSimpleDevissage` (without
`HasTorsionRankOneDevissage`):**
Over `(WittMod p k 1, WittMod.frob p k 1, p)` with `P = AcrisModUnramTarget ι 1 ψ hfix`,
given simple-to-simple `UnramIsFullOn` and `UnramExt1Injective` on the `rankOneUnit` and
`cyclicSimpleWittModOne` base pieces, both `UnramIsFullOn P M N` and `UnramExt1Injective P M N`
hold for all `M, N` admitting `FLModule.HasCyclicSimpleDevissage hperf`. -/
theorem TcrisHom.isFullOn_and_ext1Injective_of_cyclicSimpleDevissage.{u, w}
    {k : Type u} [Field k] [CharP k p] (hperf : Function.Surjective (frobenius k p))
    (ι : k →+* OFlat (p := p))
    {Γ : Type w} [Group Γ] (ψ : Γ →* Gp p) (hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x)
    (hBase_RR : ∀ (r₁ r₂ : ℕ) (hr₁ : r₁ < p - 1) (hr₂ : r₂ < p - 1)
      (u₁ u₂ : (@WittMod p ⟨hp.out⟩ k _ 1)ˣ),
      letI : Fact p.Prime := ⟨hp.out⟩
      let P := AcrisModUnramTarget (p := p) ι 1 ψ hfix
      TcrisHom.UnramIsFullOn P
        (FLModule.rankOneUnit (WittMod p k 1) (WittMod.frob p k 1) p r₁ hr₁ u₁)
        (FLModule.rankOneUnit (WittMod p k 1) (WittMod.frob p k 1) p r₂ hr₂ u₂) ∧
      TcrisHom.UnramExt1Injective.{u, u, w, 0} P
        (FLModule.rankOneUnit (WittMod p k 1) (WittMod.frob p k 1) p r₁ hr₁ u₁)
        (FLModule.rankOneUnit (WittMod p k 1) (WittMod.frob p k 1) p r₂ hr₂ u₂))
    (hBase_RC : ∀ (r₁ : ℕ) (hr₁ : r₁ < p - 1) (u₁ : (@WittMod p ⟨hp.out⟩ k _ 1)ˣ)
      (d₂ : ℕ) (hd₂ : 0 < d₂) (r₂ : Fin d₂ → ℕ) (hr₂ : ∀ j, r₂ j < p - 1) (u₂ : kˣ),
      letI : Fact p.Prime := ⟨hp.out⟩
      let P := AcrisModUnramTarget (p := p) ι 1 ψ hfix
      TcrisHom.UnramIsFullOn P
        (FLModule.rankOneUnit (WittMod p k 1) (WittMod.frob p k 1) p r₁ hr₁ u₁)
        (FLModule.cyclicSimpleWittModOne (p := p) k hperf d₂ hd₂ r₂ hr₂ u₂) ∧
      TcrisHom.UnramExt1Injective.{u, u, w, 0} P
        (FLModule.rankOneUnit (WittMod p k 1) (WittMod.frob p k 1) p r₁ hr₁ u₁)
        (FLModule.cyclicSimpleWittModOne (p := p) k hperf d₂ hd₂ r₂ hr₂ u₂))
    (hBase_CR : ∀ (d₁ : ℕ) (hd₁ : 0 < d₁) (r₁ : Fin d₁ → ℕ) (hr₁ : ∀ j, r₁ j < p - 1) (u₁ : kˣ)
      (r₂ : ℕ) (hr₂ : r₂ < p - 1) (u₂ : (@WittMod p ⟨hp.out⟩ k _ 1)ˣ),
      letI : Fact p.Prime := ⟨hp.out⟩
      let P := AcrisModUnramTarget (p := p) ι 1 ψ hfix
      TcrisHom.UnramIsFullOn P
        (FLModule.cyclicSimpleWittModOne (p := p) k hperf d₁ hd₁ r₁ hr₁ u₁)
        (FLModule.rankOneUnit (WittMod p k 1) (WittMod.frob p k 1) p r₂ hr₂ u₂) ∧
      TcrisHom.UnramExt1Injective.{u, u, w, 0} P
        (FLModule.cyclicSimpleWittModOne (p := p) k hperf d₁ hd₁ r₁ hr₁ u₁)
        (FLModule.rankOneUnit (WittMod p k 1) (WittMod.frob p k 1) p r₂ hr₂ u₂))
    (hBase_CC : ∀ (d₁ : ℕ) (hd₁ : 0 < d₁) (r₁ : Fin d₁ → ℕ) (hr₁ : ∀ j, r₁ j < p - 1) (u₁ : kˣ)
      (d₂ : ℕ) (hd₂ : 0 < d₂) (r₂ : Fin d₂ → ℕ) (hr₂ : ∀ j, r₂ j < p - 1) (u₂ : kˣ),
      letI : Fact p.Prime := ⟨hp.out⟩
      let P := AcrisModUnramTarget (p := p) ι 1 ψ hfix
      TcrisHom.UnramIsFullOn P
        (FLModule.cyclicSimpleWittModOne (p := p) k hperf d₁ hd₁ r₁ hr₁ u₁)
        (FLModule.cyclicSimpleWittModOne (p := p) k hperf d₂ hd₂ r₂ hr₂ u₂) ∧
      TcrisHom.UnramExt1Injective.{u, u, w, 0} P
        (FLModule.cyclicSimpleWittModOne (p := p) k hperf d₁ hd₁ r₁ hr₁ u₁)
        (FLModule.cyclicSimpleWittModOne (p := p) k hperf d₂ hd₂ r₂ hr₂ u₂))
    {M N : FLModule.{u, u} (@WittMod p ⟨hp.out⟩ k _ 1) (@WittMod.frob p ⟨hp.out⟩ k _ _ 1) p}
    (hM : FLModule.HasCyclicSimpleDevissage (p := p) hperf M)
    (hN : FLModule.HasCyclicSimpleDevissage (p := p) hperf N) :
    let P := AcrisModUnramTarget (p := p) ι 1 ψ hfix
    TcrisHom.UnramIsFullOn P M N ∧ TcrisHom.UnramExt1Injective.{u, u, w, 0} P M N := by
  let P := AcrisModUnramTarget (p := p) ι 1 ψ hfix
  induction hM generalizing N with
  | zero M hsub =>
    exact ⟨TcrisHom.unram_isFullOn_of_subsingleton_left P hsub,
           TcrisHom.unram_ext1Injective_of_subsingleton_left P hsub⟩
  | rankOneUnit M r₁ hr₁ u₁ eM =>
    have hM_dev : FLModule.HasCyclicSimpleDevissage (p := p) hperf M :=
      FLModule.HasCyclicSimpleDevissage.rankOneUnit M r₁ hr₁ u₁ eM
    induction hN with
    | zero N hsub =>
      exact ⟨TcrisHom.unram_isFullOn_of_subsingleton_right P hsub,
             TcrisHom.unram_ext1Injective_of_subsingleton_right P hsub⟩
    | rankOneUnit N r₂ hr₂ u₂ eN =>
      have hB := hBase_RR r₁ r₂ hr₁ hr₂ u₁ u₂
      exact ⟨TcrisHom.unram_isFullOn_of_iso P eM eN hB.1,
             TcrisHom.unram_ext1Injective_of_iso P eM eN hB.2⟩
    | cyclicSimple N d₂ hd₂ r₂ hr₂ u₂ eN =>
      have hB := hBase_RC r₁ hr₁ u₁ d₂ hd₂ r₂ hr₂ u₂
      exact ⟨TcrisHom.unram_isFullOn_of_iso P eM eN hB.1,
             TcrisHom.unram_ext1Injective_of_iso P eM eN hB.2⟩
    | @ext N₁ N N₂ SN hN₁ hN₂ ih₁ ih₂ =>
      obtain ⟨_, hSN_exact, hSN_surj⟩ :=
        TcrisHom.shortExact_unram_of_cyclicSimpleDevissage (p := p) hperf ι ψ hfix SN hN₂
      refine ⟨TcrisHom.unram_full_of_strictShortExact_right P SN hSN_exact hSN_surj ih₁.1 ih₂.1 ih₁.2,
        TcrisHom.unram_ext1Injective_of_strictShortExact_right P SN hSN_surj
          (fun S => TcrisHom.map_surjective_of_cyclicSimpleDevissage (p := p) hperf ι ψ hfix hM_dev S)
          ih₂.1 ih₁.2 ih₂.2⟩
  | cyclicSimple M d₁ hd₁ r₁ hr₁ u₁ eM =>
    have hM_dev : FLModule.HasCyclicSimpleDevissage (p := p) hperf M :=
      FLModule.HasCyclicSimpleDevissage.cyclicSimple M d₁ hd₁ r₁ hr₁ u₁ eM
    induction hN with
    | zero N hsub =>
      exact ⟨TcrisHom.unram_isFullOn_of_subsingleton_right P hsub,
             TcrisHom.unram_ext1Injective_of_subsingleton_right P hsub⟩
    | rankOneUnit N r₂ hr₂ u₂ eN =>
      have hB := hBase_CR d₁ hd₁ r₁ hr₁ u₁ r₂ hr₂ u₂
      exact ⟨TcrisHom.unram_isFullOn_of_iso P eM eN hB.1,
             TcrisHom.unram_ext1Injective_of_iso P eM eN hB.2⟩
    | cyclicSimple N d₂ hd₂ r₂ hr₂ u₂ eN =>
      have hB := hBase_CC d₁ hd₁ r₁ hr₁ u₁ d₂ hd₂ r₂ hr₂ u₂
      exact ⟨TcrisHom.unram_isFullOn_of_iso P eM eN hB.1,
             TcrisHom.unram_ext1Injective_of_iso P eM eN hB.2⟩
    | @ext N₁ N N₂ SN hN₁ hN₂ ih₁ ih₂ =>
      obtain ⟨_, hSN_exact, hSN_surj⟩ :=
        TcrisHom.shortExact_unram_of_cyclicSimpleDevissage (p := p) hperf ι ψ hfix SN hN₂
      refine ⟨TcrisHom.unram_full_of_strictShortExact_right P SN hSN_exact hSN_surj ih₁.1 ih₂.1 ih₁.2,
        TcrisHom.unram_ext1Injective_of_strictShortExact_right P SN hSN_surj
          (fun S => TcrisHom.map_surjective_of_cyclicSimpleDevissage (p := p) hperf ι ψ hfix hM_dev S)
          ih₂.1 ih₁.2 ih₂.2⟩
  | @ext M₁ M M₂ SM hM₁ hM₂ ih₁ ih₂ =>
    have h1 := ih₁ hN
    have h2 := ih₂ hN
    have hM_dev : FLModule.HasCyclicSimpleDevissage (p := p) hperf M :=
      FLModule.HasCyclicSimpleDevissage.ext SM hM₁ hM₂
    refine ⟨TcrisHom.unram_full_of_strictShortExact_left P SM h1.1 h2.1 h2.2,
      TcrisHom.unram_ext1Injective_of_strictShortExact_left P SM
        (fun S => TcrisHom.map_surjective_of_cyclicSimpleDevissage (p := p) hperf ι ψ hfix hM_dev S)
        h1.1 h1.2 h2.2⟩

/-- **General Full Faithfulness on `HasCyclicSimpleDevissage` (without
`HasTorsionRankOneDevissage`):**
By `isFullOn_and_ext1Injective_of_cyclicSimpleDevissage` and `TcrisHom.map_injective_unram`,
`TcrisHom.map (AcrisModUnramTarget ι 1 ψ hfix)` is full and faithful on
`(M, N)` for all `M, N` in `HasCyclicSimpleDevissage`. -/
theorem TcrisHom.full_faithful_unram_of_cyclicSimpleDevissage.{u, w}
    {k : Type u} [Field k] [CharP k p] (hperf : Function.Surjective (frobenius k p))
    (ι : k →+* OFlat (p := p))
    {Γ : Type w} [Group Γ] (ψ : Γ →* Gp p) (hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x)
    (hBase_RR : ∀ (r₁ r₂ : ℕ) (hr₁ : r₁ < p - 1) (hr₂ : r₂ < p - 1)
      (u₁ u₂ : (@WittMod p ⟨hp.out⟩ k _ 1)ˣ),
      letI : Fact p.Prime := ⟨hp.out⟩
      let P := AcrisModUnramTarget (p := p) ι 1 ψ hfix
      TcrisHom.UnramIsFullOn P
        (FLModule.rankOneUnit (WittMod p k 1) (WittMod.frob p k 1) p r₁ hr₁ u₁)
        (FLModule.rankOneUnit (WittMod p k 1) (WittMod.frob p k 1) p r₂ hr₂ u₂) ∧
      TcrisHom.UnramExt1Injective.{u, u, w, 0} P
        (FLModule.rankOneUnit (WittMod p k 1) (WittMod.frob p k 1) p r₁ hr₁ u₁)
        (FLModule.rankOneUnit (WittMod p k 1) (WittMod.frob p k 1) p r₂ hr₂ u₂))
    (hBase_RC : ∀ (r₁ : ℕ) (hr₁ : r₁ < p - 1) (u₁ : (@WittMod p ⟨hp.out⟩ k _ 1)ˣ)
      (d₂ : ℕ) (hd₂ : 0 < d₂) (r₂ : Fin d₂ → ℕ) (hr₂ : ∀ j, r₂ j < p - 1) (u₂ : kˣ),
      letI : Fact p.Prime := ⟨hp.out⟩
      let P := AcrisModUnramTarget (p := p) ι 1 ψ hfix
      TcrisHom.UnramIsFullOn P
        (FLModule.rankOneUnit (WittMod p k 1) (WittMod.frob p k 1) p r₁ hr₁ u₁)
        (FLModule.cyclicSimpleWittModOne (p := p) k hperf d₂ hd₂ r₂ hr₂ u₂) ∧
      TcrisHom.UnramExt1Injective.{u, u, w, 0} P
        (FLModule.rankOneUnit (WittMod p k 1) (WittMod.frob p k 1) p r₁ hr₁ u₁)
        (FLModule.cyclicSimpleWittModOne (p := p) k hperf d₂ hd₂ r₂ hr₂ u₂))
    (hBase_CR : ∀ (d₁ : ℕ) (hd₁ : 0 < d₁) (r₁ : Fin d₁ → ℕ) (hr₁ : ∀ j, r₁ j < p - 1) (u₁ : kˣ)
      (r₂ : ℕ) (hr₂ : r₂ < p - 1) (u₂ : (@WittMod p ⟨hp.out⟩ k _ 1)ˣ),
      letI : Fact p.Prime := ⟨hp.out⟩
      let P := AcrisModUnramTarget (p := p) ι 1 ψ hfix
      TcrisHom.UnramIsFullOn P
        (FLModule.cyclicSimpleWittModOne (p := p) k hperf d₁ hd₁ r₁ hr₁ u₁)
        (FLModule.rankOneUnit (WittMod p k 1) (WittMod.frob p k 1) p r₂ hr₂ u₂) ∧
      TcrisHom.UnramExt1Injective.{u, u, w, 0} P
        (FLModule.cyclicSimpleWittModOne (p := p) k hperf d₁ hd₁ r₁ hr₁ u₁)
        (FLModule.rankOneUnit (WittMod p k 1) (WittMod.frob p k 1) p r₂ hr₂ u₂))
    (hBase_CC : ∀ (d₁ : ℕ) (hd₁ : 0 < d₁) (r₁ : Fin d₁ → ℕ) (hr₁ : ∀ j, r₁ j < p - 1) (u₁ : kˣ)
      (d₂ : ℕ) (hd₂ : 0 < d₂) (r₂ : Fin d₂ → ℕ) (hr₂ : ∀ j, r₂ j < p - 1) (u₂ : kˣ),
      letI : Fact p.Prime := ⟨hp.out⟩
      let P := AcrisModUnramTarget (p := p) ι 1 ψ hfix
      TcrisHom.UnramIsFullOn P
        (FLModule.cyclicSimpleWittModOne (p := p) k hperf d₁ hd₁ r₁ hr₁ u₁)
        (FLModule.cyclicSimpleWittModOne (p := p) k hperf d₂ hd₂ r₂ hr₂ u₂) ∧
      TcrisHom.UnramExt1Injective.{u, u, w, 0} P
        (FLModule.cyclicSimpleWittModOne (p := p) k hperf d₁ hd₁ r₁ hr₁ u₁)
        (FLModule.cyclicSimpleWittModOne (p := p) k hperf d₂ hd₂ r₂ hr₂ u₂))
    {M N : FLModule.{u, u} (@WittMod p ⟨hp.out⟩ k _ 1) (@WittMod.frob p ⟨hp.out⟩ k _ _ 1) p}
    (hM : FLModule.HasCyclicSimpleDevissage (p := p) hperf M)
    (hN : FLModule.HasCyclicSimpleDevissage (p := p) hperf N)
    (hM_fl : IsFiniteLength (@WittMod p ⟨hp.out⟩ k _ 1) M.Carrier)
    (hN_fl : IsFiniteLength (@WittMod p ⟨hp.out⟩ k _ 1) N.Carrier)
    (hFaith_sub : ∀ (u₁ u₂ : FLModule.Hom M N),
      letI : Fact p.Prime := ⟨hp.out⟩
      let hStrict := FLModule.Hom.isStrict_wittMod (p := p) hperf le_rfl hM_fl hN_fl (FLModule.Hom.sub u₁ u₂)
      let I := FLModule.rangeOfStrict (σ := WittMod.frobEquiv p hperf 1) (FLModule.Hom.sub u₁ u₂) hStrict
      Function.Surjective (TcrisHom.map (AcrisModUnramTarget (p := p) ι 1 ψ hfix)
        (FLModule.range_coker_strictShortExactGeneral (σ := WittMod.frobEquiv p hperf 1)
          (FLModule.Hom.sub u₁ u₂) hStrict).ι) ∧
      (Nontrivial I.Carrier → Nontrivial (TcrisHom I (AcrisModUnramTarget (p := p) ι 1 ψ hfix)))) :
    let P := AcrisModUnramTarget (p := p) ι 1 ψ hfix
    Function.Injective (TcrisHom.map P (M := M) (N := N)) ∧
    TcrisHom.UnramIsFullOn P M N ∧
    TcrisHom.UnramExt1Injective.{u, u, w, 0} P M N := by
  have hFE := TcrisHom.isFullOn_and_ext1Injective_of_cyclicSimpleDevissage (p := p)
    hperf ι ψ hfix hBase_RR hBase_RC hBase_CR hBase_CC hM hN
  refine ⟨fun u₁ u₂ heq => ?_, hFE.1, hFE.2⟩
  exact TcrisHom.map_injective_unram hperf ι le_rfl ψ hfix hM_fl hN_fl u₁ u₂
    (hFaith_sub u₁ u₂).1 (hFaith_sub u₁ u₂).2 heq

/-- **Full-Faithfulness Lifting to `UnramCoeffRing p k 1 A = W_1(k) ⊗_{𝔽_p} A` (without
`HasTorsionRankOneDevissage`):**
Whenever `M.toWittFL` and `N.toWittFL` satisfy `full_faithful_unram_of_cyclicSimpleDevissage`,
every `Γ`-equivariant `A`-linear map `α : TcrisHom N.toWittFL P →+ TcrisHom M.toWittFL P` is
realized by a unique `UnramCoeffRing p k 1 A`-linear FL morphism `U : FLModule.Hom M N`. -/
theorem TcrisHom.full_faithful_unramCoeff_of_cyclicSimpleDevissage
    {k : Type*} [Field k] [CharP k p] (hperf : Function.Surjective (frobenius k p))
    {A : Type*} [CommRing A] [Algebra (ZMod (p ^ 1)) A]
    (ι : k →+* OFlat (p := p))
    {Γ : Type*} [Group Γ] (ψ : Γ →* Gp p) (hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x)
    {M N : FLModule (@UnramCoeffRing p ⟨hp.out⟩ k _ 1 A _ _)
      (@UnramCoeffRing.frob p ⟨hp.out⟩ k _ _ 1 A _ _) p}
    (hFF :
      letI : Fact p.Prime := ⟨hp.out⟩
      let P := AcrisModUnramTarget (p := p) ι 1 ψ hfix
      Function.Injective (TcrisHom.map P
        (M := M.toWittFL p k 1 A hperf) (N := N.toWittFL p k 1 A hperf)) ∧
      TcrisHom.UnramIsFullOn P (M.toWittFL p k 1 A hperf) (N.toWittFL p k 1 A hperf))
    (α : TcrisHom (@FLModule.toWittFL p ⟨hp.out⟩ k _ _ 1 A _ _ hperf N)
        (AcrisModUnramTarget (p := p) ι 1 ψ hfix) →+
      TcrisHom (@FLModule.toWittFL p ⟨hp.out⟩ k _ _ 1 A _ _ hperf M)
        (AcrisModUnramTarget (p := p) ι 1 ψ hfix))
    (hG : TcrisHom.UnramIsGaloisEquiv (AcrisModUnramTarget (p := p) ι 1 ψ hfix) α)
    (hA : ∀ (a : A) (t : TcrisHom (@FLModule.toWittFL p ⟨hp.out⟩ k _ _ 1 A _ _ hperf N)
        (AcrisModUnramTarget (p := p) ι 1 ψ hfix)),
      α (TcrisHom.map (AcrisModUnramTarget (p := p) ι 1 ψ hfix)
          (@FLModule.Hom.smulCoeffWitt p ⟨hp.out⟩ k _ _ 1 A _ _ hperf N a) t) =
        TcrisHom.map (AcrisModUnramTarget (p := p) ι 1 ψ hfix)
          (@FLModule.Hom.smulCoeffWitt p ⟨hp.out⟩ k _ _ 1 A _ _ hperf M a) (α t)) :
    haveI : Fact p.Prime := ⟨hp.out⟩
    ∃! U : FLModule.Hom M N,
      TcrisHom.map (AcrisModUnramTarget (p := p) ι 1 ψ hfix)
        (U.restrictScalars (UnramCoeffRing.includeLeft p k 1 A)
          (UnramCoeffRing.frob_includeLeft p k 1 A)
          (UnramCoeffRing.frob_surjective p k 1 A hperf)) = α := by
  have : Fact p.Prime := ⟨hp.out⟩
  exact TcrisHom.full_faithful_unramCoeff_of_wittFullFaithful p k 1 A hperf
    (AcrisModUnramTarget (p := p) ι 1 ψ hfix) hFF.1 hFF.2 α hG hA

end RankOneUnitAndCyclicExt1

/-! ============================================================================================
## Section 3: Essential-Image Subquotient Closure (Fontaine–Laffaille 1982, Theorem 6.1(c))
============================================================================================ -/

section SubquotientClosure

/-! ### Section 3a: `FLModule.StrictSubmodule` Operations & Realization Equivalences -/

/-- The zero strict FL submodule `⊥ ⊆ M`. -/
def FLModule.StrictSubmodule.bot {R : Type*} [CommRing R] {σ : R →+* R} {q : ℕ}
    (M : FLModule R σ q) : FLModule.StrictSubmodule M where
  carrier := ⊥
  divFrob_mem i x hx := by
    have hx0 : x = 0 := Subtype.ext ((Submodule.mem_bot R).mp hx)
    rw [hx0, map_zero]; exact Submodule.zero_mem _
  span_divFrob := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨_, ⟨i, rfl⟩, ⟨x, hx, rfl⟩⟩
      have hx0 : x = 0 := Subtype.ext ((Submodule.mem_bot R).mp hx)
      rw [hx0, map_zero]; exact Submodule.zero_mem _
    · exact bot_le

/-- The full strict FL submodule `⊤ ⊆ M`. -/
def FLModule.StrictSubmodule.top {R : Type*} [CommRing R] {σ : R →+* R} {q : ℕ}
    (M : FLModule R σ q) : FLModule.StrictSubmodule M where
  carrier := ⊤
  divFrob_mem _ _ _ := trivial
  span_divFrob := by
    have heq : (⋃ i : Fin (q - 1),
          { y : M.Carrier | ∃ x : M.fil i.1, x.1 ∈ (⊤ : Submodule R M.Carrier) ∧ y = M.divFrob i.1 x }) =
        ⋃ i : Fin (q - 1), Set.range (M.divFrob i.1) := by
      ext y; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Submodule.mem_top, true_and, Set.mem_range]
      exact ⟨fun ⟨i, x, h⟩ => ⟨i, x, h.symm⟩, fun ⟨i, x, h⟩ => ⟨i, x, h.symm⟩⟩
    rw [heq]
    exact M.span_range_divFrob

/-- Canonical FL isomorphism `(StrictSubmodule.bot M).quotientFL ≅ M`. -/
def FLModule.StrictSubmodule.botQuotientIso {R : Type*} [CommRing R] {σ : R →+* R} {q : ℕ}
    (M : FLModule R σ q) :
    FLModule.Iso (FLModule.StrictSubmodule.bot M).quotientFL M := by
  let K := FLModule.StrictSubmodule.bot M
  have hmkQ_inj : Function.Injective K.carrier.mkQ := by
    intro x y h
    have hsub : x - y ∈ (⊥ : Submodule R M.Carrier) := (Submodule.Quotient.eq K.carrier).mp h
    exact sub_eq_zero.mp ((Submodule.mem_bot R).mp hsub)
  let e : (M.Carrier ⧸ K.carrier) ≃ₗ[R] M.Carrier :=
    (LinearEquiv.ofBijective K.carrier.mkQ ⟨hmkQ_inj, Submodule.mkQ_surjective K.carrier⟩).symm
  have he_mkQ : ∀ m : M.Carrier, e (K.carrier.mkQ m) = m := fun m =>
    (LinearEquiv.ofBijective K.carrier.mkQ ⟨hmkQ_inj, Submodule.mkQ_surjective K.carrier⟩).symm_apply_apply m
  have hmkQ_e : ∀ z : M.Carrier ⧸ K.carrier, K.carrier.mkQ (e z) = z := fun z =>
    (LinearEquiv.ofBijective K.carrier.mkQ ⟨hmkQ_inj, Submodule.mkQ_surjective K.carrier⟩).apply_symm_apply z
  refine
    { hom :=
        { toLinearMap := e.toLinearMap
          map_fil := fun i => by
            rintro _ ⟨_, ⟨m, hm, rfl⟩, rfl⟩
            change e (K.carrier.mkQ m) ∈ M.fil i
            rw [he_mkQ m]; exact hm
          comm_divFrob := fun i z => by
            obtain ⟨m, hm, hmz⟩ := z.2
            have he_z : e z.1 = m := by rw [← hmz]; exact he_mkQ m
            have hdiv_q : K.quotientFL.divFrob i z = K.carrier.mkQ (M.divFrob i ⟨m, hm⟩) := by
              have hz' : z = ⟨K.mkQHom.toLinearMap m, K.mkQHom.map_fil i ⟨m, hm, rfl⟩⟩ := Subtype.ext hmz.symm
              rw [hz', ← K.mkQHom.comm_divFrob i ⟨m, hm⟩]; rfl
            change e (K.quotientFL.divFrob i z) = M.divFrob i ⟨e z.1, _⟩
            rw [hdiv_q, he_mkQ]
            congr 1; exact Subtype.ext he_z.symm }
      inv := K.mkQHom
      hom_inv := FLModule.Hom.ext fun m => he_mkQ m
      inv_hom := FLModule.Hom.ext fun z => hmkQ_e z }

/-- Canonical FL isomorphism `(StrictSubmodule.top M).toFLModule ≅ M`. -/
def FLModule.StrictSubmodule.topToFLIso {R : Type*} [CommRing R] {σ : R →+* R} {q : ℕ}
    (M : FLModule R σ q) :
    FLModule.Iso (FLModule.StrictSubmodule.top M).toFLModule M where
  hom := (FLModule.StrictSubmodule.top M).subtypeHom
  inv :=
    { toLinearMap :=
        { toFun := fun m => ⟨m, trivial⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      map_fil := fun i => by rintro _ ⟨m, hm, rfl⟩; exact hm
      comm_divFrob := fun _ _ => rfl }
  hom_inv := FLModule.Hom.ext fun _ => rfl
  inv_hom := FLModule.Hom.ext fun _ => Subtype.ext rfl

/-- Pushforward of a strict FL submodule `K₁` along the injection `S.ι : M₁ → M` of a strict short
exact sequence `S : StrictShortExact M₁ M M₂`. -/
def FLModule.StrictSubmodule.mapStrict {R : Type*} [CommRing R] {σ : R →+* R} {q : ℕ}
    {M₁ M M₂ : FLModule R σ q} (S : FLModule.StrictShortExact M₁ M M₂)
    (K₁ : FLModule.StrictSubmodule M₁) : FLModule.StrictSubmodule M :=
  FLModule.StrictSubmodule.ofStrictHom (FLModule.Hom.comp S.ι K₁.subtypeHom) (fun i => by
    apply le_antisymm
    · exact le_inf ((FLModule.Hom.comp S.ι K₁.subtypeHom).map_fil i)
        (fun _ ⟨x, _, h⟩ => ⟨x, h⟩)
    · rintro _ ⟨hmF, ⟨⟨a, haK⟩, rfl⟩⟩
      have h1 : S.ι.toLinearMap a ∈ M.fil i ⊓ LinearMap.range S.ι.toLinearMap := ⟨hmF, ⟨a, rfl⟩⟩
      rw [← S.strict_ι i] at h1
      rcases h1 with ⟨a', ha'F, ha'eq⟩
      exact ⟨⟨a, haK⟩, S.inj ha'eq ▸ ha'F, rfl⟩)

/-- Pullback (preimage) of a strict FL submodule `K₂` along the surjection `S.π : M → M₂` of a
strict short exact sequence `S : StrictShortExact M₁ M M₂`. -/
def FLModule.StrictSubmodule.comapStrict {R : Type*} [CommRing R] {σ : R →+* R} {q : ℕ}
    {M₁ M M₂ : FLModule R σ q} (S : FLModule.StrictShortExact M₁ M M₂)
    (K₂ : FLModule.StrictSubmodule M₂) : FLModule.StrictSubmodule M where
  carrier := Submodule.comap S.π.toLinearMap K₂.carrier
  divFrob_mem i x hx := by
    change S.π.toLinearMap (M.divFrob i x) ∈ K₂.carrier
    rw [S.π.comm_divFrob i x]
    exact K₂.divFrob_mem i ⟨S.π.toLinearMap x.1, S.π.map_fil i ⟨x.1, x.2, rfl⟩⟩ hx
  span_divFrob := by
    let Sp : Submodule R M.Carrier :=
      Submodule.span R (⋃ i : Fin (q - 1),
        { y : M.Carrier | ∃ x : M.fil i.1, x.1 ∈ Submodule.comap S.π.toLinearMap K₂.carrier ∧
            y = M.divFrob i.1 x })
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨_, ⟨i, rfl⟩, ⟨x, hx, rfl⟩⟩
      change S.π.toLinearMap (M.divFrob i.1 x) ∈ K₂.carrier
      rw [S.π.comm_divFrob i.1 x]
      exact K₂.divFrob_mem i.1 ⟨S.π.toLinearMap x.1, S.π.map_fil i.1 ⟨x.1, x.2, rfl⟩⟩ hx
    · -- First show `range S.ι ≤ Sp`.
      have hι_le : LinearMap.range S.ι.toLinearMap ≤ Sp := by
        rintro _ ⟨a, rfl⟩
        have ha : a ∈ Submodule.span R (⋃ i : Fin (q - 1), Set.range (M₁.divFrob i.1)) := by
          rw [M₁.span_range_divFrob]; trivial
        refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
        · rintro _ ⟨_, ⟨i, rfl⟩, ⟨x, rfl⟩⟩
          rw [S.ι.comm_divFrob i.1 x]
          refine Submodule.subset_span (Set.mem_iUnion.mpr ⟨i, ⟨S.ι.toLinearMap x.1, S.ι.map_fil i.1 ⟨x.1, x.2, rfl⟩⟩, ?_, rfl⟩)
          change S.π.toLinearMap (S.ι.toLinearMap x.1) ∈ K₂.carrier
          rw [LinearMap.mem_ker.mp (S.exact ▸ ⟨x.1, rfl⟩)]
          exact K₂.carrier.zero_mem
        · rw [map_zero]; exact Submodule.zero_mem Sp
        · intro a₁ a₂ _ _ h₁ h₂; rw [map_add]; exact Submodule.add_mem Sp h₁ h₂
        · intro r a₁ _ h₁; rw [map_smul]; exact Submodule.smul_mem Sp r h₁
      -- Next show `K₂.carrier ≤ Submodule.map S.π Sp`.
      have hK₂_le : K₂.carrier ≤ Submodule.map S.π.toLinearMap Sp := by
        rw [← K₂.span_divFrob, Submodule.span_le]
        rintro _ ⟨_, ⟨i, rfl⟩, ⟨y, hyK, rfl⟩⟩
        have hyF : y.1 ∈ Submodule.map S.π.toLinearMap (M.fil i.1) := by
          rw [S.strict_π i.1]; exact y.2
        rcases hyF with ⟨m, hmF, hmy⟩
        have hmK : m ∈ Submodule.comap S.π.toLinearMap K₂.carrier := by
          change S.π.toLinearMap m ∈ K₂.carrier; rwa [hmy]
        refine ⟨M.divFrob i.1 ⟨m, hmF⟩, Submodule.subset_span (Set.mem_iUnion.mpr ⟨i, ⟨m, hmF⟩, hmK, rfl⟩), ?_⟩
        rw [S.π.comm_divFrob i.1 ⟨m, hmF⟩]
        congr 1; exact Subtype.ext hmy
      -- Combine: for `m ∈ comap S.π K₂`, `S.π m ∈ map S.π Sp`, so `m - z ∈ ker S.π = range S.ι ≤ Sp`.
      intro m hm
      obtain ⟨z, hzSp, hzm⟩ := hK₂_le hm
      have hdiff : m - z ∈ LinearMap.range S.ι.toLinearMap := by
        rw [S.exact, LinearMap.mem_ker, map_sub, hzm, sub_self]
      have hm_eq : m = z + (m - z) := by abel
      rw [hm_eq]
      exact Submodule.add_mem Sp hzSp (hι_le hdiff)

/-- Bridge from `FLModule.StrictSubmodule (M.modPow hsat_p n)` to
`PrescribedLatticeRealization.StrictFLSubmodule M hsat_p n`. -/
def FLModule.StrictSubmodule.toStrictFLSubmodule {p : ℕ} [ThePrime p]
    {M : FLModule ℤ_[p] (RingHom.id ℤ_[p]) p}
    {hsat_p : ∀ (i : ℕ) (x : M.Carrier), (p : ℤ_[p]) • x ∈ M.fil i → x ∈ M.fil i}
    {n : ℕ} (K : FLModule.StrictSubmodule (M.modPow hsat_p n)) :
    StrictFLSubmodule M hsat_p n where
  carrier := K.carrier
  divFrob_mem := K.divFrob_mem
  span_divFrob := K.span_divFrob

/-- **Realization Isomorphisms from a Strict FL Submodule:**
If `K : FLModule.StrictSubmodule M` satisfies `(TcrisHom.map P K.mkQHom).range = W` and
`TcrisHom.map P K.subtypeHom` is surjective, then we obtain explicit `Γ`-equivariant additive
isomorphisms:
1. `TcrisHom K.quotientFL P ≃+ W`, and
2. `(TcrisHom M P ⧸ W) ≃+ TcrisHom K.toFLModule P`. -/
def TcrisHom.subquotient_equivs_of_realizes {R : Type*} [CommRing R] {σ : R →+* R} {q : ℕ}
    {Γ : Type*} [Group Γ] (P : FLPeriodTarget R σ q Γ)
    {M : FLModule R σ q} (K : FLModule.StrictSubmodule M)
    (W : AddSubgroup (TcrisHom M P))
    (hW : (TcrisHom.map P K.mkQHom).range = W)
    (hsurj : Function.Surjective (TcrisHom.map P K.subtypeHom)) :
    (TcrisHom K.quotientFL P ≃+ W) × ((TcrisHom M P ⧸ W) ≃+ TcrisHom K.toFLModule P) := by
  have hinj : Function.Injective (TcrisHom.map P K.mkQHom) :=
    TcrisHom.map_π_injective P K.strictShortExact
  have hker : (TcrisHom.map P K.subtypeHom).ker = W := by
    ext t
    rw [AddMonoidHom.mem_ker, ← hW, AddMonoidHom.mem_range]
    exact TcrisHom.map_ι_eq_zero_iff_exists_π P K.strictShortExact t
  let fW : TcrisHom K.quotientFL P →+ W :=
    { toFun := fun f => ⟨TcrisHom.map P K.mkQHom f, hW ▸ ⟨f, rfl⟩⟩
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun f₁ f₂ => Subtype.ext (map_add _ f₁ f₂) }
  refine ⟨AddEquiv.ofBijective fW
    ⟨fun f₁ f₂ h => hinj (congrArg Subtype.val h), fun ⟨y, hy⟩ => by
      rw [← hW] at hy
      rcases hy with ⟨f, rfl⟩
      exact ⟨f, rfl⟩⟩,
    (QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective (TcrisHom.map P K.subtypeHom) hsurj)⟩

/-! ### Section 3b: Fontaine–Laffaille §6.5 Inductive Step (`subquotient_closure_of_strictShortExact`) -/

set_option maxHeartbeats 1200000 in
/-- **Fontaine–Laffaille (1982, §6.5) Inductive Step for Essential-Image Subquotient Closure:**
Given a strict short exact sequence `S : FLModule.StrictShortExact M₁ M M₂` over arbitrary
`(R, σ, q)` and a `Γ`-stable `AddSubgroup` `W ≤ TcrisHom M P`:
suppose `W₂ := W.comap (TcrisHom.map P S.π)` is realized by `K₂ : StrictSubmodule M₂`,
`W₁ := W.map (TcrisHom.map P S.ι)` is realized by `K₁ : StrictSubmodule M₁`,
`TcrisHom (-, P)` is exact on `S`, `K₂`, and `K₁`, and both `UnramExt1Injective P K₂.toFLModule K₁.quotientFL`
and `UnramIsFullOn P K₂.toFLModule K₁.quotientFL` hold.
Then there exists `K : FLModule.StrictSubmodule M` such that:
1. `(TcrisHom.map P K.mkQHom).range = W`,
2. `Nonempty (FLModule.StrictShortExact K₁.toFLModule K.toFLModule K₂.toFLModule)`, and
3. `Nonempty (FLModule.StrictShortExact K₁.quotientFL K.quotientFL K₂.quotientFL)`. -/
theorem TcrisHom.subquotient_closure_of_strictShortExact.{u, v, w, wP}
    {R : Type u} [CommRing R] {σ : R →+* R} {q : ℕ}
    {Γ : Type w} [Group Γ] (P : FLPeriodTarget.{u, w, wP} R σ q Γ)
    {M₁ M M₂ : FLModule.{u, v} R σ q}
    (S : FLModule.StrictShortExact M₁ M M₂)
    (W : AddSubgroup (TcrisHom M P))
    (hW_gal : ∀ (g : Γ) (t : TcrisHom M P), t ∈ W → TcrisHom.galAction M P g t ∈ W)
    (K₂ : FLModule.StrictSubmodule M₂)
    (hK₂ : (TcrisHom.map P K₂.mkQHom).range = W.comap (TcrisHom.map P S.π))
    (K₁ : FLModule.StrictSubmodule M₁)
    (hK₁ : (TcrisHom.map P K₁.mkQHom).range = W.map (TcrisHom.map P S.ι))
    (_hS_surj : Function.Surjective (TcrisHom.map P S.ι))
    (hExt1 : ∀ (E : FLModule.{u, v} R σ q) (SE : FLModule.StrictShortExact K₁.quotientFL E K₂.toFLModule),
      (∀ (c : ℕ), (∀ m : M.Carrier, c • m = 0) → ∀ e : E.Carrier, c • e = 0) →
      TcrisHom.UnramGaloisSplits P SE → SE.Splits)
    (hFull : TcrisHom.UnramIsFullOn P K₂.toFLModule K₁.quotientFL) :
    ∃ K : FLModule.StrictSubmodule M,
      (TcrisHom.map P K.mkQHom).range = W ∧
      Nonempty (FLModule.StrictShortExact K₁.toFLModule K.toFLModule K₂.toFLModule) ∧
      Nonempty (FLModule.StrictShortExact K₁.quotientFL K.quotientFL K₂.quotientFL) := by
  classical
  -- Step 1: Form `N = S.π⁻¹(K₂) ⊆ M` (`StrictSubmodule M`), `K₁' = S.ι(K₁) ⊆ N`, and `Q = N / K₁'`.
  let Nsub : FLModule.StrictSubmodule M := K₂.comapStrict S
  let N : FLModule R σ q := Nsub.toFLModule
  have hι_mem_N : ∀ a : M₁.Carrier, S.ι.toLinearMap a ∈ Nsub.carrier := fun a => by
    change S.π.toLinearMap (S.ι.toLinearMap a) ∈ K₂.carrier
    rw [LinearMap.mem_ker.mp (S.exact ▸ ⟨a, rfl⟩)]
    exact K₂.carrier.zero_mem
  let SN : FLModule.StrictShortExact M₁ N K₂.toFLModule :=
    { ι :=
        { toLinearMap :=
            { toFun := fun a => ⟨S.ι.toLinearMap a, hι_mem_N a⟩
              map_add' := fun a₁ a₂ => Subtype.ext (map_add S.ι.toLinearMap a₁ a₂)
              map_smul' := fun r a => Subtype.ext (map_smul S.ι.toLinearMap r a) }
          map_fil := fun i => by rintro _ ⟨a, ha, rfl⟩; exact S.ι.map_fil i ⟨a, ha, rfl⟩
          comm_divFrob := fun i x => Subtype.ext (S.ι.comm_divFrob i x) }
      π :=
        { toLinearMap :=
            { toFun := fun z => ⟨S.π.toLinearMap z.1, z.2⟩
              map_add' := fun z₁ z₂ => Subtype.ext (map_add S.π.toLinearMap z₁.1 z₂.1)
              map_smul' := fun r z => Subtype.ext (map_smul S.π.toLinearMap r z.1) }
          map_fil := fun i => by rintro _ ⟨z, hz, rfl⟩; exact S.π.map_fil i ⟨z.1, hz, rfl⟩
          comm_divFrob := fun i z => Subtype.ext (S.π.comm_divFrob i ⟨z.1.1, z.2⟩) }
      inj := fun a₁ a₂ h => S.inj (congrArg Subtype.val h)
      surj := fun ⟨y, hy⟩ => by
        obtain ⟨m, rfl⟩ := S.surj y
        exact ⟨⟨m, hy⟩, Subtype.ext rfl⟩
      exact := by
        ext ⟨m, hm⟩
        constructor
        · rintro ⟨a, ha⟩
          have h1 : S.ι.toLinearMap a = m := congrArg Subtype.val ha
          apply Subtype.ext; change S.π.toLinearMap m = 0
          rw [← h1]; exact LinearMap.mem_ker.mp (S.exact ▸ ⟨a, rfl⟩)
        · intro hker
          have h0 : S.π.toLinearMap m = 0 := congrArg Subtype.val hker
          rcases (S.exact.symm ▸ LinearMap.mem_ker.mpr h0 : m ∈ LinearMap.range S.ι.toLinearMap) with ⟨a, ha⟩
          exact ⟨a, Subtype.ext ha⟩
      strict_ι := fun i => by
        ext ⟨m, hm⟩
        constructor
        · rintro ⟨a, ha, hma⟩
          have hval : S.ι.toLinearMap a = m := congrArg Subtype.val hma
          refine ⟨?_, ⟨a, hma⟩⟩
          change m ∈ M.fil i
          rw [← hval]; exact S.ι.map_fil i ⟨a, ha, rfl⟩
        · rintro ⟨hmF, ⟨a, hma⟩⟩
          have hval : S.ι.toLinearMap a = m := congrArg Subtype.val hma
          have h1 : S.ι.toLinearMap a ∈ M.fil i ⊓ LinearMap.range S.ι.toLinearMap :=
            ⟨by rw [hval]; exact hmF, ⟨a, rfl⟩⟩
          rw [← S.strict_ι i] at h1
          rcases h1 with ⟨a', ha'F, ha'eq⟩
          exact ⟨a, S.inj ha'eq ▸ ha'F, hma⟩
      strict_π := fun i => by
        ext ⟨y, hy⟩
        constructor
        · rintro ⟨⟨m, hm⟩, hmF, hmy⟩
          have hval : S.π.toLinearMap m = y := congrArg Subtype.val hmy
          change y ∈ M₂.fil i
          rw [← hval]; exact S.π.map_fil i ⟨m, hmF, rfl⟩
        · intro hyF
          have hy' : y ∈ Submodule.map S.π.toLinearMap (M.fil i) := by rw [S.strict_π i]; exact hyF
          rcases hy' with ⟨m, hmF, rfl⟩
          exact ⟨⟨m, hy⟩, hmF, Subtype.ext rfl⟩ }
  let K₁' : FLModule.StrictSubmodule N := K₁.mapStrict SN
  let Q : FLModule R σ q := K₁'.quotientFL
  -- Step 2: Build the strict short exact sequence `S' : 0 → K₁.quotientFL → Q → K₂.toFLModule → 0`.
  let ι'Lin : K₁.quotientFL.Carrier →ₗ[R] Q.Carrier :=
    Submodule.liftQ K₁.carrier (K₁'.carrier.mkQ.comp SN.ι.toLinearMap) (fun a ha => by
      change K₁'.carrier.mkQ (SN.ι.toLinearMap a) = 0
      exact (Submodule.Quotient.mk_eq_zero K₁'.carrier).mpr ⟨⟨a, ha⟩, rfl⟩)
  let π'Lin : Q.Carrier →ₗ[R] K₂.toFLModule.Carrier :=
    Submodule.liftQ K₁'.carrier SN.π.toLinearMap (by
      rintro _ ⟨⟨a, _⟩, rfl⟩
      rw [LinearMap.mem_ker]
      exact LinearMap.mem_ker.mp (SN.exact ▸ ⟨a, rfl⟩))
  let S' : FLModule.StrictShortExact K₁.quotientFL Q K₂.toFLModule :=
    { ι :=
        { toLinearMap := ι'Lin
          map_fil := fun i => by
            rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
            exact ⟨SN.ι.toLinearMap a, SN.ι.map_fil i ⟨a, ha, rfl⟩, rfl⟩
          comm_divFrob := fun i y => by
            obtain ⟨a, ha, hay⟩ := y.2
            have hy_eq : y = ⟨K₁.mkQHom.toLinearMap a, K₁.mkQHom.map_fil i ⟨a, ha, rfl⟩⟩ := Subtype.ext hay.symm
            have hdiv1 : K₁.quotientFL.divFrob i y = K₁.carrier.mkQ (M₁.divFrob i ⟨a, ha⟩) := by
              rw [hy_eq, ← K₁.mkQHom.comm_divFrob i ⟨a, ha⟩]; rfl
            change ι'Lin (K₁.quotientFL.divFrob i y) = Q.divFrob i ⟨ι'Lin y.1, _⟩
            rw [hdiv1]
            have hLHS : ι'Lin (K₁.carrier.mkQ (M₁.divFrob i ⟨a, ha⟩)) =
                K₁'.carrier.mkQ (SN.ι.toLinearMap (M₁.divFrob i ⟨a, ha⟩)) := rfl
            rw [hLHS, SN.ι.comm_divFrob i ⟨a, ha⟩]
            have hRHS : ∀ hmem, Q.divFrob i ⟨ι'Lin y.1, hmem⟩ =
                K₁'.carrier.mkQ (N.divFrob i ⟨SN.ι.toLinearMap a, SN.ι.map_fil i ⟨a, ha, rfl⟩⟩) := fun hmem => by
              have hsub : (⟨ι'Lin y.1, hmem⟩ : Q.fil i) =
                  ⟨K₁'.mkQHom.toLinearMap (SN.ι.toLinearMap a),
                    K₁'.mkQHom.map_fil i ⟨SN.ι.toLinearMap a, SN.ι.map_fil i ⟨a, ha, rfl⟩, rfl⟩⟩ :=
                Subtype.ext (congrArg ι'Lin hay.symm)
              rw [hsub, ← K₁'.mkQHom.comm_divFrob i ⟨SN.ι.toLinearMap a, SN.ι.map_fil i ⟨a, ha, rfl⟩⟩]; rfl
            exact (hRHS _).symm }
      π :=
        { toLinearMap := π'Lin
          map_fil := fun i => by
            rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
            exact SN.π.map_fil i ⟨z, hz, rfl⟩
          comm_divFrob := fun i y => by
            obtain ⟨z, hz, hzy⟩ := y.2
            have hy_eq : y = ⟨K₁'.mkQHom.toLinearMap z, K₁'.mkQHom.map_fil i ⟨z, hz, rfl⟩⟩ := Subtype.ext hzy.symm
            have hdivQ : Q.divFrob i y = K₁'.carrier.mkQ (N.divFrob i ⟨z, hz⟩) := by
              rw [hy_eq, ← K₁'.mkQHom.comm_divFrob i ⟨z, hz⟩]; rfl
            change π'Lin (Q.divFrob i y) = K₂.toFLModule.divFrob i ⟨π'Lin y.1, _⟩
            rw [hdivQ]
            change SN.π.toLinearMap (N.divFrob i ⟨z, hz⟩) = _
            rw [SN.π.comm_divFrob i ⟨z, hz⟩]
            congr 1; exact Subtype.ext (congrArg π'Lin hzy) }
      inj := fun y₁ y₂ h => by
        obtain ⟨a₁, rfl⟩ := Submodule.mkQ_surjective K₁.carrier y₁
        obtain ⟨a₂, rfl⟩ := Submodule.mkQ_surjective K₁.carrier y₂
        change K₁'.carrier.mkQ (SN.ι.toLinearMap a₁) = K₁'.carrier.mkQ (SN.ι.toLinearMap a₂) at h
        have hsub : SN.ι.toLinearMap (a₁ - a₂) ∈ K₁'.carrier := by
          rw [map_sub]; exact (Submodule.Quotient.eq K₁'.carrier).mp h
        rcases hsub with ⟨⟨a, haK⟩, haeq⟩
        have hdiff : a₁ - a₂ = a := SN.inj haeq.symm
        exact (Submodule.Quotient.eq K₁.carrier).mpr (hdiff ▸ haK)
      surj := fun y => by
        obtain ⟨z, rfl⟩ := SN.surj y
        exact ⟨K₁'.carrier.mkQ z, rfl⟩
      exact := by
        ext qz
        obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective K₁'.carrier qz
        constructor
        · rintro ⟨y, hy⟩
          obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective K₁.carrier y
          change SN.π.toLinearMap z = 0
          have hsub : SN.ι.toLinearMap a - z ∈ K₁'.carrier := (Submodule.Quotient.eq K₁'.carrier).mp hy
          rcases hsub with ⟨⟨a₀, _⟩, ha₀⟩
          have ha₀' : SN.ι.toLinearMap a₀ = SN.ι.toLinearMap a - z := ha₀
          have hz_eq : z = SN.ι.toLinearMap (a - a₀) := by
            rw [map_sub, ha₀']; abel
          rw [hz_eq]; exact LinearMap.mem_ker.mp (SN.exact ▸ ⟨a - a₀, rfl⟩)
        · intro hker
          change SN.π.toLinearMap z = 0 at hker
          rcases (SN.exact.symm ▸ LinearMap.mem_ker.mpr hker : z ∈ LinearMap.range SN.ι.toLinearMap) with ⟨a, ha⟩
          exact ⟨K₁.carrier.mkQ a, congrArg K₁'.carrier.mkQ ha⟩
      strict_ι := fun i => by
        ext qz
        constructor
        · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
          exact ⟨⟨SN.ι.toLinearMap a, SN.ι.map_fil i ⟨a, ha, rfl⟩, rfl⟩, ⟨K₁.carrier.mkQ a, rfl⟩⟩
        · rintro ⟨⟨z, hzF, hzq⟩, ⟨y, hyq⟩⟩
          obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective K₁.carrier y
          have hsub : SN.ι.toLinearMap a - z ∈ K₁'.carrier :=
            (Submodule.Quotient.eq K₁'.carrier).mp (hyq.trans hzq.symm)
          rcases hsub with ⟨⟨a₀, ha₀K⟩, ha₀⟩
          have ha_mem : SN.ι.toLinearMap (a - a₀) ∈ N.fil i ⊓ LinearMap.range SN.ι.toLinearMap := by
            refine ⟨?_, ⟨a - a₀, rfl⟩⟩
            have ha₀' : SN.ι.toLinearMap a₀ = SN.ι.toLinearMap a - z := ha₀
            have hz_eq : SN.ι.toLinearMap (a - a₀) = z := by
              rw [map_sub, ha₀']; abel
            rw [hz_eq]; exact hzF
          rw [← SN.strict_ι i] at ha_mem
          rcases ha_mem with ⟨a', ha'F, ha'eq⟩
          have ha'_eq : a - a₀ = a' := SN.inj ha'eq.symm
          have hmk : K₁.carrier.mkQ a' = K₁.carrier.mkQ a := by
            rw [← ha'_eq, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
            have : a - a₀ - a = -a₀ := by abel
            rw [this]; exact K₁.carrier.neg_mem ha₀K
          exact ⟨K₁.carrier.mkQ a, ⟨a', ha'F, hmk⟩, hyq⟩
      strict_π := fun i => by
        ext y
        constructor
        · rintro ⟨_, ⟨z, hzF, rfl⟩, rfl⟩
          exact SN.π.map_fil i ⟨z, hzF, rfl⟩
        · intro hyF
          have hy' : y ∈ Submodule.map SN.π.toLinearMap (N.fil i) := by rw [SN.strict_π i]; exact hyF
          rcases hy' with ⟨z, hzF, hzy⟩
          exact ⟨K₁'.carrier.mkQ z, ⟨z, hzF, rfl⟩, hzy⟩ }
  -- Step 3: Construct the `Γ`-equivariant Galois splitting `τ : T(Q) →+ T(K₂)` of `S'` from `W`.
  have hS_exact := TcrisHom.map_ι_eq_zero_iff_exists_π P S
  have hK₁_inj := TcrisHom.map_π_injective P K₁.strictShortExact
  have hK₁'_inj := TcrisHom.map_π_injective P K₁'.strictShortExact
  have hK₁'_exact := TcrisHom.map_ι_eq_zero_iff_exists_π P K₁'.strictShortExact
  have hS'_inj := TcrisHom.map_π_injective P S'
  have hS'_exact := TcrisHom.map_ι_eq_zero_iff_exists_π P S'
  have hcomp_ι' : FLModule.Hom.comp S'.ι K₁.mkQHom = FLModule.Hom.comp K₁'.mkQHom SN.ι :=
    FLModule.Hom.ext fun _ => rfl
  have hcomp_SNι : FLModule.Hom.comp Nsub.subtypeHom SN.ι = S.ι := FLModule.Hom.ext fun _ => rfl
  have hcomp_SNπ : FLModule.Hom.comp K₂.subtypeHom SN.π = FLModule.Hom.comp S.π Nsub.subtypeHom :=
    FLModule.Hom.ext fun _ => rfl
  -- Every `t ∈ W` restricts to `N` and vanishes on `K₁'`, hence lifts uniquely to `q ∈ T(Q)`.
  have hW_liftQ : ∀ t : TcrisHom M P, t ∈ W →
      ∃ q : TcrisHom Q P, TcrisHom.map P K₁'.mkQHom q = TcrisHom.map P Nsub.subtypeHom t := by
    intro t htW
    apply (hK₁'_exact _).mp
    have h1 : TcrisHom.map P S.ι t ∈ W.map (TcrisHom.map P S.ι) := ⟨t, htW, rfl⟩
    rw [← hK₁] at h1
    rcases h1 with ⟨f₁, hf₁⟩
    ext ⟨_, ⟨⟨a, haK⟩, rfl⟩⟩
    change t.toLinearMap (S.ι.toLinearMap a) = 0
    have h2 : t.toLinearMap (S.ι.toLinearMap a) = f₁.toLinearMap (K₁.carrier.mkQ a) := by
      have := congrArg (fun g : TcrisHom M₁ P => g.toLinearMap a) hf₁.symm
      exact this
    have h0 : K₁.carrier.mkQ a = 0 := (Submodule.Quotient.mk_eq_zero K₁.carrier).mpr haK
    rw [h2, h0]; exact map_zero f₁.toLinearMap
  -- Define `W_Q := { q : T(Q) | ∃ t ∈ W, T(K₁'.mkQHom) q = T(Nsub.subtypeHom) t }`.
  -- Show `∀ f₁ : T(K₁.quotientFL), ∃! q : T(Q), (∃ t ∈ W, T(K₁'.mkQHom) q = T(Nsub.subtypeHom) t) ∧ T(S'.ι) q = f₁`.
  have hex_σW : ∀ f₁ : TcrisHom K₁.quotientFL P,
      ∃ q : TcrisHom Q P,
        (∃ t : TcrisHom M P, t ∈ W ∧ TcrisHom.map P K₁'.mkQHom q = TcrisHom.map P Nsub.subtypeHom t) ∧
        TcrisHom.map P S'.ι q = f₁ := by
    intro f₁
    have hf₁_mem : TcrisHom.map P K₁.mkQHom f₁ ∈ W.map (TcrisHom.map P S.ι) := by
      rw [← hK₁]; exact ⟨f₁, rfl⟩
    rcases hf₁_mem with ⟨t, htW, ht_ι⟩
    obtain ⟨q, hq⟩ := hW_liftQ t htW
    refine ⟨q, ⟨t, htW, hq⟩, ?_⟩
    apply hK₁_inj
    change TcrisHom.map P K₁.mkQHom (TcrisHom.map P S'.ι q) = TcrisHom.map P K₁.mkQHom f₁
    rw [← TcrisHom.map_comp, hcomp_ι', TcrisHom.map_comp, hq, ← TcrisHom.map_comp, hcomp_SNι, ht_ι]
  have huniq_σW : ∀ {q₁ q₂ : TcrisHom Q P},
      (∃ t : TcrisHom M P, t ∈ W ∧ TcrisHom.map P K₁'.mkQHom q₁ = TcrisHom.map P Nsub.subtypeHom t) →
      (∃ t : TcrisHom M P, t ∈ W ∧ TcrisHom.map P K₁'.mkQHom q₂ = TcrisHom.map P Nsub.subtypeHom t) →
      TcrisHom.map P S'.ι q₁ = TcrisHom.map P S'.ι q₂ → q₁ = q₂ := by
    rintro q₁ q₂ ⟨t₁, ht₁W, hq₁⟩ ⟨t₂, ht₂W, hq₂⟩ hι_eq
    apply hK₁'_inj
    apply sub_eq_zero.mp
    change TcrisHom.map P K₁'.mkQHom q₁ - TcrisHom.map P K₁'.mkQHom q₂ = 0
    rw [hq₁, hq₂, ← map_sub]
    have hι0 : TcrisHom.map P S.ι (t₁ - t₂) = 0 := by
      rw [← hcomp_SNι, TcrisHom.map_comp, map_sub, ← hq₁, ← hq₂, ← map_sub,
        ← TcrisHom.map_comp, ← hcomp_ι', TcrisHom.map_comp, map_sub, hι_eq, sub_self, map_zero]
    obtain ⟨t₂M, ht₂M⟩ := (hS_exact (t₁ - t₂)).mp hι0
    have ht₂M_mem : t₂M ∈ W.comap (TcrisHom.map P S.π) := by
      change TcrisHom.map P S.π t₂M ∈ W
      rw [ht₂M]; exact W.sub_mem ht₁W ht₂W
    rw [← hK₂] at ht₂M_mem
    rcases ht₂M_mem with ⟨f₂, hf₂⟩
    rw [← ht₂M, ← TcrisHom.map_comp, ← hcomp_SNπ, TcrisHom.map_comp, ← hf₂]
    have h0 : TcrisHom.map P K₂.subtypeHom (TcrisHom.map P K₂.mkQHom f₂) = 0 :=
      (TcrisHom.map_ι_eq_zero_iff_exists_π P K₂.strictShortExact _).mpr ⟨f₂, rfl⟩
    rw [h0, map_zero]
  -- Define `σW : T(K₁.quotientFL) →+ T(Q)` as the unique section of `T(S'.ι)` landing in `W_Q`.
  let σW : TcrisHom K₁.quotientFL P →+ TcrisHom Q P :=
    { toFun := fun f₁ => (hex_σW f₁).choose
      map_zero' := huniq_σW (hex_σW 0).choose_spec.1 ⟨0, W.zero_mem, by simp⟩
        (by rw [(hex_σW 0).choose_spec.2, map_zero])
      map_add' := fun f₁ f₂ => huniq_σW (hex_σW (f₁ + f₂)).choose_spec.1
        (by
          rcases (hex_σW f₁).choose_spec.1 with ⟨t₁, ht₁, hq₁⟩
          rcases (hex_σW f₂).choose_spec.1 with ⟨t₂, ht₂, hq₂⟩
          exact ⟨t₁ + t₂, W.add_mem ht₁ ht₂, by rw [map_add, hq₁, hq₂, map_add]⟩)
        (by rw [(hex_σW (f₁ + f₂)).choose_spec.2, map_add, (hex_σW f₁).choose_spec.2,
              (hex_σW f₂).choose_spec.2]) }
  have hσW_gal : TcrisHom.UnramIsGaloisEquiv P σW := fun g f₁ => by
    apply huniq_σW (hex_σW (TcrisHom.galAction _ P g f₁)).choose_spec.1
    · rcases (hex_σW f₁).choose_spec.1 with ⟨t, htW, hq⟩
      refine ⟨TcrisHom.galAction M P g t, hW_gal g t htW, ?_⟩
      change TcrisHom.map P K₁'.mkQHom (TcrisHom.galAction Q P g (hex_σW f₁).choose) = _
      rw [TcrisHom.map_galAction, hq, TcrisHom.map_galAction]
    · change TcrisHom.map P S'.ι (hex_σW (TcrisHom.galAction _ P g f₁)).choose =
        TcrisHom.map P S'.ι (TcrisHom.galAction Q P g (hex_σW f₁).choose)
      rw [(hex_σW _).choose_spec.2, TcrisHom.map_galAction, (hex_σW f₁).choose_spec.2]
  have hσW_sec : ∀ f₁ : TcrisHom K₁.quotientFL P, TcrisHom.map P S'.ι (σW f₁) = f₁ :=
    fun f₁ => (hex_σW f₁).choose_spec.2
  -- Turn `σW` into the `Γ`-equivariant retraction `τ : T(Q) →+ T(K₂)` of `T(S'.π)`.
  have hex_τ : ∀ q : TcrisHom Q P, ∃ f₂ : TcrisHom K₂.toFLModule P,
      TcrisHom.map P S'.π f₂ = q - σW (TcrisHom.map P S'.ι q) := fun q =>
    (hS'_exact _).mp (by rw [map_sub, hσW_sec, sub_self])
  let τ : TcrisHom Q P →+ TcrisHom K₂.toFLModule P :=
    { toFun := fun q => (hex_τ q).choose
      map_zero' := hS'_inj (by rw [(hex_τ 0).choose_spec, map_zero, map_zero, map_zero, sub_self])
      map_add' := fun q₁ q₂ => hS'_inj (by
        have h12 := (hex_τ (q₁ + q₂)).choose_spec
        have h1 := (hex_τ q₁).choose_spec
        have h2 := (hex_τ q₂).choose_spec
        change TcrisHom.map P S'.π (hex_τ (q₁ + q₂)).choose =
          TcrisHom.map P S'.π ((hex_τ q₁).choose + (hex_τ q₂).choose)
        rw [h12, map_add (TcrisHom.map P S'.π), h1, h2, map_add, map_add]; abel) }
  have hτ_spec : ∀ q : TcrisHom Q P, TcrisHom.map P S'.π (τ q) = q - σW (TcrisHom.map P S'.ι q) :=
    fun q => (hex_τ q).choose_spec
  have hτ_gal : TcrisHom.UnramIsGaloisEquiv P τ := fun g q => by
    apply hS'_inj
    rw [TcrisHom.map_galAction, hτ_spec, hτ_spec, TcrisHom.map_galAction, hσW_gal, TcrisHom.galAction_sub]
  have hτ_sec : ∀ f₂ : TcrisHom K₂.toFLModule P, τ (TcrisHom.map P S'.π f₂) = f₂ := fun f₂ => by
    apply hS'_inj
    rw [hτ_spec, (hS'_exact _).mpr ⟨f₂, rfl⟩, map_zero, sub_zero]
  -- Step 4: Lift `τ` to an FL splitting `s' : K₂ → Q` with `S'.π ∘ s' = id` and `T(s') = τ`.
  have hQ_tors : ∀ (c : ℕ), (∀ m : M.Carrier, c • m = 0) → ∀ q : Q.Carrier, c • q = 0 := by
    intro c hc q
    obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective K₁'.carrier q
    change c • K₁'.carrier.mkQ z = 0
    rw [← map_nsmul, show c • z = 0 from Subtype.ext (hc z.1), map_zero]
  obtain ⟨s₀, hs₀⟩ := hExt1 Q S' hQ_tors ⟨τ, hτ_gal, hτ_sec⟩
  have hS'_surj : Function.Surjective (TcrisHom.map P S'.ι) := fun f₁ => ⟨σW f₁, hσW_sec f₁⟩
  let diff : TcrisHom Q P →+ TcrisHom K₂.toFLModule P := τ - TcrisHom.map P s₀
  have hdiff_π : ∀ f₂ : TcrisHom K₂.toFLModule P, diff (TcrisHom.map P S'.π f₂) = 0 := fun f₂ => by
    change τ (TcrisHom.map P S'.π f₂) - TcrisHom.map P s₀ (TcrisHom.map P S'.π f₂) = 0
    rw [hτ_sec f₂, ← TcrisHom.map_comp, hs₀, TcrisHom.map_id_apply, sub_self]
  let δ : TcrisHom K₁.quotientFL P →+ TcrisHom K₂.toFLModule P := diff.comp σW
  have hδ_spec : ∀ q : TcrisHom Q P, δ (TcrisHom.map P S'.ι q) = diff q := fun q => by
    have hsub : q - σW (TcrisHom.map P S'.ι q) = TcrisHom.map P S'.π (τ q) := (hτ_spec q).symm
    have h0 : diff q - diff (σW (TcrisHom.map P S'.ι q)) = 0 := by
      rw [← map_sub, hsub, hdiff_π (τ q)]
    exact (sub_eq_zero.mp h0).symm
  have hδG : TcrisHom.UnramIsGaloisEquiv P δ := fun g f₁ => by
    change diff (σW (TcrisHom.galAction _ P g f₁)) = _
    rw [hσW_gal g f₁]
    change τ (TcrisHom.galAction Q P g (σW f₁)) - TcrisHom.map P s₀ (TcrisHom.galAction Q P g (σW f₁)) =
      TcrisHom.galAction _ P g (τ (σW f₁) - TcrisHom.map P s₀ (σW f₁))
    rw [hτ_gal, TcrisHom.map_galAction, TcrisHom.galAction_sub]
  obtain ⟨v, hv⟩ := hFull δ hδG
  let s' : FLModule.Hom K₂.toFLModule Q := FLModule.Hom.add s₀ (FLModule.Hom.comp S'.ι v)
  have hπs' : FLModule.Hom.comp S'.π s' = FLModule.Hom.id K₂.toFLModule := by
    apply FLModule.Hom.ext; intro y
    change S'.π.toLinearMap (s₀.toLinearMap y + S'.ι.toLinearMap (v.toLinearMap y)) = y
    have hπι : S'.π.toLinearMap (S'.ι.toLinearMap (v.toLinearMap y)) = 0 :=
      LinearMap.mem_ker.mp (S'.exact ▸ ⟨v.toLinearMap y, rfl⟩)
    rw [map_add, hπι, add_zero]
    exact congrArg (fun u : FLModule.Hom _ _ => u.toLinearMap y) hs₀
  have hTs' : TcrisHom.map P s' = τ := by
    ext q y
    have hadd : TcrisHom.map P s' q = TcrisHom.map P s₀ q + TcrisHom.map P v (TcrisHom.map P S'.ι q) := by
      ext z
      change q.toLinearMap (s₀.toLinearMap z + S'.ι.toLinearMap (v.toLinearMap z)) =
        q.toLinearMap (s₀.toLinearMap z) + q.toLinearMap (S'.ι.toLinearMap (v.toLinearMap z))
      exact map_add q.toLinearMap _ _
    rw [hadd, hv, hδ_spec q]
    change (TcrisHom.map P s₀ q + (τ q - TcrisHom.map P s₀ q)).toLinearMap y = (τ q).toLinearMap y
    rw [add_sub_cancel]
  -- Step 5: Pull back `range(s') ⊆ Q` to `K_N ⊆ N` and push forward to `K ⊆ M`.
  have hs'_strict : ∀ i : ℕ, Submodule.map s'.toLinearMap (K₂.toFLModule.fil i) =
      Q.fil i ⊓ LinearMap.range s'.toLinearMap := fun i => by
    apply le_antisymm
    · exact le_inf (s'.map_fil i) (fun _ ⟨y, _, h⟩ => ⟨y, h⟩)
    · rintro _ ⟨hqF, ⟨y, rfl⟩⟩
      have hyF : y ∈ K₂.toFLModule.fil i := by
        have h1 : S'.π.toLinearMap (s'.toLinearMap y) = y :=
          congrArg (fun u : FLModule.Hom _ _ => u.toLinearMap y) hπs'
        rw [← h1]
        exact S'.π.map_fil i ⟨s'.toLinearMap y, hqF, rfl⟩
      exact ⟨y, hyF, rfl⟩
  let K_Q : FLModule.StrictSubmodule Q := FLModule.StrictSubmodule.ofStrictHom s' hs'_strict
  let K_N : FLModule.StrictSubmodule N := K_Q.comapStrict K₁'.strictShortExact
  let K : FLModule.StrictSubmodule M := K_N.mapStrict Nsub.strictShortExact
  -- Step 6: Show `(TcrisHom.map P K.mkQHom).range = W`.
  have hK_realizes : (TcrisHom.map P K.mkQHom).range = W := by
    ext t
    have hiff : t ∈ (TcrisHom.map P K.mkQHom).range ↔ TcrisHom.map P K.subtypeHom t = 0 :=
      (TcrisHom.map_ι_eq_zero_iff_exists_π P K.strictShortExact t).symm
    rw [hiff]
    constructor
    · intro htK0
      -- First show `T(S.ι) t ∈ W₁ = range T(K₁.mkQHom)` by checking `t` vanishes on `S.ι(K₁)`.
      have htK₁ : TcrisHom.map P K₁.subtypeHom (TcrisHom.map P S.ι t) = 0 := by
        ext ⟨a, haK⟩
        have hmem_KN : SN.ι.toLinearMap a ∈ K_N.carrier := by
          have h0 : K₁'.carrier.mkQ (SN.ι.toLinearMap a) = 0 :=
            (Submodule.Quotient.mk_eq_zero K₁'.carrier).mpr ⟨⟨a, haK⟩, rfl⟩
          change K₁'.carrier.mkQ (SN.ι.toLinearMap a) ∈ K_Q.carrier
          rw [h0]; exact K_Q.carrier.zero_mem
        have hmem_K : S.ι.toLinearMap a ∈ K.carrier := ⟨⟨SN.ι.toLinearMap a, hmem_KN⟩, rfl⟩
        exact congrArg (fun f : TcrisHom K.toFLModule P => f.toLinearMap ⟨S.ι.toLinearMap a, hmem_K⟩) htK0
      obtain ⟨f₁, hf₁⟩ := (TcrisHom.map_ι_eq_zero_iff_exists_π P K₁.strictShortExact _).mp htK₁
      have hmemW₁ : TcrisHom.map P S.ι t ∈ W.map (TcrisHom.map P S.ι) := by
        rw [← hK₁]; exact ⟨f₁, hf₁⟩
      rcases hmemW₁ with ⟨w, hwW, hw_ι⟩
      obtain ⟨t₂, ht₂⟩ := (hS_exact (t - w)).mp (by rw [map_sub, hw_ι, sub_self])
      -- Show `w` also vanishes on `K`.
      have hwK0 : TcrisHom.map P K.subtypeHom w = 0 := by
        obtain ⟨q, hq⟩ := hW_liftQ w hwW
        have hq_σ : q = σW (TcrisHom.map P S'.ι q) :=
          huniq_σW ⟨w, hwW, hq⟩ (hex_σW _).choose_spec.1 (hσW_sec _).symm
        have hτq0 : τ q = 0 := by
          apply hS'_inj
          rw [hτ_spec, ← hq_σ, sub_self, map_zero]
        have hs'q0 : TcrisHom.map P s' q = 0 := by rw [hTs', hτq0]
        ext ⟨m, ⟨⟨z, hzKN⟩, rfl⟩⟩
        rcases hzKN with ⟨y, hy⟩
        change w.toLinearMap z.1 = 0
        have h1 : w.toLinearMap z.1 = q.toLinearMap (K₁'.carrier.mkQ z) :=
          congrArg (fun f : TcrisHom N P => f.toLinearMap z) hq.symm
        have hy' : s'.toLinearMap y = K₁'.carrier.mkQ z := hy
        rw [h1, ← hy']
        exact congrArg (fun f : TcrisHom K₂.toFLModule P => f.toLinearMap y) hs'q0
      -- Therefore `T(S.π) t₂ = t - w` vanishes on `K`, hence `t₂` vanishes on `K₂`.
      have ht₂K₂ : TcrisHom.map P K₂.subtypeHom t₂ = 0 := by
        ext y
        obtain ⟨z, hz⟩ := Submodule.mkQ_surjective K₁'.carrier (s'.toLinearMap y)
        have hzKN : z ∈ K_N.carrier := ⟨y, hz.symm⟩
        have hzK : z.1 ∈ K.carrier := ⟨⟨z, hzKN⟩, rfl⟩
        have hπz : S.π.toLinearMap z.1 = y.1 := by
          have h1 : SN.π.toLinearMap z = S'.π.toLinearMap (K₁'.carrier.mkQ z) := rfl
          have h2 : S'.π.toLinearMap (s'.toLinearMap y) = y :=
            congrArg (fun u : FLModule.Hom _ _ => u.toLinearMap y) hπs'
          exact congrArg Subtype.val (h1.trans ((congrArg S'.π.toLinearMap hz).trans h2))
        change t₂.toLinearMap y.1 = 0
        rw [← hπz]
        have hdiff0 : (t - w).toLinearMap z.1 = 0 := by
          have ht0 : t.toLinearMap z.1 = 0 :=
            congrArg (fun f : TcrisHom K.toFLModule P => f.toLinearMap ⟨z.1, hzK⟩) htK0
          have hw0 : w.toLinearMap z.1 = 0 :=
            congrArg (fun f : TcrisHom K.toFLModule P => f.toLinearMap ⟨z.1, hzK⟩) hwK0
          change t.toLinearMap z.1 + -(w.toLinearMap z.1) = 0
          rw [ht0, hw0, neg_zero, add_zero]
        exact (congrArg (fun f : TcrisHom M P => f.toLinearMap z.1) ht₂).trans hdiff0
      obtain ⟨f₂, hf₂⟩ := (TcrisHom.map_ι_eq_zero_iff_exists_π P K₂.strictShortExact _).mp ht₂K₂
      have ht₂W₂ : t₂ ∈ W.comap (TcrisHom.map P S.π) := by rw [← hK₂]; exact ⟨f₂, hf₂⟩
      have hsubW : t - w ∈ W := by rw [← ht₂]; exact ht₂W₂
      have ht_eq : t = w + (t - w) := by abel
      rw [ht_eq]; exact W.add_mem hwW hsubW
    · intro htW
      obtain ⟨q, hq⟩ := hW_liftQ t htW
      have hq_σ : q = σW (TcrisHom.map P S'.ι q) :=
        huniq_σW ⟨t, htW, hq⟩ (hex_σW _).choose_spec.1 (hσW_sec _).symm
      have hτq0 : τ q = 0 := by
        apply hS'_inj
        rw [hτ_spec, ← hq_σ, sub_self, map_zero]
      have hs'q0 : TcrisHom.map P s' q = 0 := by rw [hTs', hτq0]
      ext ⟨m, ⟨⟨z, hzKN⟩, rfl⟩⟩
      rcases hzKN with ⟨y, hy⟩
      change t.toLinearMap z.1 = 0
      have h1 : t.toLinearMap z.1 = q.toLinearMap (K₁'.carrier.mkQ z) :=
        congrArg (fun f : TcrisHom N P => f.toLinearMap z) hq.symm
      have hy' : s'.toLinearMap y = K₁'.carrier.mkQ z := hy
      rw [h1, ← hy']
      exact congrArg (fun f : TcrisHom K₂.toFLModule P => f.toLinearMap y) hs'q0
  -- Step 7: Build the two strict short exact sequences for `K.toFLModule` and `K.quotientFL`.
  have hK_sse_sub : FLModule.StrictShortExact K₁.toFLModule K.toFLModule K₂.toFLModule :=
    { ι :=
        { toLinearMap :=
            { toFun := fun ⟨a, haK⟩ =>
                ⟨S.ι.toLinearMap a, ⟨⟨SN.ι.toLinearMap a, by
                  have h0 : K₁'.carrier.mkQ (SN.ι.toLinearMap a) = 0 :=
                    (Submodule.Quotient.mk_eq_zero K₁'.carrier).mpr ⟨⟨a, haK⟩, rfl⟩
                  change K₁'.carrier.mkQ (SN.ι.toLinearMap a) ∈ K_Q.carrier
                  rw [h0]; exact K_Q.carrier.zero_mem⟩, rfl⟩⟩
              map_add' := fun a₁ a₂ => Subtype.ext (map_add S.ι.toLinearMap a₁.1 a₂.1)
              map_smul' := fun r a => Subtype.ext (map_smul S.ι.toLinearMap r a.1) }
          map_fil := fun i => by rintro _ ⟨a, ha, rfl⟩; exact S.ι.map_fil i ⟨a.1, ha, rfl⟩
          comm_divFrob := fun i x => Subtype.ext (S.ι.comm_divFrob i ⟨x.1.1, x.2⟩) }
      π :=
        { toLinearMap :=
            { toFun := fun ⟨m, hmK⟩ => ⟨S.π.toLinearMap m, by
                rcases hmK with ⟨⟨z, _⟩, rfl⟩; exact z.2⟩
              map_add' := fun m₁ m₂ => Subtype.ext (map_add S.π.toLinearMap m₁.1 m₂.1)
              map_smul' := fun r m => Subtype.ext (map_smul S.π.toLinearMap r m.1) }
          map_fil := fun i => by rintro _ ⟨m, hm, rfl⟩; exact S.π.map_fil i ⟨m.1, hm, rfl⟩
          comm_divFrob := fun i x => Subtype.ext (S.π.comm_divFrob i ⟨x.1.1, x.2⟩) }
      inj := fun a₁ a₂ h => Subtype.ext (S.inj (congrArg Subtype.val h))
      surj := fun y => by
        obtain ⟨z, hz⟩ := Submodule.mkQ_surjective K₁'.carrier (s'.toLinearMap y)
        refine ⟨⟨z.1, ⟨⟨z, ⟨y, hz.symm⟩⟩, rfl⟩⟩, Subtype.ext ?_⟩
        have h1 : SN.π.toLinearMap z = S'.π.toLinearMap (K₁'.carrier.mkQ z) := rfl
        have h2 : S'.π.toLinearMap (s'.toLinearMap y) = y :=
          congrArg (fun u : FLModule.Hom _ _ => u.toLinearMap y) hπs'
        exact congrArg Subtype.val (h1.trans ((congrArg S'.π.toLinearMap hz).trans h2))
      exact := by
        ext ⟨m, hmK⟩
        constructor
        · rintro ⟨⟨a, _⟩, ha⟩
          have hval : S.ι.toLinearMap a = m := congrArg Subtype.val ha
          apply Subtype.ext; change S.π.toLinearMap m = 0
          rw [← hval]
          exact LinearMap.mem_ker.mp (S.exact ▸ ⟨a, rfl⟩)
        · intro hker
          have h0 : S.π.toLinearMap m = 0 := congrArg Subtype.val hker
          rcases hmK with ⟨⟨z, ⟨y, hy⟩⟩, rfl⟩
          have hy0 : y = 0 := by
            have h1 : S'.π.toLinearMap (s'.toLinearMap y) = y :=
              congrArg (fun u : FLModule.Hom _ _ => u.toLinearMap y) hπs'
            rw [← h1, hy]
            exact Subtype.ext h0
          rw [hy0, map_zero] at hy
          have hz_mem : z ∈ K₁'.carrier := (Submodule.Quotient.mk_eq_zero K₁'.carrier).mp hy.symm
          rcases hz_mem with ⟨⟨a, haK⟩, haeq⟩
          have ha_val : S.ι.toLinearMap a = z.1 := congrArg Subtype.val haeq
          exact ⟨⟨a, haK⟩, Subtype.ext ha_val⟩
      strict_ι := fun i => by
        ext ⟨m, hmK⟩
        constructor
        · rintro ⟨⟨a, haK⟩, haF, hma⟩
          have hval : S.ι.toLinearMap a = m := congrArg Subtype.val hma
          refine ⟨?_, ⟨⟨a, haK⟩, hma⟩⟩
          change m ∈ M.fil i
          rw [← hval]; exact S.ι.map_fil i ⟨a, haF, rfl⟩
        · rintro ⟨hmF, ⟨⟨a, haK⟩, hma⟩⟩
          have hval : S.ι.toLinearMap a = m := congrArg Subtype.val hma
          have h1 : S.ι.toLinearMap a ∈ M.fil i ⊓ LinearMap.range S.ι.toLinearMap :=
            ⟨by rw [hval]; exact hmF, ⟨a, rfl⟩⟩
          rw [← S.strict_ι i] at h1
          rcases h1 with ⟨a', ha'F, ha'eq⟩
          exact ⟨⟨a, haK⟩, S.inj ha'eq ▸ ha'F, hma⟩
      strict_π := fun i => by
        ext y
        constructor
        · rintro ⟨⟨m, _⟩, hmF, hmy⟩
          have hval : S.π.toLinearMap m = y.1 := congrArg Subtype.val hmy
          change y.1 ∈ M₂.fil i
          rw [← hval]; exact S.π.map_fil i ⟨m, hmF, rfl⟩
        · intro hyF
          have hsF : s'.toLinearMap y ∈ Q.fil i := s'.map_fil i ⟨y, hyF, rfl⟩
          rcases hsF with ⟨z, hzF, hz_eq⟩
          refine ⟨⟨z.1, ⟨⟨z, ⟨y, hz_eq.symm⟩⟩, rfl⟩⟩, hzF, Subtype.ext ?_⟩
          have h1 : SN.π.toLinearMap z = S'.π.toLinearMap (K₁'.carrier.mkQ z) := rfl
          have h2 : S'.π.toLinearMap (s'.toLinearMap y) = y :=
            congrArg (fun u : FLModule.Hom _ _ => u.toLinearMap y) hπs'
          exact congrArg Subtype.val (h1.trans ((congrArg S'.π.toLinearMap hz_eq).trans h2)) }
  have hK_sse_quot : FLModule.StrictShortExact K₁.quotientFL K.quotientFL K₂.quotientFL := by
    let ιQ_lin : K₁.quotientFL.Carrier →ₗ[R] K.quotientFL.Carrier :=
      Submodule.liftQ K₁.carrier (K.carrier.mkQ.comp S.ι.toLinearMap) (fun a haK => by
        change K.carrier.mkQ (S.ι.toLinearMap a) = 0
        refine (Submodule.Quotient.mk_eq_zero K.carrier).mpr ⟨⟨SN.ι.toLinearMap a, ?_⟩, rfl⟩
        have h0 : K₁'.carrier.mkQ (SN.ι.toLinearMap a) = 0 :=
          (Submodule.Quotient.mk_eq_zero K₁'.carrier).mpr ⟨⟨a, haK⟩, rfl⟩
        change K₁'.carrier.mkQ (SN.ι.toLinearMap a) ∈ K_Q.carrier
        rw [h0]; exact K_Q.carrier.zero_mem)
    let πQ_lin : K.quotientFL.Carrier →ₗ[R] K₂.quotientFL.Carrier :=
      Submodule.liftQ K.carrier (K₂.carrier.mkQ.comp S.π.toLinearMap) (by
        rintro _ ⟨⟨z, _⟩, rfl⟩
        change K₂.carrier.mkQ (S.π.toLinearMap z.1) = 0
        exact (Submodule.Quotient.mk_eq_zero K₂.carrier).mpr z.2)
    refine
      { ι :=
          { toLinearMap := ιQ_lin
            map_fil := fun i => by
              rintro _ ⟨_, ⟨a, haF, rfl⟩, rfl⟩
              exact ⟨S.ι.toLinearMap a, S.ι.map_fil i ⟨a, haF, rfl⟩, rfl⟩
            comm_divFrob := fun i y => by
              obtain ⟨a, haF, hay⟩ := y.2
              have hy_eq : y = ⟨K₁.mkQHom.toLinearMap a, K₁.mkQHom.map_fil i ⟨a, haF, rfl⟩⟩ := Subtype.ext hay.symm
              have hdiv1 : K₁.quotientFL.divFrob i y = K₁.carrier.mkQ (M₁.divFrob i ⟨a, haF⟩) := by
                rw [hy_eq, ← K₁.mkQHom.comm_divFrob i ⟨a, haF⟩]; rfl
              change ιQ_lin (K₁.quotientFL.divFrob i y) = K.quotientFL.divFrob i ⟨ιQ_lin y.1, _⟩
              rw [hdiv1]
              change K.carrier.mkQ (S.ι.toLinearMap (M₁.divFrob i ⟨a, haF⟩)) = _
              rw [S.ι.comm_divFrob i ⟨a, haF⟩]
              have hRHS : ∀ hmem, K.quotientFL.divFrob i ⟨ιQ_lin y.1, hmem⟩ =
                  K.carrier.mkQ (M.divFrob i ⟨S.ι.toLinearMap a, S.ι.map_fil i ⟨a, haF, rfl⟩⟩) := fun hmem => by
                have hsub : (⟨ιQ_lin y.1, hmem⟩ : K.quotientFL.fil i) =
                    ⟨K.mkQHom.toLinearMap (S.ι.toLinearMap a),
                      K.mkQHom.map_fil i ⟨S.ι.toLinearMap a, S.ι.map_fil i ⟨a, haF, rfl⟩, rfl⟩⟩ :=
                  Subtype.ext (congrArg ιQ_lin hay.symm)
                rw [hsub, ← K.mkQHom.comm_divFrob i ⟨S.ι.toLinearMap a, S.ι.map_fil i ⟨a, haF, rfl⟩⟩]; rfl
              exact (hRHS _).symm }
        π :=
          { toLinearMap := πQ_lin
            map_fil := fun i => by
              rintro _ ⟨_, ⟨m, hmF, rfl⟩, rfl⟩
              exact ⟨S.π.toLinearMap m, S.π.map_fil i ⟨m, hmF, rfl⟩, rfl⟩
            comm_divFrob := fun i y => by
              obtain ⟨m, hmF, hmy⟩ := y.2
              have hy_eq : y = ⟨K.mkQHom.toLinearMap m, K.mkQHom.map_fil i ⟨m, hmF, rfl⟩⟩ := Subtype.ext hmy.symm
              have hdivK : K.quotientFL.divFrob i y = K.carrier.mkQ (M.divFrob i ⟨m, hmF⟩) := by
                rw [hy_eq, ← K.mkQHom.comm_divFrob i ⟨m, hmF⟩]; rfl
              change πQ_lin (K.quotientFL.divFrob i y) = K₂.quotientFL.divFrob i ⟨πQ_lin y.1, _⟩
              rw [hdivK]
              change K₂.carrier.mkQ (S.π.toLinearMap (M.divFrob i ⟨m, hmF⟩)) = _
              rw [S.π.comm_divFrob i ⟨m, hmF⟩]
              have hRHS : ∀ hmem, K₂.quotientFL.divFrob i ⟨πQ_lin y.1, hmem⟩ =
                  K₂.carrier.mkQ (M₂.divFrob i ⟨S.π.toLinearMap m, S.π.map_fil i ⟨m, hmF, rfl⟩⟩) := fun hmem => by
                have hsub : (⟨πQ_lin y.1, hmem⟩ : K₂.quotientFL.fil i) =
                    ⟨K₂.mkQHom.toLinearMap (S.π.toLinearMap m),
                      K₂.mkQHom.map_fil i ⟨S.π.toLinearMap m, S.π.map_fil i ⟨m, hmF, rfl⟩, rfl⟩⟩ :=
                  Subtype.ext (congrArg πQ_lin hmy.symm)
                rw [hsub, ← K₂.mkQHom.comm_divFrob i ⟨S.π.toLinearMap m, S.π.map_fil i ⟨m, hmF, rfl⟩⟩]; rfl
              exact (hRHS _).symm }
        inj := fun y₁ y₂ h => by
          obtain ⟨a₁, rfl⟩ := Submodule.mkQ_surjective K₁.carrier y₁
          obtain ⟨a₂, rfl⟩ := Submodule.mkQ_surjective K₁.carrier y₂
          change K.carrier.mkQ (S.ι.toLinearMap a₁) = K.carrier.mkQ (S.ι.toLinearMap a₂) at h
          have hsub : S.ι.toLinearMap (a₁ - a₂) ∈ K.carrier := by
            rw [map_sub]; exact (Submodule.Quotient.eq K.carrier).mp h
          rcases hsub with ⟨⟨z, ⟨y, hy⟩⟩, hzeq⟩
          have hy0 : y = 0 := by
            have h1 : S'.π.toLinearMap (s'.toLinearMap y) = y :=
              congrArg (fun u : FLModule.Hom _ _ => u.toLinearMap y) hπs'
            rw [← h1, hy]
            have hzeq' : z.1 = S.ι.toLinearMap (a₁ - a₂) := hzeq
            apply Subtype.ext; change S.π.toLinearMap z.1 = 0
            rw [hzeq']; exact LinearMap.mem_ker.mp (S.exact ▸ ⟨a₁ - a₂, rfl⟩)
          rw [hy0, map_zero] at hy
          have hz_mem : z ∈ K₁'.carrier := (Submodule.Quotient.mk_eq_zero K₁'.carrier).mp hy.symm
          rcases hz_mem with ⟨⟨a, haK⟩, haeq⟩
          have hdiff : a₁ - a₂ = a := S.inj ((congrArg Subtype.val haeq).trans hzeq).symm
          exact (Submodule.Quotient.eq K₁.carrier).mpr (hdiff ▸ haK)
        surj := fun q₂ => by
          obtain ⟨m₂, rfl⟩ := Submodule.mkQ_surjective K₂.carrier q₂
          obtain ⟨m, rfl⟩ := S.surj m₂
          exact ⟨K.carrier.mkQ m, rfl⟩
        exact := by
          ext qm
          obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective K.carrier qm
          constructor
          · rintro ⟨y, hy⟩
            obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective K₁.carrier y
            change K₂.carrier.mkQ (S.π.toLinearMap m) = 0
            have hsub : S.ι.toLinearMap a - m ∈ K.carrier := (Submodule.Quotient.eq K.carrier).mp hy
            rcases hsub with ⟨⟨z, _⟩, hzeq⟩
            have hm_eq : S.π.toLinearMap m = -(S.π.toLinearMap z.1) := by
              have hzeq' : z.1 = S.ι.toLinearMap a - m := hzeq
              have h1 := congrArg S.π.toLinearMap hzeq'
              have hπι : S.π.toLinearMap (S.ι.toLinearMap a) = 0 :=
                LinearMap.mem_ker.mp (S.exact ▸ ⟨a, rfl⟩)
              rw [map_sub, hπι, zero_sub] at h1
              exact neg_inj.mp (by rw [neg_neg]; exact h1.symm)
            have h0 : K₂.carrier.mkQ (S.π.toLinearMap z.1) = 0 :=
              (Submodule.Quotient.mk_eq_zero K₂.carrier).mpr z.2
            rw [hm_eq, map_neg, h0, neg_zero]
          · intro hker
            change K₂.carrier.mkQ (S.π.toLinearMap m) = 0 at hker
            have hmK₂ : S.π.toLinearMap m ∈ K₂.carrier :=
              (Submodule.Quotient.mk_eq_zero K₂.carrier).mp hker
            let y₂m : K₂.toFLModule.Carrier := ⟨S.π.toLinearMap m, hmK₂⟩
            obtain ⟨z, hz⟩ := Submodule.mkQ_surjective K₁'.carrier (s'.toLinearMap y₂m)
            have hzK : z.1 ∈ K.carrier := ⟨⟨z, ⟨y₂m, hz.symm⟩⟩, rfl⟩
            have hπz : S.π.toLinearMap z.1 = S.π.toLinearMap m := by
              have h1 : SN.π.toLinearMap z = S'.π.toLinearMap (K₁'.carrier.mkQ z) := rfl
              have h2 : S'.π.toLinearMap (s'.toLinearMap y₂m) = y₂m :=
                congrArg (fun u : FLModule.Hom _ _ => u.toLinearMap y₂m) hπs'
              exact congrArg Subtype.val (h1.trans ((congrArg S'.π.toLinearMap hz).trans h2))
            have hdiff : m - z.1 ∈ LinearMap.range S.ι.toLinearMap := by
              rw [S.exact, LinearMap.mem_ker, map_sub, hπz, sub_self]
            rcases hdiff with ⟨a, ha⟩
            refine ⟨K₁.carrier.mkQ a, ?_⟩
            change K.carrier.mkQ (S.ι.toLinearMap a) = K.carrier.mkQ m
            rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq, ha]
            have : m - z.1 - m = -z.1 := by abel
            rw [this]; exact K.carrier.neg_mem hzK
        strict_ι := fun i => by
          ext qm
          constructor
          · rintro ⟨_, ⟨a, haF, rfl⟩, rfl⟩
            exact ⟨⟨S.ι.toLinearMap a, S.ι.map_fil i ⟨a, haF, rfl⟩, rfl⟩, ⟨K₁.carrier.mkQ a, rfl⟩⟩
          · rintro ⟨⟨m, hmF, hmq⟩, ⟨y, hyq⟩⟩
            obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective K₁.carrier y
            have hsub : S.ι.toLinearMap a - m ∈ K.carrier :=
              (Submodule.Quotient.eq K.carrier).mp (hyq.trans hmq.symm)
            rcases hsub with ⟨⟨z, ⟨y₂, hy₂⟩⟩, hzeq⟩
            have hy₂F : y₂ ∈ K₂.toFLModule.fil i := by
              have h1 : S'.π.toLinearMap (s'.toLinearMap y₂) = y₂ :=
                congrArg (fun u : FLModule.Hom _ _ => u.toLinearMap y₂) hπs'
              rw [← h1, hy₂]
              change S.π.toLinearMap z.1 ∈ M₂.fil i
              have hπz : S.π.toLinearMap z.1 = -(S.π.toLinearMap m) := by
                have hzeq' : z.1 = S.ι.toLinearMap a - m := hzeq
                have h1 := congrArg S.π.toLinearMap hzeq'
                have hπι : S.π.toLinearMap (S.ι.toLinearMap a) = 0 :=
                  LinearMap.mem_ker.mp (S.exact ▸ ⟨a, rfl⟩)
                rwa [map_sub, hπι, zero_sub] at h1
              rw [hπz]; exact Submodule.neg_mem _ (S.π.map_fil i ⟨m, hmF, rfl⟩)
            have hsF : s'.toLinearMap y₂ ∈ Q.fil i := s'.map_fil i ⟨y₂, hy₂F, rfl⟩
            rcases hsF with ⟨z', hz'F, hz'_eq⟩
            have hz_diff : z' - z ∈ K₁'.carrier :=
              (Submodule.Quotient.eq K₁'.carrier).mp (hz'_eq.trans hy₂)
            rcases hz_diff with ⟨⟨a₀, ha₀K⟩, ha₀eq⟩
            have ha_mem : S.ι.toLinearMap (a + a₀) ∈ M.fil i ⊓ LinearMap.range S.ι.toLinearMap := by
              refine ⟨?_, ⟨a + a₀, rfl⟩⟩
              have heq : S.ι.toLinearMap (a + a₀) = m + z'.1 := by
                rw [map_add]
                have h1 : S.ι.toLinearMap a₀ = z'.1 - z.1 := congrArg Subtype.val ha₀eq
                have hzeq' : z.1 = S.ι.toLinearMap a - m := hzeq
                have h2 : S.ι.toLinearMap a = m + z.1 := by rw [hzeq']; abel
                rw [h1, h2]; abel
              rw [heq]; exact Submodule.add_mem _ hmF hz'F
            rw [← S.strict_ι i] at ha_mem
            rcases ha_mem with ⟨a', ha'F, ha'eq⟩
            have ha'_eq : a + a₀ = a' := S.inj ha'eq.symm
            have hmk : K₁.carrier.mkQ a' = K₁.carrier.mkQ a := by
              rw [← ha'_eq, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
              have : a + a₀ - a = a₀ := by abel
              rw [this]; exact ha₀K
            exact ⟨K₁.carrier.mkQ a, ⟨a', ha'F, hmk⟩, hyq⟩
        strict_π := fun i => by
          ext q₂
          constructor
          · rintro ⟨_, ⟨m, hmF, rfl⟩, rfl⟩
            exact ⟨S.π.toLinearMap m, S.π.map_fil i ⟨m, hmF, rfl⟩, rfl⟩
          · rintro ⟨m₂, hm₂F, rfl⟩
            have hm₂' : m₂ ∈ Submodule.map S.π.toLinearMap (M.fil i) := by rw [S.strict_π i]; exact hm₂F
            rcases hm₂' with ⟨m, hmF, rfl⟩
            exact ⟨K.carrier.mkQ m, ⟨m, hmF, rfl⟩, rfl⟩ }
  exact ⟨K, hK_realizes, ⟨hK_sse_sub⟩, ⟨hK_sse_quot⟩⟩

/-! ### Section 3c: Global Essential-Image Subquotient Closure & Bridge to `PrescribedLatticeRealization` -/

/-- Helper: every `AddSubgroup` of an abelian group isomorphic to `ZpMod p 1` is either `⊥` or `⊤`. -/
lemma addSubgroup_eq_bot_or_top_of_equiv_zpModOne {p : ℕ} [hp : ThePrime p]
    {A : Type*} [AddCommGroup A] (e : A ≃+ ZpMod p 1) (W : AddSubgroup A) :
    W = ⊥ ∨ W = ⊤ := by
  have : Fact p.Prime := ⟨hp.out⟩
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  · right
    have hex : ∃ x ∈ W, x ≠ 0 := by
      by_contra h
      push Not at h
      apply hbot
      ext x; simp only [AddSubgroup.mem_bot]
      exact ⟨h x, fun hx => hx ▸ W.zero_mem⟩
    rcases hex with ⟨x, hxW, hx0⟩
    have hex_ne : e x ≠ 0 := fun h0 => hx0 (e.injective (h0.trans (map_zero e).symm))
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (I := Ideal.span {(p : ℤ_[p]) ^ 1}) (e x)
    have ha_ne : PadicInt.toZModPow (p := p) 1 a ≠ 0 := by
      intro h0
      apply hex_ne
      rw [← ha, Ideal.Quotient.eq_zero_iff_mem, ← PadicInt.ker_toZModPow (p := p) 1]
      exact h0
    let z : ZMod p := ZMod.castHom (show p ∣ p ^ 1 by rw [pow_one]) (ZMod p) (PadicInt.toZModPow (p := p) 1 a)
    have hz_ne : z ≠ 0 := by
      intro h0
      apply ha_ne
      have hcast := congrArg (ZMod.castHom (show p ^ 1 ∣ p by rw [pow_one]) (ZMod (p ^ 1))) h0
      rw [map_zero] at hcast
      have h1 : (ZMod.castHom (show p ^ 1 ∣ p by rw [pow_one]) (ZMod (p ^ 1)))
          (ZMod.castHom (show p ∣ p ^ 1 by rw [pow_one]) (ZMod p) (PadicInt.toZModPow (p := p) 1 a)) =
          PadicInt.toZModPow (p := p) 1 a := by
        rw [← RingHom.comp_apply, ZMod.castHom_comp, ZMod.castHom_self]; rfl
      exact h1.symm.trans hcast
    let m : ℕ := (z⁻¹).val
    have hm_one : m • e x = 1 := by
      rw [← ha, ← map_nsmul, ← map_one (Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ 1})),
        Ideal.Quotient.eq, ← PadicInt.ker_toZModPow (p := p) 1, RingHom.mem_ker,
        map_sub, map_nsmul, map_one, nsmul_eq_mul, sub_eq_zero]
      have hz_inv : (m : ZMod p) * z = 1 := by rw [ZMod.natCast_zmod_val, inv_mul_cancel₀ hz_ne]
      have hcast := congrArg (ZMod.castHom (show p ^ 1 ∣ p by rw [pow_one]) (ZMod (p ^ 1))) hz_inv
      simp only [map_mul, map_natCast, map_one] at hcast
      have h1 : (ZMod.castHom (show p ^ 1 ∣ p by rw [pow_one]) (ZMod (p ^ 1))) z =
          PadicInt.toZModPow (p := p) 1 a := by
        dsimp only [z]
        rw [← RingHom.comp_apply, ZMod.castHom_comp, ZMod.castHom_self]; rfl
      rwa [h1] at hcast
    have h1W : e.symm 1 ∈ W := by
      have heq : e.symm 1 = m • x := by
        apply e.injective; rw [AddEquiv.apply_symm_apply, map_nsmul, hm_one]
      rw [heq]; exact W.nsmul_mem hxW m
    rw [eq_top_iff]
    intro y _
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (I := Ideal.span {(p : ℤ_[p]) ^ 1}) (e y)
    let kNat : ℕ := (PadicInt.toZModPow (p := p) 1 b).val
    have hy_eq : y = kNat • e.symm 1 := by
      apply e.injective
      rw [map_nsmul, AddEquiv.apply_symm_apply, nsmul_eq_mul, mul_one, ← hb]
      change Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ 1}) b =
        Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ 1}) (kNat : ℤ_[p])
      rw [Ideal.Quotient.eq, ← PadicInt.ker_toZModPow (p := p) 1, RingHom.mem_ker,
        map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
    rw [hy_eq]; exact W.nsmul_mem h1W kNat

/-- Helper: `FLModule.Iso` composition. -/
def FLModule.Iso.trans {R : Type*} [CommRing R] {σ : R →+* R} {q : ℕ}
    {M₁ M₂ M₃ : FLModule R σ q} (e₁ : FLModule.Iso M₁ M₂) (e₂ : FLModule.Iso M₂ M₃) :
    FLModule.Iso M₁ M₃ where
  hom := FLModule.Hom.comp e₂.hom e₁.hom
  inv := FLModule.Hom.comp e₁.inv e₂.inv
  hom_inv := FLModule.Hom.ext fun x => by
    have h1 := congrArg (fun u : FLModule.Hom M₂ M₂ => e₂.hom.toLinearMap (u.toLinearMap (e₂.inv.toLinearMap x))) e₁.hom_inv
    have h2 := congrArg (fun u : FLModule.Hom M₃ M₃ => u.toLinearMap x) e₂.hom_inv
    exact h1.trans h2
  inv_hom := FLModule.Hom.ext fun x => by
    have h1 := congrArg (fun u : FLModule.Hom M₂ M₂ => e₁.inv.toLinearMap (u.toLinearMap (e₁.hom.toLinearMap x))) e₂.inv_hom
    have h2 := congrArg (fun u : FLModule.Hom M₁ M₁ => u.toLinearMap x) e₁.inv_hom
    exact h1.trans h2

/-- `FLModule.HasCyclicSimpleDevissage` is invariant under FL isomorphism. -/
lemma FLModule.hasCyclicSimpleDevissage_of_iso.{u, v} {p : ℕ} [hp : ThePrime p]
    {k : Type u} [Field k] [CharP k p] {hperf : Function.Surjective (frobenius k p)}
    {M M' : FLModule.{u, v} (@WittMod p ⟨hp.out⟩ k _ 1) (@WittMod.frob p ⟨hp.out⟩ k _ _ 1) p}
    (e : FLModule.Iso M M') (hM' : FLModule.HasCyclicSimpleDevissage (p := p) hperf M') :
    FLModule.HasCyclicSimpleDevissage (p := p) hperf M := by
  cases hM' with
  | zero _ hsub =>
    refine FLModule.HasCyclicSimpleDevissage.zero M ⟨fun x y => ?_⟩
    have h1 : e.hom.toLinearMap x = e.hom.toLinearMap y := hsub.elim _ _
    have hx := congrArg (fun u : FLModule.Hom M M => u.toLinearMap x) e.inv_hom
    have hy := congrArg (fun u : FLModule.Hom M M => u.toLinearMap y) e.inv_hom
    exact hx.symm.trans ((congrArg e.inv.toLinearMap h1).trans hy)
  | rankOneUnit _ r hr u e' =>
    exact FLModule.HasCyclicSimpleDevissage.rankOneUnit M r hr u (e.trans e')
  | cyclicSimple _ d hd r hr u e' =>
    exact FLModule.HasCyclicSimpleDevissage.cyclicSimple M d hd r hr u (e.trans e')
  | @ext A _ B S hA hB =>
    have hS : FLModule.StrictShortExact A M B :=
      { ι := FLModule.Hom.comp e.inv S.ι
        π := FLModule.Hom.comp S.π e.hom
        inj := fun a₁ a₂ h => S.inj (by
          have h1 := congrArg e.hom.toLinearMap h
          have ha₁ := congrArg (fun u : FLModule.Hom M' M' => u.toLinearMap (S.ι.toLinearMap a₁)) e.hom_inv
          have ha₂ := congrArg (fun u : FLModule.Hom M' M' => u.toLinearMap (S.ι.toLinearMap a₂)) e.hom_inv
          exact ha₁.symm.trans (h1.trans ha₂))
        surj := fun b => by
          obtain ⟨y, rfl⟩ := S.surj b
          exact ⟨e.inv.toLinearMap y, congrArg S.π.toLinearMap
            (congrArg (fun u : FLModule.Hom M' M' => u.toLinearMap y) e.hom_inv)⟩
        exact := by
          ext x
          constructor
          · rintro ⟨a, rfl⟩
            change S.π.toLinearMap (e.hom.toLinearMap (e.inv.toLinearMap (S.ι.toLinearMap a))) = 0
            have he1 : e.hom.toLinearMap (e.inv.toLinearMap (S.ι.toLinearMap a)) = S.ι.toLinearMap a :=
              congrArg (fun u : FLModule.Hom M' M' => u.toLinearMap (S.ι.toLinearMap a)) e.hom_inv
            rw [he1]
            exact LinearMap.mem_ker.mp (S.exact ▸ ⟨a, rfl⟩)
          · intro hker
            have hmem : e.hom.toLinearMap x ∈ LinearMap.range S.ι.toLinearMap :=
              S.exact.symm ▸ hker
            rcases hmem with ⟨a, ha⟩
            refine ⟨a, ?_⟩
            change e.inv.toLinearMap (S.ι.toLinearMap a) = x
            rw [ha]
            exact congrArg (fun u : FLModule.Hom M M => u.toLinearMap x) e.inv_hom
        strict_ι := fun i => by
          ext x
          constructor
          · rintro ⟨a, ha, rfl⟩
            exact ⟨e.inv.map_fil i ⟨S.ι.toLinearMap a, S.ι.map_fil i ⟨a, ha, rfl⟩, rfl⟩, ⟨a, rfl⟩⟩
          · rintro ⟨hxF, ⟨a, rfl⟩⟩
            have hmem : S.ι.toLinearMap a ∈ M'.fil i ⊓ LinearMap.range S.ι.toLinearMap := by
              refine ⟨?_, ⟨a, rfl⟩⟩
              have h1 := e.hom.map_fil i ⟨e.inv.toLinearMap (S.ι.toLinearMap a), hxF, rfl⟩
              have he1 : e.hom.toLinearMap (e.inv.toLinearMap (S.ι.toLinearMap a)) = S.ι.toLinearMap a :=
                congrArg (fun u : FLModule.Hom M' M' => u.toLinearMap (S.ι.toLinearMap a)) e.hom_inv
              rwa [he1] at h1
            rw [← S.strict_ι i] at hmem
            rcases hmem with ⟨a', ha'F, ha'eq⟩
            exact ⟨a, S.inj ha'eq ▸ ha'F, rfl⟩
        strict_π := fun i => by
          ext b
          constructor
          · rintro ⟨x, hxF, rfl⟩
            exact S.π.map_fil i ⟨e.hom.toLinearMap x, e.hom.map_fil i ⟨x, hxF, rfl⟩, rfl⟩
          · intro hbF
            rw [← S.strict_π i] at hbF
            rcases hbF with ⟨y, hyF, rfl⟩
            refine ⟨e.inv.toLinearMap y, e.inv.map_fil i ⟨y, hyF, rfl⟩, ?_⟩
            change S.π.toLinearMap (e.hom.toLinearMap (e.inv.toLinearMap y)) = S.π.toLinearMap y
            have he1 : e.hom.toLinearMap (e.inv.toLinearMap y) = y :=
              congrArg (fun u : FLModule.Hom M' M' => u.toLinearMap y) e.hom_inv
            rw [he1] }
    exact FLModule.HasCyclicSimpleDevissage.ext hS hA hB

/-- `FLModule.HasTorsionRankOneDevissage` is invariant under FL isomorphism. -/
lemma FLModule.hasTorsionRankOneDevissage_of_iso {p : ℕ} [hp : ThePrime p] {n : ℕ}
    {M M' : FLModule.{0, 0} ℤ_[p] (RingHom.id ℤ_[p]) p}
    (e : FLModule.Iso M M') (hM' : FLModule.HasTorsionRankOneDevissage (p := p) n M') :
    FLModule.HasTorsionRankOneDevissage (p := p) n M := by
  cases hM' with
  | zero _ hsub =>
    refine FLModule.HasTorsionRankOneDevissage.zero M ⟨fun x y => ?_⟩
    have h1 : e.hom.toLinearMap x = e.hom.toLinearMap y := hsub.elim _ _
    have hx := congrArg (fun u : FLModule.Hom M M => u.toLinearMap x) e.inv_hom
    have hy := congrArg (fun u : FLModule.Hom M M => u.toLinearMap y) e.inv_hom
    exact hx.symm.trans ((congrArg e.inv.toLinearMap h1).trans hy)
  | rankOneMod m r hm hr _ e' =>
    exact FLModule.HasTorsionRankOneDevissage.rankOneMod m r hm hr M (e.trans e')
  | @ext A _ B S hA hB =>
    have hS : FLModule.StrictShortExact A M B :=
      { ι := FLModule.Hom.comp e.inv S.ι
        π := FLModule.Hom.comp S.π e.hom
        inj := fun a₁ a₂ h => S.inj (by
          have h1 := congrArg e.hom.toLinearMap h
          have ha₁ := congrArg (fun u : FLModule.Hom M' M' => u.toLinearMap (S.ι.toLinearMap a₁)) e.hom_inv
          have ha₂ := congrArg (fun u : FLModule.Hom M' M' => u.toLinearMap (S.ι.toLinearMap a₂)) e.hom_inv
          exact ha₁.symm.trans (h1.trans ha₂))
        surj := fun b => by
          obtain ⟨y, rfl⟩ := S.surj b
          exact ⟨e.inv.toLinearMap y, congrArg S.π.toLinearMap
            (congrArg (fun u : FLModule.Hom M' M' => u.toLinearMap y) e.hom_inv)⟩
        exact := by
          ext x
          constructor
          · rintro ⟨a, rfl⟩
            change S.π.toLinearMap (e.hom.toLinearMap (e.inv.toLinearMap (S.ι.toLinearMap a))) = 0
            have he1 : e.hom.toLinearMap (e.inv.toLinearMap (S.ι.toLinearMap a)) = S.ι.toLinearMap a :=
              congrArg (fun u : FLModule.Hom M' M' => u.toLinearMap (S.ι.toLinearMap a)) e.hom_inv
            rw [he1]
            exact LinearMap.mem_ker.mp (S.exact ▸ ⟨a, rfl⟩)
          · intro hker
            have hmem : e.hom.toLinearMap x ∈ LinearMap.range S.ι.toLinearMap :=
              S.exact.symm ▸ hker
            rcases hmem with ⟨a, ha⟩
            refine ⟨a, ?_⟩
            change e.inv.toLinearMap (S.ι.toLinearMap a) = x
            rw [ha]
            exact congrArg (fun u : FLModule.Hom M M => u.toLinearMap x) e.inv_hom
        strict_ι := fun i => by
          ext x
          constructor
          · rintro ⟨a, ha, rfl⟩
            exact ⟨e.inv.map_fil i ⟨S.ι.toLinearMap a, S.ι.map_fil i ⟨a, ha, rfl⟩, rfl⟩, ⟨a, rfl⟩⟩
          · rintro ⟨hxF, ⟨a, rfl⟩⟩
            have hmem : S.ι.toLinearMap a ∈ M'.fil i ⊓ LinearMap.range S.ι.toLinearMap := by
              refine ⟨?_, ⟨a, rfl⟩⟩
              have h1 := e.hom.map_fil i ⟨e.inv.toLinearMap (S.ι.toLinearMap a), hxF, rfl⟩
              have he1 : e.hom.toLinearMap (e.inv.toLinearMap (S.ι.toLinearMap a)) = S.ι.toLinearMap a :=
                congrArg (fun u : FLModule.Hom M' M' => u.toLinearMap (S.ι.toLinearMap a)) e.hom_inv
              rwa [he1] at h1
            rw [← S.strict_ι i] at hmem
            rcases hmem with ⟨a', ha'F, ha'eq⟩
            exact ⟨a, S.inj ha'eq ▸ ha'F, rfl⟩
        strict_π := fun i => by
          ext b
          constructor
          · rintro ⟨x, hxF, rfl⟩
            exact S.π.map_fil i ⟨e.hom.toLinearMap x, e.hom.map_fil i ⟨x, hxF, rfl⟩, rfl⟩
          · intro hbF
            rw [← S.strict_π i] at hbF
            rcases hbF with ⟨y, hyF, rfl⟩
            refine ⟨e.inv.toLinearMap y, e.inv.map_fil i ⟨y, hyF, rfl⟩, ?_⟩
            change S.π.toLinearMap (e.hom.toLinearMap (e.inv.toLinearMap y)) = S.π.toLinearMap y
            have he1 : e.hom.toLinearMap (e.inv.toLinearMap y) = y :=
              congrArg (fun u : FLModule.Hom M' M' => u.toLinearMap y) e.hom_inv
            rw [he1] }
    exact FLModule.HasTorsionRankOneDevissage.ext hS hA hB

/-- **Essential-Image Subquotient Closure on `HasCyclicSimpleDevissage` (Fontaine–Laffaille 1982,
Theorem 6.1(c), no `HasTorsionRankOneDevissage`):** -/
theorem TcrisHom.subquotient_closure_of_cyclicSimpleDevissage.{u, w}
    {p : ℕ} [hp : ThePrime p]
    {k : Type u} [Field k] [CharP k p] (hperf : Function.Surjective (frobenius k p))
    (ι : k →+* OFlat (p := p))
    {Γ : Type w} [Group Γ] (ψ : Γ →* Gp p) (hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x)
    (hIrredC : ∀ (d : ℕ) (hd : 0 < d) (r : Fin d → ℕ) (hr : ∀ j, r j < p - 1) (u : kˣ)
      (W : AddSubgroup (TcrisHom (FLModule.cyclicSimpleWittModOne (p := p) k hperf d hd r hr u)
        (AcrisModUnramTarget (p := p) ι 1 ψ hfix))),
      (∀ (g : Γ) (t), t ∈ W → TcrisHom.galAction _ (AcrisModUnramTarget (p := p) ι 1 ψ hfix) g t ∈ W) →
      W = ⊥ ∨ W = ⊤)
    (hFE : ∀ {X Y : FLModule.{u, u} (@WittMod p ⟨hp.out⟩ k _ 1) (@WittMod.frob p ⟨hp.out⟩ k _ _ 1) p},
      FLModule.HasCyclicSimpleDevissage (p := p) hperf X →
      FLModule.HasCyclicSimpleDevissage (p := p) hperf Y →
      TcrisHom.UnramIsFullOn (AcrisModUnramTarget (p := p) ι 1 ψ hfix) X Y ∧
      TcrisHom.UnramExt1Injective.{u, u, w, 0} (AcrisModUnramTarget (p := p) ι 1 ψ hfix) X Y)
    {M : FLModule.{u, u} (@WittMod p ⟨hp.out⟩ k _ 1) (@WittMod.frob p ⟨hp.out⟩ k _ _ 1) p}
    (hM : FLModule.HasCyclicSimpleDevissage (p := p) hperf M)
    (W : AddSubgroup (TcrisHom M (AcrisModUnramTarget (p := p) ι 1 ψ hfix)))
    (hW_gal : ∀ (g : Γ) (t : TcrisHom M (AcrisModUnramTarget (p := p) ι 1 ψ hfix)),
      t ∈ W → TcrisHom.galAction M (AcrisModUnramTarget (p := p) ι 1 ψ hfix) g t ∈ W) :
    let P := AcrisModUnramTarget (p := p) ι 1 ψ hfix
    ∃ K : FLModule.StrictSubmodule M,
      (TcrisHom.map P K.mkQHom).range = W ∧
      FLModule.HasCyclicSimpleDevissage (p := p) hperf K.toFLModule ∧
      FLModule.HasCyclicSimpleDevissage (p := p) hperf K.quotientFL ∧
      Nonempty (TcrisHom K.quotientFL P ≃+ W) ∧
      Nonempty ((TcrisHom M P ⧸ W) ≃+ TcrisHom K.toFLModule P) := by
  let P := AcrisModUnramTarget (p := p) ι 1 ψ hfix
  have hOfBotOrTop : ∀ (X : FLModule.{u, u} (@WittMod p ⟨hp.out⟩ k _ 1) (@WittMod.frob p ⟨hp.out⟩ k _ _ 1) p)
      (hX : FLModule.HasCyclicSimpleDevissage (p := p) hperf X)
      (WX : AddSubgroup (TcrisHom X P)),
      WX = ⊥ ∨ WX = ⊤ →
      ∃ K : FLModule.StrictSubmodule X,
        (TcrisHom.map P K.mkQHom).range = WX ∧
        FLModule.HasCyclicSimpleDevissage (p := p) hperf K.toFLModule ∧
        FLModule.HasCyclicSimpleDevissage (p := p) hperf K.quotientFL := by
    intro X hX WX hcases
    rcases hcases with rfl | rfl
    · refine ⟨FLModule.StrictSubmodule.top X, ?_,
        FLModule.hasCyclicSimpleDevissage_of_iso (FLModule.StrictSubmodule.topToFLIso X) hX,
        FLModule.HasCyclicSimpleDevissage.zero _ ⟨fun a b => by
          obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective (FLModule.StrictSubmodule.top X).carrier a
          obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective (FLModule.StrictSubmodule.top X).carrier b
          have h0 : ∀ z : X.Carrier, (FLModule.StrictSubmodule.top X).carrier.mkQ z = 0 := fun z =>
            (Submodule.Quotient.mk_eq_zero (FLModule.StrictSubmodule.top X).carrier).mpr trivial
          rw [h0 x, h0 y]⟩⟩
      ext t
      rw [AddMonoidHom.mem_range, AddSubgroup.mem_bot]
      constructor
      · rintro ⟨f, rfl⟩
        ext x
        change f.toLinearMap ((FLModule.StrictSubmodule.top X).carrier.mkQ x) = 0
        have h0 : (FLModule.StrictSubmodule.top X).carrier.mkQ x = 0 :=
          (Submodule.Quotient.mk_eq_zero _).mpr trivial
        rw [h0]; exact map_zero f.toLinearMap
      · intro ht; subst ht; exact ⟨0, map_zero _⟩
    · refine ⟨FLModule.StrictSubmodule.bot X, ?_,
        FLModule.HasCyclicSimpleDevissage.zero _ ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ => by
          have ha0 : a = 0 := (Submodule.mem_bot _).mp ha
          have hb0 : b = 0 := (Submodule.mem_bot _).mp hb
          exact Subtype.ext (ha0.trans hb0.symm)⟩,
        FLModule.hasCyclicSimpleDevissage_of_iso (FLModule.StrictSubmodule.botQuotientIso X) hX⟩
      ext t
      simp only [AddMonoidHom.mem_range, AddSubgroup.mem_top, iff_true]
      let eBot := FLModule.StrictSubmodule.botQuotientIso X
      refine ⟨TcrisHom.map P eBot.hom t, ?_⟩
      change TcrisHom.map P eBot.inv (TcrisHom.map P eBot.hom t) = t
      rw [← TcrisHom.map_comp, eBot.hom_inv, TcrisHom.map_id_apply]
  have hMain : ∀ {X : FLModule.{u, u} (@WittMod p ⟨hp.out⟩ k _ 1) (@WittMod.frob p ⟨hp.out⟩ k _ _ 1) p}
      (hX : FLModule.HasCyclicSimpleDevissage (p := p) hperf X)
      (WX : AddSubgroup (TcrisHom X P))
      (hWX : ∀ (g : Γ) (t : TcrisHom X P), t ∈ WX → TcrisHom.galAction X P g t ∈ WX),
      ∃ K : FLModule.StrictSubmodule X,
        (TcrisHom.map P K.mkQHom).range = WX ∧
        FLModule.HasCyclicSimpleDevissage (p := p) hperf K.toFLModule ∧
        FLModule.HasCyclicSimpleDevissage (p := p) hperf K.quotientFL := by
    intro X hX
    induction hX with
    | zero X hsub =>
      intro WX _
      apply hOfBotOrTop X (FLModule.HasCyclicSimpleDevissage.zero X hsub) WX
      left; ext t; simp only [AddSubgroup.mem_bot]
      constructor
      · intro _; ext x; rw [hsub.elim x 0, map_zero]; rfl
      · intro ht; subst ht; exact WX.zero_mem
    | rankOneUnit X r hr u eX =>
      intro WX _
      obtain ⟨_, _, ⟨eZp⟩, _⟩ :=
        TcrisHom.exists_linearEquiv_rankOneUnit_zpModOne (p := p) hperf ι r hr u ψ hfix
      let eAll : TcrisHom X P ≃+ ZpMod p 1 :=
        { toFun := fun t => eZp (TcrisHom.map P eX.inv t)
          invFun := fun z => TcrisHom.map P eX.hom (eZp.symm z)
          left_inv := fun t => by
            dsimp only
            rw [AddEquiv.symm_apply_apply, ← TcrisHom.map_comp, eX.inv_hom, TcrisHom.map_id_apply]
          right_inv := fun z => by
            dsimp only
            rw [← TcrisHom.map_comp, eX.hom_inv, TcrisHom.map_id_apply, AddEquiv.apply_symm_apply]
          map_add' := fun t₁ t₂ => by rw [map_add, map_add] }
      exact hOfBotOrTop X (FLModule.HasCyclicSimpleDevissage.rankOneUnit X r hr u eX) WX
        (addSubgroup_eq_bot_or_top_of_equiv_zpModOne eAll WX)
    | cyclicSimple X d hd r hr u eX =>
      intro WX hWX
      let WX' : AddSubgroup (TcrisHom (FLModule.cyclicSimpleWittModOne (p := p) k hperf d hd r hr u) P) :=
        WX.comap (TcrisHom.map P eX.hom)
      have hWX'_gal : ∀ (g : Γ) (t), t ∈ WX' → TcrisHom.galAction _ P g t ∈ WX' := fun g t ht => by
        change TcrisHom.map P eX.hom (TcrisHom.galAction _ P g t) ∈ WX
        rw [TcrisHom.map_galAction]; exact hWX g _ ht
      have hcases : WX = ⊥ ∨ WX = ⊤ := by
        rcases hIrredC d hd r hr u WX' hWX'_gal with h0 | htop
        · left; ext t; simp only [AddSubgroup.mem_bot]
          constructor
          · intro ht
            have h1 : TcrisHom.map P eX.inv t ∈ WX' := by
              change TcrisHom.map P eX.hom (TcrisHom.map P eX.inv t) ∈ WX
              rwa [← TcrisHom.map_comp, eX.inv_hom, TcrisHom.map_id_apply]
            rw [h0, AddSubgroup.mem_bot] at h1
            have h2 := congrArg (TcrisHom.map P eX.hom) h1
            rwa [← TcrisHom.map_comp, eX.inv_hom, TcrisHom.map_id_apply, map_zero] at h2
          · intro ht; subst ht; exact WX.zero_mem
        · right; rw [eq_top_iff]; intro t _
          have h1 : TcrisHom.map P eX.inv t ∈ WX' := by rw [htop]; trivial
          change TcrisHom.map P eX.hom (TcrisHom.map P eX.inv t) ∈ WX at h1
          rwa [← TcrisHom.map_comp, eX.inv_hom, TcrisHom.map_id_apply] at h1
      exact hOfBotOrTop X (FLModule.HasCyclicSimpleDevissage.cyclicSimple X d hd r hr u eX) WX hcases
    | @ext X₁ X X₂ SX hX₁ hX₂ ih₁ ih₂ =>
      intro WX hWX
      let W₂ := WX.comap (TcrisHom.map P SX.π)
      have hW₂_gal : ∀ (g : Γ) (t), t ∈ W₂ → TcrisHom.galAction X₂ P g t ∈ W₂ := fun g t ht => by
        change TcrisHom.map P SX.π (TcrisHom.galAction X₂ P g t) ∈ WX
        rw [TcrisHom.map_galAction]; exact hWX g _ ht
      let W₁ := WX.map (TcrisHom.map P SX.ι)
      have hW₁_gal : ∀ (g : Γ) (t), t ∈ W₁ → TcrisHom.galAction X₁ P g t ∈ W₁ := by
        rintro g _ ⟨t, ht, rfl⟩
        exact ⟨TcrisHom.galAction X P g t, hWX g t ht, (TcrisHom.map_galAction P SX.ι g t).symm⟩
      obtain ⟨K₂, hK₂, hK₂_sub, hK₂_quot⟩ := ih₂ W₂ hW₂_gal
      obtain ⟨K₁, hK₁, hK₁_sub, hK₁_quot⟩ := ih₁ W₁ hW₁_gal
      have hFE_K := hFE hK₂_sub hK₁_quot
      obtain ⟨K, hK, ⟨hS_sub⟩, ⟨hS_quot⟩⟩ :=
        TcrisHom.subquotient_closure_of_strictShortExact P SX WX hWX K₂ hK₂ K₁ hK₁
          (TcrisHom.map_surjective_of_cyclicSimpleDevissage hperf ι ψ hfix hX₂ SX)
          (fun E SE _ hSp => hFE_K.2 E SE hSp) hFE_K.1
      exact ⟨K, hK, FLModule.HasCyclicSimpleDevissage.ext hS_sub hK₁_sub hK₂_sub,
        FLModule.HasCyclicSimpleDevissage.ext hS_quot hK₁_quot hK₂_quot⟩
  obtain ⟨K, hK, hK_sub, hK_quot⟩ := hMain hM W hW_gal
  have heq := TcrisHom.subquotient_equivs_of_realizes P K W hK
    (TcrisHom.map_surjective_of_cyclicSimpleDevissage hperf ι ψ hfix hK_quot K.strictShortExact)
  exact ⟨K, hK, hK_sub, hK_quot, ⟨heq.1⟩, ⟨heq.2⟩⟩

/-- Pulling back a `StrictSubmodule` along an FL isomorphism `e : X ≃ Y`. -/
def FLModule.StrictSubmodule.comapIso {R : Type*} [CommRing R] {σ : R →+* R} {q : ℕ}
    {X Y : FLModule R σ q} (e : FLModule.Iso X Y) (K' : FLModule.StrictSubmodule Y) :
    FLModule.StrictSubmodule X where
  carrier := Submodule.comap e.hom.toLinearMap K'.carrier
  divFrob_mem := fun i x hx => by
    change e.hom.toLinearMap (X.divFrob i x) ∈ K'.carrier
    rw [e.hom.comm_divFrob i x]
    exact K'.divFrob_mem i ⟨e.hom.toLinearMap x.1, e.hom.map_fil i ⟨x.1, x.2, rfl⟩⟩ hx
  span_divFrob := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨_, ⟨i, rfl⟩, ⟨x, hx, rfl⟩⟩
      change e.hom.toLinearMap (X.divFrob i.1 x) ∈ K'.carrier
      rw [e.hom.comm_divFrob i.1 x]
      exact K'.divFrob_mem i.1 ⟨e.hom.toLinearMap x.1, e.hom.map_fil i.1 ⟨x.1, x.2, rfl⟩⟩ hx
    · intro x hx
      have hex : e.hom.toLinearMap x ∈ Submodule.span R (⋃ i : Fin (q - 1),
          { y : Y.Carrier | ∃ z : Y.fil i.1, z.1 ∈ K'.carrier ∧ y = Y.divFrob i.1 z }) := by
        rw [K'.span_divFrob]; exact hx
      have hx_eq : x = e.inv.toLinearMap (e.hom.toLinearMap x) :=
        (congrArg (fun u : FLModule.Hom X X => u.toLinearMap x) e.inv_hom).symm
      rw [hx_eq]
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hex
      · rintro _ ⟨_, ⟨i, rfl⟩, ⟨y, hyK, rfl⟩⟩
        rw [e.inv.comm_divFrob i.1 y]
        refine Submodule.subset_span (Set.mem_iUnion.mpr
          ⟨i, ⟨e.inv.toLinearMap y.1, e.inv.map_fil i.1 ⟨y.1, y.2, rfl⟩⟩, ?_, rfl⟩)
        change e.hom.toLinearMap (e.inv.toLinearMap y.1) ∈ K'.carrier
        have he1 := congrArg (fun u : FLModule.Hom Y Y => u.toLinearMap y.1) e.hom_inv
        change e.hom.toLinearMap (e.inv.toLinearMap y.1) = y.1 at he1
        rw [he1]; exact hyK
      · rw [map_zero]; exact Submodule.zero_mem _
      · intro a b _ _ ha hb; rw [map_add]; exact Submodule.add_mem _ ha hb
      · intro c a _ ha; rw [map_smul]; exact Submodule.smul_mem _ c ha

/-- The induced FL isomorphism `(K'.comapIso e).toFLModule ≃ K'.toFLModule`. -/
def FLModule.StrictSubmodule.comapIsoToFLIso {R : Type*} [CommRing R] {σ : R →+* R} {q : ℕ}
    {X Y : FLModule R σ q} (e : FLModule.Iso X Y) (K' : FLModule.StrictSubmodule Y) :
    FLModule.Iso (K'.comapIso e).toFLModule K'.toFLModule where
  hom :=
    { toLinearMap :=
        { toFun := fun ⟨x, hx⟩ => ⟨e.hom.toLinearMap x, hx⟩
          map_add' := fun x y => Subtype.ext (map_add e.hom.toLinearMap x.1 y.1)
          map_smul' := fun c x => Subtype.ext (map_smul e.hom.toLinearMap c x.1) }
      map_fil := fun i => by rintro _ ⟨x, hx, rfl⟩; exact e.hom.map_fil i ⟨x.1, hx, rfl⟩
      comm_divFrob := fun i x => Subtype.ext (e.hom.comm_divFrob i ⟨x.1.1, x.2⟩) }
  inv :=
    { toLinearMap :=
        { toFun := fun ⟨y, hy⟩ => ⟨e.inv.toLinearMap y, by
            change e.hom.toLinearMap (e.inv.toLinearMap y) ∈ K'.carrier
            have he1 := congrArg (fun u : FLModule.Hom Y Y => u.toLinearMap y) e.hom_inv
            change e.hom.toLinearMap (e.inv.toLinearMap y) = y at he1
            rw [he1]; exact hy⟩
          map_add' := fun x y => Subtype.ext (map_add e.inv.toLinearMap x.1 y.1)
          map_smul' := fun c x => Subtype.ext (map_smul e.inv.toLinearMap c x.1) }
      map_fil := fun i => by rintro _ ⟨y, hy, rfl⟩; exact e.inv.map_fil i ⟨y.1, hy, rfl⟩
      comm_divFrob := fun i y => Subtype.ext (e.inv.comm_divFrob i ⟨y.1.1, y.2⟩) }
  hom_inv := FLModule.Hom.ext fun ⟨y, _⟩ =>
    Subtype.ext (congrArg (fun u : FLModule.Hom Y Y => u.toLinearMap y) e.hom_inv)
  inv_hom := FLModule.Hom.ext fun ⟨x, _⟩ =>
    Subtype.ext (congrArg (fun u : FLModule.Hom X X => u.toLinearMap x) e.inv_hom)

/-- The induced FL isomorphism `(K'.comapIso e).quotientFL ≃ K'.quotientFL`. -/
def FLModule.StrictSubmodule.comapIsoQuotientIso {R : Type*} [CommRing R] {σ : R →+* R} {q : ℕ}
    {X Y : FLModule R σ q} (e : FLModule.Iso X Y) (K' : FLModule.StrictSubmodule Y) :
    FLModule.Iso (K'.comapIso e).quotientFL K'.quotientFL :=
  let K := K'.comapIso e
  let hker1 : K.carrier ≤ LinearMap.ker (K'.carrier.mkQ.comp e.hom.toLinearMap) := fun x hx => by
    change K'.carrier.mkQ (e.hom.toLinearMap x) = 0
    exact (Submodule.Quotient.mk_eq_zero K'.carrier).mpr hx
  let f1 := Submodule.liftQ K.carrier (K'.carrier.mkQ.comp e.hom.toLinearMap) hker1
  let hker2 : K'.carrier ≤ LinearMap.ker (K.carrier.mkQ.comp e.inv.toLinearMap) := fun y hy => by
    change K.carrier.mkQ (e.inv.toLinearMap y) = 0
    refine (Submodule.Quotient.mk_eq_zero K.carrier).mpr ?_
    change e.hom.toLinearMap (e.inv.toLinearMap y) ∈ K'.carrier
    have he1 := congrArg (fun u : FLModule.Hom Y Y => u.toLinearMap y) e.hom_inv
    change e.hom.toLinearMap (e.inv.toLinearMap y) = y at he1
    rw [he1]; exact hy
  let f2 := Submodule.liftQ K'.carrier (K.carrier.mkQ.comp e.inv.toLinearMap) hker2
  { hom :=
      { toLinearMap := f1
        map_fil := fun i => by
          rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
          exact ⟨e.hom.toLinearMap x, e.hom.map_fil i ⟨x, hx, rfl⟩, rfl⟩
        comm_divFrob := fun i y => by
          obtain ⟨x, hx, hxy⟩ := y.2
          have hy_eq : y = ⟨K.mkQHom.toLinearMap x, K.mkQHom.map_fil i ⟨x, hx, rfl⟩⟩ :=
            Subtype.ext hxy.symm
          have hdivK : K.quotientFL.divFrob i y = K.carrier.mkQ (X.divFrob i ⟨x, hx⟩) := by
            rw [hy_eq, ← K.mkQHom.comm_divFrob i ⟨x, hx⟩]; rfl
          have hLHS : f1 (K.quotientFL.divFrob i y) =
              K'.carrier.mkQ (Y.divFrob i ⟨e.hom.toLinearMap x, e.hom.map_fil i ⟨x, hx, rfl⟩⟩) := by
            rw [hdivK]
            change K'.carrier.mkQ (e.hom.toLinearMap (X.divFrob i ⟨x, hx⟩)) = _
            rw [e.hom.comm_divFrob i ⟨x, hx⟩]
          have hRHS : ∀ hmem, K'.quotientFL.divFrob i ⟨f1 y.1, hmem⟩ =
              K'.carrier.mkQ (Y.divFrob i ⟨e.hom.toLinearMap x, e.hom.map_fil i ⟨x, hx, rfl⟩⟩) := fun hmem => by
            have hsub : (⟨f1 y.1, hmem⟩ : K'.quotientFL.fil i) =
                ⟨K'.mkQHom.toLinearMap (e.hom.toLinearMap x),
                  K'.mkQHom.map_fil i ⟨e.hom.toLinearMap x, e.hom.map_fil i ⟨x, hx, rfl⟩, rfl⟩⟩ :=
              Subtype.ext (congrArg f1 hxy.symm)
            rw [hsub, ← K'.mkQHom.comm_divFrob i ⟨e.hom.toLinearMap x, e.hom.map_fil i ⟨x, hx, rfl⟩⟩]; rfl
          exact hLHS.trans (hRHS _).symm }
    inv :=
      { toLinearMap := f2
        map_fil := fun i => by
          rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
          exact ⟨e.inv.toLinearMap y, e.inv.map_fil i ⟨y, hy, rfl⟩, rfl⟩
        comm_divFrob := fun i z => by
          obtain ⟨y, hy, hyz⟩ := z.2
          have hz_eq : z = ⟨K'.mkQHom.toLinearMap y, K'.mkQHom.map_fil i ⟨y, hy, rfl⟩⟩ :=
            Subtype.ext hyz.symm
          have hdivK' : K'.quotientFL.divFrob i z = K'.carrier.mkQ (Y.divFrob i ⟨y, hy⟩) := by
            rw [hz_eq, ← K'.mkQHom.comm_divFrob i ⟨y, hy⟩]; rfl
          have hLHS : f2 (K'.quotientFL.divFrob i z) =
              K.carrier.mkQ (X.divFrob i ⟨e.inv.toLinearMap y, e.inv.map_fil i ⟨y, hy, rfl⟩⟩) := by
            rw [hdivK']
            change K.carrier.mkQ (e.inv.toLinearMap (Y.divFrob i ⟨y, hy⟩)) = _
            rw [e.inv.comm_divFrob i ⟨y, hy⟩]
          have hRHS : ∀ hmem, K.quotientFL.divFrob i ⟨f2 z.1, hmem⟩ =
              K.carrier.mkQ (X.divFrob i ⟨e.inv.toLinearMap y, e.inv.map_fil i ⟨y, hy, rfl⟩⟩) := fun hmem => by
            have hsub : (⟨f2 z.1, hmem⟩ : K.quotientFL.fil i) =
                ⟨K.mkQHom.toLinearMap (e.inv.toLinearMap y),
                  K.mkQHom.map_fil i ⟨e.inv.toLinearMap y, e.inv.map_fil i ⟨y, hy, rfl⟩, rfl⟩⟩ :=
              Subtype.ext (congrArg f2 hyz.symm)
            rw [hsub, ← K.mkQHom.comm_divFrob i ⟨e.inv.toLinearMap y, e.inv.map_fil i ⟨y, hy, rfl⟩⟩]; rfl
          exact hLHS.trans (hRHS _).symm }
    hom_inv := FLModule.Hom.ext fun z => by
      obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective K'.carrier z
      change K'.carrier.mkQ (e.hom.toLinearMap (e.inv.toLinearMap y)) = K'.carrier.mkQ y
      have he1 := congrArg (fun u : FLModule.Hom Y Y => u.toLinearMap y) e.hom_inv
      change e.hom.toLinearMap (e.inv.toLinearMap y) = y at he1
      rw [he1]
    inv_hom := FLModule.Hom.ext fun z => by
      obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective K.carrier z
      change K.carrier.mkQ (e.inv.toLinearMap (e.hom.toLinearMap x)) = K.carrier.mkQ x
      have he2 := congrArg (fun u : FLModule.Hom X X => u.toLinearMap x) e.inv_hom
      change e.inv.toLinearMap (e.hom.toLinearMap x) = x at he2
      rw [he2] }

/-- Additive equivalence `TcrisHom (rankOneMod 1 r hr) (AcrisModPeriodTarget n) ≃+ ZpMod p 1`
for `1 ≤ n` and `r < p - 1`, built from `TcrisHom.rankOneModGen`. -/
noncomputable def TcrisHom.rankOneModOneEquivZpModOne {p : ℕ} [hp : ThePrime p]
    (n r : ℕ) (hn : 1 ≤ n) (hr : r < p - 1) :
    TcrisHom (FLModule.rankOneMod (p := p) 1 r hr) (AcrisModPeriodTarget (p := p) n) ≃+
      ZpMod p 1 :=
  let ψ : ZpMod p 1 →+ TcrisHom (FLModule.rankOneMod (p := p) 1 r hr) (AcrisModPeriodTarget (p := p) n) :=
    (Submodule.liftQ (Ideal.span {(p : ℤ_[p]) ^ 1})
      ({ toFun := fun b => b • TcrisHom.rankOneModGen (p := p) n 1 r hn hr
         map_add' := fun a b => add_smul a b _
         map_smul' := fun c b => mul_smul c b _ } : ℤ_[p] →ₗ[ℤ_[p]] _)
      (fun b hb => by
        rw [LinearMap.mem_ker]
        exact (TcrisHom.smul_rankOneModGen_eq_zero_iff n 1 r hn hr b).mpr
          (Ideal.mem_span_singleton.mp hb))).toAddMonoidHom
  (AddEquiv.ofBijective ψ ⟨fun x y hxy => by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
      have hsub : (a - b) • TcrisHom.rankOneModGen (p := p) n 1 r hn hr = 0 := by
        rw [sub_smul, sub_eq_zero]; exact hxy
      exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr
        ((TcrisHom.smul_rankOneModGen_eq_zero_iff n 1 r hn hr (a - b)).mp hsub)),
    fun f => by
      obtain ⟨b, rfl⟩ := TcrisHom.eq_smul_rankOneModGen n 1 r hn hr f
      exact ⟨Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ 1}) b, rfl⟩⟩).symm

/-- Every `AddMonoidHom` between `TcrisHom _ (AcrisModPeriodTarget n)` modules is `ℤ_[p]`-linear. -/
private lemma TcrisHom.zpLinear_of_addMonoidHom {p : ℕ} [hp : ThePrime p] (n : ℕ)
    {A B : FLModule.{0, 0} ℤ_[p] (RingHom.id ℤ_[p]) p}
    (α : TcrisHom A (AcrisModPeriodTarget (p := p) n) →+
      TcrisHom B (AcrisModPeriodTarget (p := p) n)) :
    ∃ αL : TcrisHom A (AcrisModPeriodTarget (p := p) n) →ₗ[ℤ_[p]]
      TcrisHom B (AcrisModPeriodTarget (p := p) n), ∀ t, αL t = α t := by
  let P := AcrisModPeriodTarget (p := p) n
  refine ⟨{
    toFun := α
    map_add' := map_add α
    map_smul' := fun c t => by
      let m : ℕ := (PadicInt.toZModPow (p := p) n c).val
      have hcm : ∀ {Z : FLModule.{0, 0} ℤ_[p] (RingHom.id ℤ_[p]) p} (f : TcrisHom Z P),
          c • f = m • f := fun f => by
        ext z
        change c • (f.toLinearMap z : AcrisMod (p := p) n) = ((m • f).toLinearMap z : AcrisMod (p := p) n)
        have hns : ((m • f).toLinearMap z : AcrisMod (p := p) n) = m • (f.toLinearMap z : AcrisMod (p := p) n) := by
          induction m with
          | zero => simp; rfl
          | succ k ih => rw [succ_nsmul, succ_nsmul, ← ih]; rfl
        rw [hns, ← Nat.cast_smul_eq_nsmul ℤ_[p], ← sub_eq_zero, ← sub_smul]
        have hker : c - (m : ℤ_[p]) ∈ Ideal.span {(p : ℤ_[p]) ^ n} := by
          rw [← PadicInt.ker_toZModPow (p := p) n, RingHom.mem_ker, map_sub, map_natCast,
            ZMod.natCast_zmod_val, sub_self]
        rcases Ideal.mem_span_singleton.mp hker with ⟨q, hq⟩
        rw [hq, mul_smul, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
        let y : AcrisMod (p := p) n := q • (f.toLinearMap z : AcrisMod (p := p) n)
        have hy : (p ^ n : ℕ) • y = ((p ^ n : ℕ) : AcrisMod (p := p) n) * y := nsmul_eq_mul (p ^ n) y
        have h0 : ((p ^ n : ℕ) : AcrisMod (p := p) n) * y = (0 : AcrisMod (p := p) n) := by
          rw [AcrisMod.natCast_p_pow_eq_zero' (p := p) n, zero_mul]
        exact hy.trans h0
      change α (c • t) = c • α t
      rw [hcm t, hcm (α t), map_nsmul] }, fun _ => rfl⟩

/-- Helper: trivial `⊥` or `⊤` realization for `HasTorsionRankOneDevissage`. -/
private lemma TcrisHom.subquotient_closure_of_botOrTop_torsion {p : ℕ} [hp : ThePrime p] (n : ℕ)
    (X : FLModule.{0, 0} ℤ_[p] (RingHom.id ℤ_[p]) p)
    (hX : FLModule.HasTorsionRankOneDevissage (p := p) n X)
    (WX : AddSubgroup (TcrisHom X (AcrisModPeriodTarget (p := p) n)))
    (hcases : WX = ⊥ ∨ WX = ⊤) :
    let P := AcrisModPeriodTarget (p := p) n
    ∃ K : FLModule.StrictSubmodule X,
      (TcrisHom.map P K.mkQHom).range = WX ∧
      FLModule.HasTorsionRankOneDevissage (p := p) n K.toFLModule ∧
      FLModule.HasTorsionRankOneDevissage (p := p) n K.quotientFL := by
  let P := AcrisModPeriodTarget (p := p) n
  rcases hcases with rfl | rfl
  · refine ⟨FLModule.StrictSubmodule.top X, ?_,
      FLModule.hasTorsionRankOneDevissage_of_iso (FLModule.StrictSubmodule.topToFLIso X) hX,
      FLModule.HasTorsionRankOneDevissage.zero _ ⟨fun a b => by
        obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective (FLModule.StrictSubmodule.top X).carrier a
        obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective (FLModule.StrictSubmodule.top X).carrier b
        have h0 : ∀ z : X.Carrier, (FLModule.StrictSubmodule.top X).carrier.mkQ z = 0 := fun z =>
          (Submodule.Quotient.mk_eq_zero (FLModule.StrictSubmodule.top X).carrier).mpr trivial
        rw [h0 x, h0 y]⟩⟩
    ext t
    rw [AddMonoidHom.mem_range, AddSubgroup.mem_bot]
    constructor
    · rintro ⟨f, rfl⟩
      ext x
      change f.toLinearMap ((FLModule.StrictSubmodule.top X).carrier.mkQ x) = 0
      have h0 : (FLModule.StrictSubmodule.top X).carrier.mkQ x = 0 :=
        (Submodule.Quotient.mk_eq_zero _).mpr trivial
      rw [h0]; exact map_zero f.toLinearMap
    · intro ht; subst ht; exact ⟨0, map_zero _⟩
  · refine ⟨FLModule.StrictSubmodule.bot X, ?_,
      FLModule.HasTorsionRankOneDevissage.zero _ ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ => by
        have ha0 : a = 0 := (Submodule.mem_bot _).mp ha
        have hb0 : b = 0 := (Submodule.mem_bot _).mp hb
        exact Subtype.ext (ha0.trans hb0.symm)⟩,
      FLModule.hasTorsionRankOneDevissage_of_iso (FLModule.StrictSubmodule.botQuotientIso X) hX⟩
    ext t
    simp only [AddMonoidHom.mem_range, AddSubgroup.mem_top, iff_true]
    let eBot := FLModule.StrictSubmodule.botQuotientIso X
    exact ⟨TcrisHom.map P eBot.hom t, by
      change TcrisHom.map P eBot.inv (TcrisHom.map P eBot.hom t) = t
      rw [← TcrisHom.map_comp, eBot.hom_inv, TcrisHom.map_id_apply]⟩

/-- Helper: inductive extension step for `HasTorsionRankOneDevissage` subquotient closure.
Keeping `X₁, X, X₂, SX` abstract avoids unfolding concrete `rankOneMod` structures in the kernel. -/
private lemma TcrisHom.subquotient_closure_of_torsionDevissage_ext {p : ℕ} [hp : ThePrime p] (n : ℕ)
    {X₁ X X₂ : FLModule.{0, 0} ℤ_[p] (RingHom.id ℤ_[p]) p}
    (SX : FLModule.StrictShortExact X₁ X X₂)
    (hXt : ∀ x : X.Carrier, p ^ n • x = 0)
    (hX₂ : FLModule.HasTorsionRankOneDevissage (p := p) n X₂)
    (WX : AddSubgroup (TcrisHom X (AcrisModPeriodTarget (p := p) n)))
    (hWX : ∀ (g : Gp p) (t), t ∈ WX → TcrisHom.galAction X (AcrisModPeriodTarget (p := p) n) g t ∈ WX)
    (K₂ : FLModule.StrictSubmodule X₂)
    (hK₂ : (TcrisHom.map (AcrisModPeriodTarget (p := p) n) K₂.mkQHom).range =
      WX.comap (TcrisHom.map (AcrisModPeriodTarget (p := p) n) SX.π))
    (hK₂_sub : FLModule.HasTorsionRankOneDevissage (p := p) n K₂.toFLModule)
    (hK₂_quot : FLModule.HasTorsionRankOneDevissage (p := p) n K₂.quotientFL)
    (K₁ : FLModule.StrictSubmodule X₁)
    (hK₁ : (TcrisHom.map (AcrisModPeriodTarget (p := p) n) K₁.mkQHom).range =
      WX.map (TcrisHom.map (AcrisModPeriodTarget (p := p) n) SX.ι))
    (hK₁_sub : FLModule.HasTorsionRankOneDevissage (p := p) n K₁.toFLModule)
    (hK₁_quot : FLModule.HasTorsionRankOneDevissage (p := p) n K₁.quotientFL) :
    ∃ K : FLModule.StrictSubmodule X,
      (TcrisHom.map (AcrisModPeriodTarget (p := p) n) K.mkQHom).range = WX ∧
      FLModule.HasTorsionRankOneDevissage (p := p) n K.toFLModule ∧
      FLModule.HasTorsionRankOneDevissage (p := p) n K.quotientFL := by
  let P := AcrisModPeriodTarget (p := p) n
  have hK₂t : ∀ x : K₂.toFLModule.Carrier, p ^ n • x = 0 := fun ⟨y, _⟩ => by
    apply Subtype.ext; change p ^ n • y = 0
    obtain ⟨z, rfl⟩ := SX.surj y
    rw [← map_nsmul, hXt z, map_zero]
  have hK₁t : ∀ x : K₁.quotientFL.Carrier, p ^ n • x = 0 := fun q => by
    obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective K₁.carrier q
    change p ^ n • K₁.carrier.mkQ a = 0
    rw [← map_nsmul]
    have ha0 : p ^ n • a = 0 := SX.inj (by rw [map_nsmul, hXt, map_zero])
    rw [ha0, map_zero]
  have hFE := TcrisHom.isFullOn_and_ext1Injective_of_torsionDevissage (p := p) n hK₂_sub hK₁_quot hK₂t hK₁t
  obtain ⟨_, _, hSX_surj⟩ := TcrisHom.shortExact_acrisMod_of_torsionDevissage n hXt SX hX₂
  obtain ⟨K, hK, ⟨hS_sub⟩, ⟨hS_quot⟩⟩ :=
    TcrisHom.subquotient_closure_of_strictShortExact P SX WX hWX K₂ hK₂ K₁ hK₁ hSX_surj
      (fun E SE hEt ⟨τ, hτG, hτ_sec⟩ => by
        obtain ⟨τL, hτL⟩ := TcrisHom.zpLinear_of_addMonoidHom n τ
        exact hFE.2 E (hEt (p ^ n) hXt) SE ⟨τL, fun g t => by rw [hτL, hτL]; exact hτG g t,
          fun t => by rw [hτL]; exact hτ_sec t⟩)
      (fun α hαG => by
        obtain ⟨αL, hαL⟩ := TcrisHom.zpLinear_of_addMonoidHom n α
        obtain ⟨u, hu⟩ := hFE.1 αL (fun g t => by rw [hαL, hαL]; exact hαG g t)
        refine ⟨u, ?_⟩
        ext t x
        exact (congrArg (fun F : TcrisHom K₁.quotientFL P →ₗ[ℤ_[p]] TcrisHom K₂.toFLModule P =>
          (F t).toLinearMap x) hu).trans (congrArg (fun f : TcrisHom K₂.toFLModule P => f.toLinearMap x) (hαL t)))
  exact ⟨K, hK, FLModule.HasTorsionRankOneDevissage.ext hS_sub hK₁_sub hK₂_sub,
    FLModule.HasTorsionRankOneDevissage.ext hS_quot hK₁_quot hK₂_quot⟩

/-- Subquotient closure for `FLModule.rankOneMod m r hr` (with `m ≤ n`), proved by induction on `m`. -/
private lemma TcrisHom.subquotient_closure_rankOneMod {p : ℕ} [hp : ThePrime p] (n : ℕ) :
    ∀ (m r : ℕ), m ≤ n → ∀ (hr : r < p - 1)
      (WX : AddSubgroup (TcrisHom (FLModule.rankOneMod (p := p) m r hr) (AcrisModPeriodTarget (p := p) n))),
      (∀ (g : Gp p) (t), t ∈ WX → TcrisHom.galAction _ (AcrisModPeriodTarget (p := p) n) g t ∈ WX) →
      ∃ K : FLModule.StrictSubmodule (FLModule.rankOneMod (p := p) m r hr),
        (TcrisHom.map (AcrisModPeriodTarget (p := p) n) K.mkQHom).range = WX ∧
        FLModule.HasTorsionRankOneDevissage (p := p) n K.toFLModule ∧
        FLModule.HasTorsionRankOneDevissage (p := p) n K.quotientFL := by
  let P := AcrisModPeriodTarget (p := p) n
  intro m
  induction m with
  | zero =>
    intro r _ hr WX _
    have hsub : Subsingleton (FLModule.rankOneMod (p := p) 0 r hr).Carrier := by
      refine ⟨fun a b => ?_⟩
      obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective a
      obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective b
      exact Ideal.Quotient.eq.mpr (by rw [pow_zero, Ideal.span_singleton_one]; trivial)
    apply TcrisHom.subquotient_closure_of_botOrTop_torsion n _
      (FLModule.HasTorsionRankOneDevissage.zero _ hsub) WX
    left; ext t; simp only [AddSubgroup.mem_bot]
    constructor
    · intro _; ext x; rw [hsub.elim x 0, map_zero]; rfl
    · intro ht; subst ht; exact WX.zero_mem
  | succ k ih =>
    intro r hm hr WX hWX
    by_cases hk0 : k = 0
    · subst hk0
      have hn1 : 1 ≤ n := hm
      let eZp := TcrisHom.rankOneModOneEquivZpModOne (p := p) n r hn1 hr
      exact TcrisHom.subquotient_closure_of_botOrTop_torsion n _
        (FLModule.HasTorsionRankOneDevissage.rankOneMod 1 r hm hr _
          ⟨FLModule.Hom.id _, FLModule.Hom.id _, FLModule.Hom.ext (fun _ => rfl), FLModule.Hom.ext (fun _ => rfl)⟩)
        WX (addSubgroup_eq_bot_or_top_of_equiv_zpModOne eZp WX)
    · let SX := FLModule.rankOneMod_succ_strictShortExact (p := p) k r hr
      let W₂ := WX.comap (TcrisHom.map P SX.π)
      let W₁ := WX.map (TcrisHom.map P SX.ι)
      have hW₁_gal : ∀ (g : Gp p) (t), t ∈ W₁ → TcrisHom.galAction _ P g t ∈ W₁ := by
        rintro g _ ⟨t, ht, rfl⟩
        exact ⟨TcrisHom.galAction _ P g t, hWX g t ht, (TcrisHom.map_galAction P SX.ι g t).symm⟩
      have hn1 : 1 ≤ n := by omega
      let eZp := TcrisHom.rankOneModOneEquivZpModOne (p := p) n r hn1 hr
      have h1dev : FLModule.HasTorsionRankOneDevissage (p := p) n (FLModule.rankOneMod (p := p) 1 r hr) :=
        FLModule.HasTorsionRankOneDevissage.rankOneMod 1 r hn1 hr _
          ⟨FLModule.Hom.id _, FLModule.Hom.id _, FLModule.Hom.ext (fun _ => rfl), FLModule.Hom.ext (fun _ => rfl)⟩
      obtain ⟨K₂, hK₂, hK₂_sub, hK₂_quot⟩ :=
        TcrisHom.subquotient_closure_of_botOrTop_torsion n _ h1dev W₂
          (addSubgroup_eq_bot_or_top_of_equiv_zpModOne eZp W₂)
      obtain ⟨K₁, hK₁, hK₁_sub, hK₁_quot⟩ := ih r (by omega) hr W₁ hW₁_gal
      have hXt : ∀ x : (FLModule.rankOneMod (p := p) (k + 1) r hr).Carrier, p ^ n • x = 0 := fun x => by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        change p ^ n • Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ (k + 1)}) a = 0
        rw [nsmul_eq_mul, ← map_natCast (Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ (k + 1)})),
          ← map_mul, Nat.cast_pow]
        rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
        refine ⟨(p : ℤ_[p]) ^ (n - (k + 1)) * a, ?_⟩
        rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hm]
      exact TcrisHom.subquotient_closure_of_torsionDevissage_ext n SX hXt h1dev WX hWX
        K₂ hK₂ hK₂_sub hK₂_quot K₁ hK₁ hK₁_sub hK₁_quot

/-- **Essential-Image Subquotient Closure on `HasTorsionRankOneDevissage` (Fontaine–Laffaille
1982, Theorem 6.1(c) over `ℤ_[p]`):**
For any `n ≥ 1`, any `p^n`-torsion FL module `M` over `(ℤ_[p], id, p)` admitting
`FLModule.HasTorsionRankOneDevissage n M`, and any `G_p`-stable `AddSubgroup`
`W ≤ TcrisHom M (AcrisModPeriodTarget n)`, there exists a strict FL submodule
`K : FLModule.StrictSubmodule M` such that:
1. `(TcrisHom.map (AcrisModPeriodTarget n) K.mkQHom).range = W`,
2. `HasTorsionRankOneDevissage n K.toFLModule` and `HasTorsionRankOneDevissage n K.quotientFL`,
3. `Nonempty (TcrisHom K.quotientFL P ≃+ W)` and `Nonempty ((TcrisHom M P ⧸ W) ≃+ TcrisHom K.toFLModule P)`. -/
theorem TcrisHom.subquotient_closure_of_torsionDevissage {p : ℕ} [hp : ThePrime p] (n : ℕ)
    {M : FLModule.{0, 0} ℤ_[p] (RingHom.id ℤ_[p]) p}
    (hM : FLModule.HasTorsionRankOneDevissage (p := p) n M)
    (hM_tors : ∀ x : M.Carrier, p ^ n • x = 0)
    (W : AddSubgroup (TcrisHom M (AcrisModPeriodTarget (p := p) n)))
    (hW_gal : ∀ (g : Gp p) (t : TcrisHom M (AcrisModPeriodTarget (p := p) n)),
      t ∈ W → TcrisHom.galAction M (AcrisModPeriodTarget (p := p) n) g t ∈ W) :
    let P := AcrisModPeriodTarget (p := p) n
    ∃ K : FLModule.StrictSubmodule M,
      (TcrisHom.map P K.mkQHom).range = W ∧
      FLModule.HasTorsionRankOneDevissage (p := p) n K.toFLModule ∧
      FLModule.HasTorsionRankOneDevissage (p := p) n K.quotientFL ∧
      Nonempty (TcrisHom K.quotientFL P ≃+ W) ∧
      Nonempty ((TcrisHom M P ⧸ W) ≃+ TcrisHom K.toFLModule P) := by
  let P := AcrisModPeriodTarget (p := p) n
  have hMain : ∀ {X : FLModule.{0, 0} ℤ_[p] (RingHom.id ℤ_[p]) p}
      (hX : FLModule.HasTorsionRankOneDevissage (p := p) n X)
      (hXt : ∀ x : X.Carrier, p ^ n • x = 0)
      (WX : AddSubgroup (TcrisHom X P))
      (hWX : ∀ (g : Gp p) (t : TcrisHom X P), t ∈ WX → TcrisHom.galAction X P g t ∈ WX),
      ∃ K : FLModule.StrictSubmodule X,
        (TcrisHom.map P K.mkQHom).range = WX ∧
        FLModule.HasTorsionRankOneDevissage (p := p) n K.toFLModule ∧
        FLModule.HasTorsionRankOneDevissage (p := p) n K.quotientFL := by
    intro X hX
    induction hX with
    | zero X hsub =>
      intro _ WX _
      apply TcrisHom.subquotient_closure_of_botOrTop_torsion n X
        (FLModule.HasTorsionRankOneDevissage.zero X hsub) WX
      left; ext t; simp only [AddSubgroup.mem_bot]
      constructor
      · intro _; ext x; rw [hsub.elim x 0, map_zero]; rfl
      · intro ht; subst ht; exact WX.zero_mem
    | rankOneMod m r hm hr X eX =>
      intro _ WX hWX
      let WX' : AddSubgroup (TcrisHom (FLModule.rankOneMod (p := p) m r hr) P) :=
        WX.comap (TcrisHom.map P eX.hom)
      have hWX'_gal : ∀ (g : Gp p) (t), t ∈ WX' → TcrisHom.galAction _ P g t ∈ WX' := fun g t ht => by
        change TcrisHom.map P eX.hom (TcrisHom.galAction _ P g t) ∈ WX
        rw [TcrisHom.map_galAction]; exact hWX g _ ht
      obtain ⟨K', hK', hK'_sub, hK'_quot⟩ :=
        TcrisHom.subquotient_closure_rankOneMod n m r hm hr WX' hWX'_gal
      let K := K'.comapIso eX
      let eSub := K'.comapIsoToFLIso eX
      let eQuot := K'.comapIsoQuotientIso eX
      refine ⟨K, ?_, FLModule.hasTorsionRankOneDevissage_of_iso eSub hK'_sub,
        FLModule.hasTorsionRankOneDevissage_of_iso eQuot hK'_quot⟩
      ext t
      have hcomm : FLModule.Hom.comp eQuot.hom K.mkQHom = FLModule.Hom.comp K'.mkQHom eX.hom :=
        FLModule.Hom.ext fun _ => rfl
      constructor
      · rintro ⟨f, rfl⟩
        have hmem : TcrisHom.map P K'.mkQHom (TcrisHom.map P eQuot.inv f) ∈ WX' := by
          rw [← hK']; exact ⟨TcrisHom.map P eQuot.inv f, rfl⟩
        change TcrisHom.map P eX.hom (TcrisHom.map P K'.mkQHom (TcrisHom.map P eQuot.inv f)) ∈ WX at hmem
        have heq : TcrisHom.map P eX.hom (TcrisHom.map P K'.mkQHom (TcrisHom.map P eQuot.inv f)) =
            TcrisHom.map P K.mkQHom f := by
          ext x
          change f.toLinearMap (eQuot.inv.toLinearMap (eQuot.hom.toLinearMap (K.mkQHom.toLinearMap x))) =
            f.toLinearMap (K.mkQHom.toLinearMap x)
          congr 1
          exact congrArg (fun u : FLModule.Hom K.quotientFL K.quotientFL =>
            u.toLinearMap (K.mkQHom.toLinearMap x)) eQuot.inv_hom
        rwa [heq] at hmem
      · intro htW
        have htW' : TcrisHom.map P eX.inv t ∈ WX' := by
          change TcrisHom.map P eX.hom (TcrisHom.map P eX.inv t) ∈ WX
          rwa [← TcrisHom.map_comp, eX.inv_hom, TcrisHom.map_id_apply]
        rw [← hK'] at htW'
        rcases htW' with ⟨f', hf'⟩
        refine ⟨TcrisHom.map P eQuot.hom f', ?_⟩
        rw [← TcrisHom.map_comp, hcomm, TcrisHom.map_comp, hf',
          ← TcrisHom.map_comp, eX.inv_hom, TcrisHom.map_id_apply]
    | @ext X₁ X X₂ SX hX₁ hX₂ ih₁ ih₂ =>
      intro hXt WX hWX
      have hX₁t : ∀ a : X₁.Carrier, p ^ n • a = 0 := fun a =>
        SX.inj (by rw [map_nsmul, hXt, map_zero])
      have hX₂t : ∀ b : X₂.Carrier, p ^ n • b = 0 := fun b => by
        obtain ⟨x, rfl⟩ := SX.surj b; rw [← map_nsmul, hXt x, map_zero]
      let W₂ := WX.comap (TcrisHom.map P SX.π)
      have hW₂_gal : ∀ (g : Gp p) (t), t ∈ W₂ → TcrisHom.galAction X₂ P g t ∈ W₂ := fun g t ht => by
        change TcrisHom.map P SX.π (TcrisHom.galAction X₂ P g t) ∈ WX
        rw [TcrisHom.map_galAction]; exact hWX g _ ht
      let W₁ := WX.map (TcrisHom.map P SX.ι)
      have hW₁_gal : ∀ (g : Gp p) (t), t ∈ W₁ → TcrisHom.galAction X₁ P g t ∈ W₁ := by
        rintro g _ ⟨t, ht, rfl⟩
        exact ⟨TcrisHom.galAction X P g t, hWX g t ht, (TcrisHom.map_galAction P SX.ι g t).symm⟩
      obtain ⟨K₂, hK₂, hK₂_sub, hK₂_quot⟩ := ih₂ hX₂t W₂ hW₂_gal
      obtain ⟨K₁, hK₁, hK₁_sub, hK₁_quot⟩ := ih₁ hX₁t W₁ hW₁_gal
      exact TcrisHom.subquotient_closure_of_torsionDevissage_ext n SX hXt hX₂ WX hWX
        K₂ hK₂ hK₂_sub hK₂_quot K₁ hK₁ hK₁_sub hK₁_quot
  obtain ⟨K, hK, hK_sub, hK_quot⟩ := hMain hM hM_tors W hW_gal
  obtain ⟨_, _, hK_surj⟩ :=
    TcrisHom.shortExact_acrisMod_of_torsionDevissage n hM_tors K.strictShortExact hK_quot
  have heq := TcrisHom.subquotient_equivs_of_realizes P K W hK hK_surj
  exact ⟨K, hK, hK_sub, hK_quot, ⟨heq.1⟩, ⟨heq.2⟩⟩

/-- **Bridge to `PrescribedLatticeRealization.pulledBackAcrisIntegralLift_evalL_bijective`:**
Given a strict FL submodule `K` of `hM₀.toFLModule / p^n` whose image under `T_cris^*` equals the
mod-`p^n` lattice image `(L / p^n L) ↪ T_cris^*(M₀ / p^n M₀)` (produced by
`TcrisHom.subquotient_closure_of_torsionDevissage`), the pulled-back integral lift on `L` has
bijective `evalL`. -/
theorem exists_pulledBackAcrisIntegralLift_evalL_bijective_of_subquotientClosure
    {p : ℕ} [hp : ThePrime p] {Γ : Type*} [Group Γ] [OverGp Γ p]
    {L₀ : Type*} [AddCommGroup L₀] [Module ℤ_[p] L₀]
    (ρ₀ : Representation ℤ_[p] Γ L₀) (L : Submodule ℤ_[p] L₀)
    (hL_gal : ∀ (g : Γ) (x : L₀), x ∈ L → ρ₀ g x ∈ L)
    {ιL : Type*} [Fintype ιL] [DecidableEq ιL] (bL : Module.Basis ιL ℤ_[p] L)
    {M₀ : @Submodule ℤ_[p] (Dcris (p := p) (dualRep ρ₀)) _ _ (Dcris.moduleCoeff (p := p) (dualRep ρ₀))}
    {hM₀ : IsStronglyDivisible (p := p) (dualRep ρ₀) M₀}
    (lift₀ : AcrisIntegralLift (p := p) ρ₀ hM₀)
    {n : ℕ} (hpn : ∀ x : L₀, ((p : ℤ_[p]) ^ n) • x ∈ L)
    (hbij₀ : Function.Bijective lift₀.evalL)
    (hmod_inj : Function.Injective (lift₀.evalLMod n))
    (K : FLModule.StrictSubmodule (hM₀.toFLModule.modPow hM₀.sat_p_zp n))
    (hK_realizes : (TcrisHom.map
        ((AcrisModPeriodTargetQuot (p := p) n).compGroupHom (toGp (Γ := Γ))) K.mkQHom).range =
      ((L.map (Submodule.mkQ (Ideal.span {(p : ℤ_[p]) ^ n} • (⊤ : Submodule ℤ_[p] L₀)))).toAddSubgroup.map
        (lift₀.evalLMod n).toAddMonoidHom)) :
    ∃ (K' : StrictFLSubmodule hM₀.toFLModule hM₀.sat_p_zp n)
      (hK_dvd : ∀ (ℓ : L) (d : Dcris (p := p) (dualRep ρ₀)) (hd : d ∈ K'.preimage),
        (p : Acris (p := p)) ^ n ∣
          evalAt (p := p) (Acris (p := p)) ℓ.1 (lift₀.toAcrisTensor ⟨d, K'.preimage_le hd⟩)),
      Function.Bijective
        (pulledBackAcrisIntegralLift (p := p) ρ₀ L hL_gal bL lift₀ hpn K' hK_dvd).evalL := by
  let P := (AcrisModPeriodTargetQuot (p := p) n).compGroupHom (toGp (Γ := Γ))
  let J : Submodule ℤ_[p] L₀ := Ideal.span {(p : ℤ_[p]) ^ n} • (⊤ : Submodule ℤ_[p] L₀)
  let K' : StrictFLSubmodule hM₀.toFLModule hM₀.sat_p_zp n := K.toStrictFLSubmodule
  have hJ_le_L : J ≤ L := by
    rw [Submodule.smul_le]
    intro a ha x _
    rcases Ideal.mem_span_singleton.mp ha with ⟨c, rfl⟩
    rw [mul_comm, mul_smul]
    exact L.smul_mem c (hpn x)
  have hK_corr : ∀ ℓ : L₀, ℓ ∈ L ↔
      ∀ (d : Dcris (p := p) (dualRep ρ₀)) (hd : d ∈ K'.preimage),
        (p : Acris (p := p)) ^ n ∣
          evalAt (p := p) (Acris (p := p)) ℓ (lift₀.toAcrisTensor ⟨d, K'.preimage_le hd⟩) := by
    intro ℓ
    have hiff1 : (∀ (d : Dcris (p := p) (dualRep ρ₀)) (hd : d ∈ K'.preimage),
          (p : Acris (p := p)) ^ n ∣
            evalAt (p := p) (Acris (p := p)) ℓ (lift₀.toAcrisTensor ⟨d, K'.preimage_le hd⟩)) ↔
        TcrisHom.map P K.subtypeHom (lift₀.evalLMod n (J.mkQ ℓ)) = 0 := by
      constructor
      · intro hdvd
        ext ⟨z, hzK⟩
        let _ : AddCommGroup hM₀.toFLModule.Carrier := hM₀.toFLModule.addCommGroup
        let _ : Module ℤ_[p] hM₀.toFLModule.Carrier := hM₀.toFLModule.module
        obtain ⟨⟨d, hdM₀⟩, rfl⟩ := Submodule.mkQ_surjective _ z
        have hdK : d ∈ K'.preimage := ⟨hdM₀, hzK⟩
        change AcrisMod.mk (p := p) n
          (evalAt (p := p) (Acris (p := p)) ℓ (lift₀.toAcrisTensor ⟨d, hdM₀⟩)) = 0
        change Ideal.Quotient.mk (Ideal.span {(p : Acris (p := p)) ^ n}) _ = 0
        rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
        exact hdvd d hdK
      · intro h0 d hdK
        have hdM₀ : d ∈ M₀ := K'.preimage_le hdK
        have hzK : (hM₀.toFLModule.modPowMkQ n ⟨d, hdM₀⟩ :
            (hM₀.toFLModule.modPow hM₀.sat_p_zp n).Carrier) ∈ K.carrier := hdK.choose_spec
        have hmk0 := congrArg (fun f : TcrisHom K.toFLModule P =>
          f.toLinearMap ⟨hM₀.toFLModule.modPowMkQ n ⟨d, hdM₀⟩, hzK⟩) h0
        change Ideal.Quotient.mk (Ideal.span {(p : Acris (p := p)) ^ n}) _ = 0 at hmk0
        exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hmk0)
    rw [hiff1]
    change ℓ ∈ L ↔ TcrisHom.map P K.strictShortExact.ι (lift₀.evalLMod n (J.mkQ ℓ)) = 0
    rw [TcrisHom.map_ι_eq_zero_iff_exists_π P K.strictShortExact, ← AddMonoidHom.mem_range]
    change ℓ ∈ L ↔ lift₀.evalLMod n (J.mkQ ℓ) ∈ (TcrisHom.map P K.mkQHom).range
    rw [hK_realizes]
    constructor
    · intro hℓL
      exact ⟨J.mkQ ℓ, ⟨ℓ, hℓL, rfl⟩, rfl⟩
    · rintro ⟨q, ⟨ℓ', hℓ'L, rfl⟩, hqeq⟩
      have hmk : J.mkQ ℓ' = J.mkQ ℓ := hmod_inj hqeq
      have hdiff : ℓ - ℓ' ∈ J := (Submodule.Quotient.eq J).mp hmk.symm
      have hℓ_eq : ℓ = ℓ' + (ℓ - ℓ') := by abel
      rw [hℓ_eq]
      exact L.add_mem hℓ'L (hJ_le_L hdiff)
  exact ⟨K', fun ℓ d hd => (hK_corr ℓ.1).mp ℓ.2 d hd,
    pulledBackAcrisIntegralLift_evalL_bijective ρ₀ L hL_gal bL lift₀ hpn K' hK_corr hbij₀⟩

end SubquotientClosure

/-! ============================================================================================
## Section 4: Examples
============================================================================================ -/

section Regressions

variable {p : ℕ} [hp : ThePrime p]

/-- **Example 1 (Extended Rank-Two Counterexample + Arbitrary-Unit `Ext¹` Injectivity):** -/
theorem regression_irredRankTwo_and_rankOneUnit_ext1
    (hp2 : 2 < p) (u : (ZMod p)ˣ)
    (ι' : @GaloisField p ⟨hp.out⟩ 2 →+* OFlat (p := p))
    (hfix' : ∀ (g : Gp p) (x : ZMod p), g • (ι' (algebraMap (ZMod p) (@GaloisField p ⟨hp.out⟩ 2) x)) =
      ι' (algebraMap (ZMod p) (@GaloisField p ⟨hp.out⟩ 2) x)) :
    haveI : Fact p.Prime := ⟨hp.out⟩
    let k' := GaloisField p 2
    let ι : ZMod p →+* OFlat (p := p) := ι'.comp (algebraMap (ZMod p) k')
    let hperf : Function.Surjective (frobenius (ZMod p) p) :=
      Finite.surjective_of_injective (frobenius_inj (ZMod p) p)
    let uW : (WittMod p (ZMod p) 1)ˣ := Units.map (WittMod.equivModOne p hperf).symm.toMonoidHom u
    let hr0 : 0 < p - 1 := by omega
    let hr1 : 1 < p - 1 := by omega
    let P := AcrisModUnramTarget (p := p) ι 1 (MonoidHom.id (Gp p)) hfix'
    TcrisHom.UnramExt1Injective P
      (FLModule.rankOneUnit (WittMod p (ZMod p) 1) (WittMod.frob p (ZMod p) 1) p 1 hr1 uW)
      (FLModule.rankOneUnit (WittMod p (ZMod p) 1) (WittMod.frob p (ZMod p) 1) p 0 hr0 uW) ∧
    TcrisHom.UnramExt1Injective P
      (FLModule.rankOneUnit (WittMod p (ZMod p) 1) (WittMod.frob p (ZMod p) 1) p 0 hr0 1)
      (FLModule.rankOneUnit (WittMod p (ZMod p) 1) (WittMod.frob p (ZMod p) 1) p 0 hr0 uW) ∧
    TcrisHom.UnramExt1Injective P
      (FLModule.rankOneUnit (WittMod p (ZMod p) 1) (WittMod.frob p (ZMod p) 1) p 0 hr0 uW)
      (FLModule.rankOneUnit (WittMod p (ZMod p) 1) (WittMod.frob p (ZMod p) 1) p 1 hr1 1) := by
  have : Fact p.Prime := ⟨hp.out⟩
  let k' := GaloisField p 2
  let ι : ZMod p →+* OFlat (p := p) := ι'.comp (algebraMap (ZMod p) k')
  let hperf : Function.Surjective (frobenius (ZMod p) p) :=
    Finite.surjective_of_injective (frobenius_inj (ZMod p) p)
  let uW : (WittMod p (ZMod p) 1)ˣ := Units.map (WittMod.equivModOne p hperf).symm.toMonoidHom u
  have hr0 : 0 < p - 1 := by omega
  have hr1 : 1 < p - 1 := by omega
  have hψ : Function.Surjective (MonoidHom.id (Gp p)) := Function.surjective_id
  refine ⟨?_, ?_, ?_⟩
  · exact TcrisHom.unram_ext1Injective_rankOneUnit_self_zmod ι (MonoidHom.id (Gp p)) hψ hfix'
      (by omega : 0 ≤ 1) hr1 uW
  · exact TcrisHom.unram_ext1Injective_rankOneUnit_eq_zmod ι (MonoidHom.id (Gp p)) hψ hfix'
      hr0 uW 1
  · exact TcrisHom.unram_ext1Injective_rankOneUnit_of_lt (by omega : 0 < 1) hr1 1 uW _

/-- **Example 2 (Nontrivial Rank-3 Direct Sum Subquotient Closure over `ℤ_[p]`):** -/
theorem regression_rankThree_subquotient_closure (hp3 : 3 < p) :
    let hr0 : 0 < p - 1 := by omega
    let hr1 : 1 < p - 1 := by omega
    let hr2 : 2 < p - 1 := by omega
    let M : FLModule.{0, 0} ℤ_[p] (RingHom.id ℤ_[p]) p :=
      FLModule.pi ![FLModule.rankOneMod (p := p) 1 0 hr0,
                    FLModule.rankOneMod (p := p) 1 1 hr1,
                    FLModule.rankOneMod (p := p) 1 2 hr2]
    let P := AcrisModPeriodTarget (p := p) 1
    Nontrivial M.Carrier ∧
    (∀ (W : AddSubgroup (TcrisHom M P)),
      (∀ (g : Gp p) (t : TcrisHom M P), t ∈ W → TcrisHom.galAction M P g t ∈ W) →
      ∃ K : FLModule.StrictSubmodule M,
        (TcrisHom.map P K.mkQHom).range = W ∧
        Nonempty (TcrisHom K.quotientFL P ≃+ W) ∧
        Nonempty ((TcrisHom M P ⧸ W) ≃+ TcrisHom K.toFLModule P)) := by
  have hr0 : 0 < p - 1 := by omega
  have hr1 : 1 < p - 1 := by omega
  have hr2 : 2 < p - 1 := by omega
  let F : Fin 3 → FLModule.{0, 0} ℤ_[p] (RingHom.id ℤ_[p]) p :=
    ![FLModule.rankOneMod (p := p) 1 0 hr0,
      FLModule.rankOneMod (p := p) 1 1 hr1,
      FLModule.rankOneMod (p := p) 1 2 hr2]
  let M := FLModule.pi F
  have hdev0 : FLModule.HasTorsionRankOneDevissage (p := p) 1 (F 0) :=
    FLModule.HasTorsionRankOneDevissage.rankOneMod 1 0 le_rfl hr0 (F 0)
      ⟨FLModule.Hom.id _, FLModule.Hom.id _, FLModule.Hom.ext (fun _ => rfl), FLModule.Hom.ext (fun _ => rfl)⟩
  have hdev1 : FLModule.HasTorsionRankOneDevissage (p := p) 1 (F 1) :=
    FLModule.HasTorsionRankOneDevissage.rankOneMod 1 1 le_rfl hr1 (F 1)
      ⟨FLModule.Hom.id _, FLModule.Hom.id _, FLModule.Hom.ext (fun _ => rfl), FLModule.Hom.ext (fun _ => rfl)⟩
  have hdev2 : FLModule.HasTorsionRankOneDevissage (p := p) 1 (F 2) :=
    FLModule.HasTorsionRankOneDevissage.rankOneMod 1 2 le_rfl hr2 (F 2)
      ⟨FLModule.Hom.id _, FLModule.Hom.id _, FLModule.Hom.ext (fun _ => rfl), FLModule.Hom.ext (fun _ => rfl)⟩
  let S1 := FLModule.pi_strictShortExact_fin_succ (fun j : Fin 2 => F j.succ)
  let S0 := FLModule.pi_strictShortExact_fin_succ F
  let S2 := FLModule.pi_strictShortExact_fin_succ (fun j : Fin 1 => F j.succ.succ)
  have hsub0 : Subsingleton (FLModule.pi (fun j : Fin 0 => F j.succ.succ.succ)).Carrier :=
    ⟨fun a b => funext fun j => Fin.elim0 j⟩
  have hdev_tail1 : FLModule.HasTorsionRankOneDevissage (p := p) 1 (FLModule.pi (fun j : Fin 1 => F j.succ.succ)) :=
    FLModule.HasTorsionRankOneDevissage.ext S2 hdev2 (FLModule.HasTorsionRankOneDevissage.zero _ hsub0)
  have hdev_tail2 : FLModule.HasTorsionRankOneDevissage (p := p) 1 (FLModule.pi (fun j : Fin 2 => F j.succ)) :=
    FLModule.HasTorsionRankOneDevissage.ext S1 hdev1 hdev_tail1
  have hdevM : FLModule.HasTorsionRankOneDevissage (p := p) 1 M :=
    FLModule.HasTorsionRankOneDevissage.ext S0 hdev0 hdev_tail2
  have hMtors : ∀ x : M.Carrier, p ^ 1 • x = 0 := fun x => funext fun j => by
    have h1 : ∀ (a : ZpMod p 1), p ^ 1 • a = 0 := fun a => by
      obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective a
      rw [← Nat.cast_smul_eq_nsmul ℤ_[p]]
      change Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ 1}) ((p : ℤ_[p]) ^ 1 * c) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      exact ⟨c, rfl⟩
    fin_cases j
    · exact h1 (x 0)
    · exact h1 (x 1)
    · exact h1 (x 2)
  have hnt : Nontrivial M.Carrier := by
    let v : M.Carrier := fun j =>
      match j with
      | ⟨0, _⟩ => (1 : ZpMod p 1)
      | ⟨1, _⟩ => (0 : ZpMod p 1)
      | ⟨2, _⟩ => (0 : ZpMod p 1)
    refine ⟨⟨v, 0, fun h => ?_⟩⟩
    have h0 : (1 : ZpMod p 1) = 0 := congrFun h 0
    have hmem : (1 : ℤ_[p]) ∈ Ideal.span {(p : ℤ_[p]) ^ 1} :=
      Ideal.Quotient.eq_zero_iff_mem.mp h0
    rcases Ideal.mem_span_singleton.mp hmem with ⟨q, hq⟩
    have hmod := congrArg (PadicInt.toZModPow (p := p) 1) hq
    rw [map_one, map_mul, map_pow, map_natCast,
      show (p : ZMod (p ^ 1)) ^ 1 = 0 from by
        rw [pow_one (p : ZMod (p ^ 1))]
        exact (ZMod.natCast_eq_zero_iff p (p ^ 1)).mpr (by rw [pow_one]), zero_mul] at hmod
    have : Fact p.Prime := ⟨hp.out⟩
    have : NeZero (p ^ 1) := ⟨pow_ne_zero 1 hp.out.ne_zero⟩
    have h1 : (1 : ZMod (p ^ 1)).val = (0 : ZMod (p ^ 1)).val := congrArg ZMod.val hmod
    rw [ZMod.val_zero, ZMod.val_one'' (by rw [pow_one]; exact hp.out.ne_one)] at h1
    omega
  refine ⟨hnt, fun W hW => ?_⟩
  obtain ⟨K, hK, _, _, hE1, hE2⟩ := TcrisHom.subquotient_closure_of_torsionDevissage 1 hdevM hMtors W hW
  exact ⟨K, hK, hE1, hE2⟩

end Regressions

end New.Congruences.FontaineLaffaille
