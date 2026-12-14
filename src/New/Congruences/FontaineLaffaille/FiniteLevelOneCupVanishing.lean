/-
Copyright (c) 2026 Park Junhu.
SPDX-License-Identifier: Apache-2.0
-/
import New.Congruences.FontaineLaffaille.FiniteStrictImage
import New.Congruences.FontaineLaffaille.O6UnconditionalAssembly

/-!
# Level-one comparison over a finite field and exponent-one cup vanishing

The level-one theorems for finite Fontaine–Laffaille modules over a finite field `k` are restated
for arbitrary finite-length modules over `WittMod p k 1`, the form used by the unramified
comparison:

* `TcrisHom.unram_full_faithful_and_ext1Injective_wittModOne_finite`: faithfulness, fullness and
  `Ext¹`-injectivity;
* `TcrisHom.subquotient_closure_wittModOne_finite`: every Galois-stable subgroup of the
  realization is the image of the realization of a strict quotient.

They supply the dévissage hypotheses of the exponent-one unramified cup-coboundary theorem:
`isCupCoboundary_unconditional_unram_exponent_one` assumes only the two realized twisted
extensions.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1200000

namespace New.Congruences.FontaineLaffaille

open New New.Period New.Lift New.Variety Ideal Submodule TensorProduct

open private isFiniteLength_of_finite_carrier
  from New.Congruences.FontaineLaffaille.O1UnconditionalExt1

universe u

variable {p : ℕ} [hp : ThePrime p]

/-- A finite-length module over `WittMod p k 1`, for a finite field `k`, has a finite carrier. -/
theorem finite_of_isFiniteLength_wittModOne
    {k : Type u} [Field k] [CharP k p] [Finite k]
    (hperf : Function.Surjective (frobenius k p))
    {X : Type*} [AddCommGroup X] [Module (@WittMod p ⟨hp.out⟩ k _ 1) X]
    (hX : IsFiniteLength (@WittMod p ⟨hp.out⟩ k _ 1) X) : Finite X := by
  have : Fact p.Prime := ⟨hp.out⟩
  have : Finite (WittMod p k 1) := Finite.of_equiv k (WittMod.equivModOne p hperf).symm.toEquiv
  have : IsNoetherian (WittMod p k 1) X := (isFiniteLength_iff_isNoetherian_isArtinian.mp hX).1
  exact Module.finite_of_finite (WittMod p k 1)

/-- **Level-one full faithfulness and `Ext¹`-injectivity over a finite field, Witt form.** For
`p ≥ 5`, a finite field `k` and finite-length Fontaine–Laffaille modules `M`, `N` over
`WittMod p k 1`, the level-one realization is faithful and full on `(M, N)`, and an extension of
`M` by `N` whose realization splits equivariantly is split. -/
theorem TcrisHom.unram_full_faithful_and_ext1Injective_wittModOne_finite
    (hp5 : 5 ≤ p)
    {k : Type u} [Field k] [CharP k p] [Fintype k]
    (hperf : Function.Surjective (frobenius k p))
    (ι : k →+* OFlat (p := p))
    {Γ : Type} [Group Γ] (ψ : Γ →* Gp p)
    (hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x)
    (hψ_K0 : ∀ g : Gp p, (∀ x : k, g • ι x = ι x) → g ∈ Set.range ψ)
    {M N : FLModule.{u, u} (@WittMod p ⟨hp.out⟩ k _ 1) (@WittMod.frob p ⟨hp.out⟩ k _ _ 1) p}
    (hM_fl : IsFiniteLength (@WittMod p ⟨hp.out⟩ k _ 1) M.Carrier)
    (hN_fl : IsFiniteLength (@WittMod p ⟨hp.out⟩ k _ 1) N.Carrier) :
    let P := AcrisModUnramTarget (p := p) ι 1 ψ hfix
    Function.Injective (TcrisHom.map P (M := M) (N := N)) ∧
    TcrisHom.UnramIsFullOn P M N ∧ TcrisHom.UnramExt1Injective.{u, u, 0, 0} P M N := by
  have : Fact p.Prime := ⟨hp.out⟩
  intro P
  let e : WittMod p k 1 ≃+* k := WittMod.equivModOne p hperf
  have he_frob : ∀ r : WittMod p k 1, e (WittMod.frob p k 1 r) = frobenius k p (e r) :=
    WittMod.equivModOne_frob p hperf
  have he_symm_frob : ∀ r : k, e.symm (frobenius k p r) = WittMod.frob p k 1 (e.symm r) :=
    WittMod.equivModOne_symm_frob (p := p) k hperf
  have hfrobW : Function.Surjective (WittMod.frob p k 1) :=
    WittMod.frob_one_surjective (p := p) k hperf
  let Mk : FLModule.{u, u} k (frobenius k p) p :=
    M.restrictScalars e.symm.toRingHom he_symm_frob hfrobW
  let Nk : FLModule.{u, u} k (frobenius k p) p :=
    N.restrictScalars e.symm.toRingHom he_symm_frob hfrobW
  have hMfin : Finite M.Carrier := finite_of_isFiniteLength_wittModOne hperf hM_fl
  have hNfin : Finite N.Carrier := finite_of_isFiniteLength_wittModOne hperf hN_fl
  have hMk_fl : IsFiniteLength k Mk.Carrier :=
    @isFiniteLength_of_finite_carrier k _ Mk.Carrier _ _ (inferInstanceAs (Finite M.Carrier))
  have hNk_fl : IsFiniteLength k Nk.Carrier :=
    @isFiniteLength_of_finite_carrier k _ Nk.Carrier _ _ (inferInstanceAs (Finite N.Carrier))
  have h := TcrisHom.unram_full_faithful_and_ext1Injective_finite (p := p) hp5 ι ψ hfix hψ_K0
    Mk Nk hMk_fl hNk_fl
  let eM := FLModule.restrictScalars_symm_iso (p := p) e he_frob he_symm_frob hfrobW hperf M
  let eN := FLModule.restrictScalars_symm_iso (p := p) e he_frob he_symm_frob hfrobW hperf N
  exact ⟨TcrisHom.map_injective_unram_unconditional hperf ι ψ hfix hM_fl hN_fl,
    TcrisHom.unram_isFullOn_of_iso P eM eN h.2.1,
    TcrisHom.unram_ext1Injective_of_iso P eM eN h.2.2⟩

/-- **Level-one strict images over a finite field, Witt form.** For `p ≥ 5`, a finite field `k`
and a finite-length Fontaine–Laffaille module `M` over `WittMod p k 1`, every Galois-stable
subgroup `W` of the level-one realization of `M` is the image of the realization of a strict
quotient `M ⧸ K`; the realization of `M ⧸ K` is `W` and the realization of `K` is the quotient
by `W`. -/
theorem TcrisHom.subquotient_closure_wittModOne_finite
    (hp5 : 5 ≤ p)
    {k : Type u} [Field k] [CharP k p] [Fintype k]
    (hperf : Function.Surjective (frobenius k p))
    (ι : k →+* OFlat (p := p))
    {Γ : Type} [Group Γ] (ψ : Γ →* Gp p)
    (hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x)
    (hψ_K0 : ∀ g : Gp p, (∀ x : k, g • ι x = ι x) → g ∈ Set.range ψ)
    {M : FLModule.{u, u} (@WittMod p ⟨hp.out⟩ k _ 1) (@WittMod.frob p ⟨hp.out⟩ k _ _ 1) p}
    (hM_fl : IsFiniteLength (@WittMod p ⟨hp.out⟩ k _ 1) M.Carrier)
    (W : AddSubgroup (TcrisHom M (AcrisModUnramTarget (p := p) ι 1 ψ hfix)))
    (hW : ∀ (g : Γ) (t : TcrisHom M (AcrisModUnramTarget (p := p) ι 1 ψ hfix)),
      t ∈ W → TcrisHom.galAction M (AcrisModUnramTarget (p := p) ι 1 ψ hfix) g t ∈ W) :
    let P := AcrisModUnramTarget (p := p) ι 1 ψ hfix
    ∃ K : FLModule.StrictSubmodule M,
      (TcrisHom.map P K.mkQHom).range = W ∧
      Nonempty (TcrisHom K.quotientFL P ≃+ W) ∧
      Nonempty ((TcrisHom M P ⧸ W) ≃+ TcrisHom K.toFLModule P) := by
  have : Fact p.Prime := ⟨hp.out⟩
  intro P
  let e : WittMod p k 1 ≃+* k := WittMod.equivModOne p hperf
  have he_frob : ∀ r : WittMod p k 1, e (WittMod.frob p k 1 r) = frobenius k p (e r) :=
    WittMod.equivModOne_frob p hperf
  have he_symm_frob : ∀ r : k, e.symm (frobenius k p r) = WittMod.frob p k 1 (e.symm r) :=
    WittMod.equivModOne_symm_frob (p := p) k hperf
  have hfrobW : Function.Surjective (WittMod.frob p k 1) :=
    WittMod.frob_one_surjective (p := p) k hperf
  let Mk : FLModule.{u, u} k (frobenius k p) p :=
    M.restrictScalars e.symm.toRingHom he_symm_frob hfrobW
  have hMfin : Finite M.Carrier := finite_of_isFiniteLength_wittModOne hperf hM_fl
  have hMk_fl : IsFiniteLength k Mk.Carrier :=
    @isFiniteLength_of_finite_carrier k _ Mk.Carrier _ _ (inferInstanceAs (Finite M.Carrier))
  let eM := FLModule.restrictScalars_symm_iso (p := p) e he_frob he_symm_frob hfrobW hperf M
  -- Transport `W` to the module obtained from `Mk`, where the strict-image theorem applies.
  let W' : AddSubgroup (TcrisHom (Mk.restrictScalars e.toRingHom he_frob hperf) P) :=
    W.map (TcrisHom.map P eM.inv)
  have hW' : ∀ (g : Γ) (t : TcrisHom (Mk.restrictScalars e.toRingHom he_frob hperf) P),
      t ∈ W' → TcrisHom.galAction _ P g t ∈ W' := by
    rintro g _ ⟨w, hw, rfl⟩
    exact ⟨TcrisHom.galAction M P g w, hW g w hw, by ext x; rfl⟩
  obtain ⟨K', hK', -⟩ :=
    TcrisHom.subquotient_closure_finite (p := p) hp5 ι ψ hfix hψ_K0 Mk hMk_fl W' hW'
  -- The double-annihilator property transports back along the isomorphism.
  have hDA : ∀ t : TcrisHom M P,
      (∀ x : M.Carrier, (∀ w ∈ W, w.toLinearMap x = 0) → t.toLinearMap x = 0) → t ∈ W := by
    intro t ht
    obtain ⟨w, hw, hwt⟩ := TcrisHom.mem_of_vanishing_on_commonKernel_of_range_eq P K' W' hK'
      (TcrisHom.map P eM.inv t) (by
        intro x hx
        change t.toLinearMap (eM.inv.toLinearMap x) = 0
        apply ht
        intro w hw
        exact hx (TcrisHom.map P eM.inv w) ⟨w, hw, rfl⟩)
    have hwt' : w = t := by
      ext y
      have h1 := congrArg
        (fun f : TcrisHom (Mk.restrictScalars e.toRingHom he_frob hperf) P =>
          f.toLinearMap (eM.hom.toLinearMap y)) hwt
      have h2 : eM.inv.toLinearMap (eM.hom.toLinearMap y) = y :=
        congrArg (fun f : FLModule.Hom M M => f.toLinearMap y) eM.inv_hom
      change w.toLinearMap (eM.inv.toLinearMap (eM.hom.toLinearMap y)) =
        t.toLinearMap (eM.inv.toLinearMap (eM.hom.toLinearMap y)) at h1
      rwa [h2] at h1
    exact hwt' ▸ hw
  obtain ⟨K, hK⟩ :=
    TcrisHom.exists_strictSubmodule_range_eq_of_doubleAnnihilator hperf le_rfl P hM_fl W hDA
  have hQ_fl : IsFiniteLength (WittMod p k 1) K.quotientFL.Carrier :=
    isFiniteLength_quotient hM_fl K.carrier
  have hsurj := TcrisHom.map_surjective_unram_unconditional hperf ι ψ hfix hQ_fl K.strictShortExact
  have heq := TcrisHom.subquotient_equivs_of_realizes P K W hK hsurj
  exact ⟨K, hK, ⟨heq.1⟩, ⟨heq.2⟩⟩

/-! ## Exponent-one cup vanishing -/

section CupVanishing

attribute [local instance] coeffQuotAlgebraZMod

/-- Faithfulness and fullness of the unramified realization at truncation level `m = 1` for
modules that are finite over `WittMod p k m`, with no dévissage hypothesis. -/
theorem TcrisHom.unram_full_faithful_of_level_eq_one_finite
    {Γ : Type} [Group Γ] [OverGp Γ p]
    (hp5 : 5 ≤ p)
    {k : Type} [Field k] [CharP k p] [Fintype k]
    (hperf : Function.Surjective (frobenius k p))
    (ι : k →+* OFlat (p := p))
    (hfix : ∀ (g : Γ) (a : k), toGp g • ι a = ι a)
    (hψ_K0 : ∀ g : Gp p, (∀ a : k, g • ι a = ι a) → g ∈ Set.range (toGp : Γ → Gp p))
    {m : ℕ} (hm1 : m = 1)
    {M N : FLModule.{0, 0} (@WittMod p ⟨hp.out⟩ k _ m) (@WittMod.frob p ⟨hp.out⟩ k _ _ m) p}
    (hM : Module.Finite (@WittMod p ⟨hp.out⟩ k _ m) M.Carrier)
    (hN : Module.Finite (@WittMod p ⟨hp.out⟩ k _ m) N.Carrier) :
    Function.Injective (TcrisHom.map (AcrisModUnramTarget (p := p) ι m toGp hfix) (M := M) (N := N)) ∧
    (∀ α : TcrisHom N (AcrisModUnramTarget (p := p) ι m toGp hfix) →+
        TcrisHom M (AcrisModUnramTarget (p := p) ι m toGp hfix),
      (∀ (g : Γ) (t), α (TcrisHom.galAction _ _ g t) = TcrisHom.galAction _ _ g (α t)) →
      ∃ u : FLModule.Hom M N, TcrisHom.map (AcrisModUnramTarget (p := p) ι m toGp hfix) u = α) := by
  subst hm1
  have : Fact p.Prime := ⟨hp.out⟩
  have hWfin : Finite (WittMod p k 1) :=
    Finite.of_equiv k (WittMod.equivModOne p hperf).symm.toEquiv
  have hMfin : Finite M.Carrier := Module.finite_of_finite (WittMod p k 1)
  have hNfin : Finite N.Carrier := Module.finite_of_finite (WittMod p k 1)
  have hM_fl : IsFiniteLength (WittMod p k 1) M.Carrier :=
    isFiniteLength_of_finite_carrier (WittMod p k 1) M.Carrier
  have hN_fl : IsFiniteLength (WittMod p k 1) N.Carrier :=
    isFiniteLength_of_finite_carrier (WittMod p k 1) N.Carrier
  have h := TcrisHom.unram_full_faithful_and_ext1Injective_wittModOne_finite (p := p) hp5 hperf ι
    (toGp : Γ →* Gp p) hfix hψ_K0 hM_fl hN_fl
  exact ⟨h.1, h.2.1⟩

/-- **Exponent-one unramified cup vanishing over a finite field.** For `p ≥ 5`, a finite residue
field `k` and a pairing of exponent one, the cup product of two cocycles is a coboundary as soon
as the two twisted extensions are realized by Fontaine–Laffaille modules. No dévissage hypothesis
is made on the realizing modules. -/
theorem isCupCoboundary_unconditional_unram_exponent_one
    (hp5 : 5 ≤ p)
    {Γ : Type} [Group Γ] [OverGp Γ p] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    (hcont_toGp : Continuous (toGp : Γ → Gp p))
    {O' : CoeffRing p} {Y L : GalLattice O' Γ}
    (P_pair : Pairing Y L) (hm1 : P_pair.exponent = 1)
    {y : Γ → Y.Carrier} {x : Γ → L.Carrier}
    (hy_cocycle : ∀ g h : Γ, y (g * h) = y g + Y.ρ g (y h))
    (hx_cocycle : ∀ g h : Γ, x (g * h) = x g + L.ρ g (x h))
    (hdiag_cont : Continuous (fun g : Γ => zmodPowToUnits P_pair.exponent (P_pair.modPairing (y g) (x g))))
    {k : Type} [Field k] [CharP k p] [Fintype k] (hperf : Function.Surjective (frobenius k p))
    (ι : k →+* OFlat (p := p))
    (hfix : ∀ (g : Γ) (a : k), toGp g • ι a = ι a)
    (hψ_K0 : ∀ g : Gp p, (∀ a : k, g • ι a = ι a) → g ∈ Set.range (toGp : Γ → Gp p))
    (χ_tw : Γ →* (O' : Type)ˣ)
    (RY : RealizedTwistedExtensionY.{0} (p := p) Y P_pair.exponent y k hperf ι hfix χ_tw)
    (RX : RealizedTwistedExtensionXDual.{0} (p := p) L P_pair.exponent x k hperf ι hfix χ_tw) :
    P_pair.IsCupCoboundary y x := by
  have : Fact p.Prime := ⟨hp.out⟩
  have hFF := TcrisHom.unram_full_faithful_of_level_eq_one_finite (p := p) hp5 hperf ι hfix hψ_K0
    hm1 RX.hfinL RY.hfinB
  exact isCupCoboundary_unconditional_of_flRealizedExtensions hcont_toGp P_pair
    hy_cocycle hx_cocycle hdiag_cont hperf ι hfix χ_tw RY RX hFF.1 hFF.2

end CupVanishing

end New.Congruences.FontaineLaffaille
