/-
Copyright (c) 2026 Park Junhu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Park Junhu
-/
import New.Congruences.FontaineLaffaille.FLPullback
import New.Congruences.FontaineLaffaille.TcrisExactness
import New.Congruences.FontaineLaffaille.YonedaVanishing
import New.Congruences.FontaineLaffaille.AcrisSaturation

/-!
# Crystalline Cup-Product Bridge (`CrystallineCupBridge`)

This module combines the Fontaine–Laffaille modules (`FLPullback`, `ThreeStepExtension`,
`TcrisExactness`, `YonedaVanishing`, `AcrisSaturation`) into a bridge from
Fontaine–Laffaille realizations of mod-`p^m` extensions to Galois cup-product vanishing
`P.IsCupCoboundary y x`:

1. **General `TcrisHom` linear/representation wrappers** (`TcrisHom.rep`, `TcrisHom.mapLinear`,
   `FLPeriodTarget.compGroupHom`, `AcrisModPeriodTarget.overGp`): functorial `R`-linear
   Galois representations for any `FLPeriodTarget R (RingHom.id R) p G`.
2. **Compatible three-step pullback tower** (`ThreeStepFLPullbackTower`,
   `exists_threeStepFLPullbackTower`): `exists_threeStepFL_of_pullback` together with the
   three commuting squares (`comm_ι`, `comm_π`, `comm_mid`) of the 3-step `FLModule` diagram.
3. **Exact contravariant 3-step Galois realization** (`TcrisHom.ThreeStepExactSequence`,
   `TcrisHom.threeStepGalExtension_of_fl`): applies `TcrisHom.shortExact_of_devissage`
   (contravariant `T_cris^*`) to a 3-step `FLModule` tower `W` whenever `P.FundExactSurj`
   holds and `C`, `E₂` admit rank-1 dévissage.
4. **Yoneda-to-cup bridge** (`FLPullbackRealization`,
   `threeStepGalExtension_of_flPullbackRealization`,
   `isCupCoboundary_of_flPullbackRealization`,
   `isCupCoboundary_of_acrisModRealization`): constructs `YonedaVanishing.ThreeStepGalExtension`
   from a Fontaine–Laffaille realization of the two mod-`p^m` extensions and deduces
   `P.IsCupCoboundary y x` via `isCupCoboundary_of_threeStepGalExtension`.
-/

noncomputable section

namespace New.Congruences.FontaineLaffaille

open New New.Period New.Lift Submodule

/-! ### Section 1: `TcrisHom` Representation, `R`-Linear Maps, and Group Pullback -/

section PeriodTargetFunctor

/-- Torsion crystalline period target `A_cris / p^n` with `Γ`-action induced via
`toGp : Γ →* Gp p`. -/
def AcrisModPeriodTarget.overGp {p : ℕ} [ThePrime p] {Γ : Type} [Group Γ] [OverGp Γ p]
    (n : ℕ) : FLPeriodTarget ℤ_[p] (RingHom.id ℤ_[p]) p Γ :=
  (AcrisModPeriodTarget (p := p) n).compGroupHom toGp

end PeriodTargetFunctor

/-! ### Section 2: Compatible 3-Step Pullback Tower in `FLModule` -/

section PullbackTower

/-- A 3-step Fontaine–Laffaille module `W` fitting into strict short exact sequences
`0 → E₁ ×_B Y → W → C → 0` and `0 → A → W → E₂ → 0` compatibly with
`0 → A → E₁ ×_B Y → Y → 0` and `0 → Y → E₂ → C → 0`. -/
structure ThreeStepFLPullbackTower.{u, v} {R : Type u} [CommRing R] {σ : R →+* R} {p : ℕ}
    {A E₁ B Y E₂ C : FLModule.{u, v} R σ p}
    (S₁ : FLModule.StrictShortExact A E₁ B)
    (ψ : FLModule.Hom Y B)
    (S₂ : FLModule.StrictShortExact Y E₂ C) where
  W : FLModule.{u, v} R σ p
  seqLeft : FLModule.StrictShortExact (FLModule.pullback S₁ ψ) W C
  seqRight : FLModule.StrictShortExact A W E₂
  comm_ι : FLModule.Hom.comp seqLeft.ι (FLModule.pullback_strictShortExact S₁ ψ).ι = seqRight.ι
  comm_π : FLModule.Hom.comp S₂.π seqRight.π = seqLeft.π
  comm_mid : FLModule.Hom.comp seqRight.π seqLeft.ι =
    FLModule.Hom.comp S₂.ι (FLModule.pullback_strictShortExact S₁ ψ).π

/-- A form of `exists_threeStepFL_of_pullback` that produces a `ThreeStepFLPullbackTower`,
including all three commuting squares of the 3-step diagram. -/
theorem exists_threeStepFLPullbackTower.{u, v}
    {R : Type u} [CommRing R] {σ : R →+* R} {p : ℕ}
    {A E₁ B Y E₂ C : FLModule.{u, v} R σ p}
    (S₁ : FLModule.StrictShortExact A E₁ B)
    (ψ : FLModule.Hom Y B)
    (S₂ : FLModule.StrictShortExact Y E₂ C)
    (hprojY : ∀ i : ℕ, i < p - 1 → Module.Projective R (Y.gr i))
    (hprojC : ∀ i : ℕ, i < p - 1 → Module.Projective R (C.gr i)) :
    Nonempty (ThreeStepFLPullbackTower S₁ ψ S₂) := by
  let S₁' := FLModule.pullback_strictShortExact S₁ ψ
  let π₁' : FilteredModule.StrictSurj (FLModule.pullback S₁ ψ).toFilteredModule Y.toFilteredModule :=
    { toLinearMap := S₁'.π.toLinearMap
      map_fil := S₁'.π.map_fil
      strict_surj := S₁'.strict_π }
  let π₂ : FilteredModule.StrictSurj E₂.toFilteredModule C.toFilteredModule :=
    { toLinearMap := S₂.π.toLinearMap
      map_fil := S₂.π.map_fil
      strict_surj := S₂.strict_π }
  obtain ⟨s₁, hs₁_sec, hs₁_fil⟩ := exists_filtered_section_of_projective_gr π₁' hprojY
  obtain ⟨s₂, hs₂_sec, hs₂_fil⟩ := exists_filtered_section_of_projective_gr π₂ hprojC
  let e₁ := SplitExtensionData.ofFilteredSection S₁' s₁ hs₁_sec hs₁_fil
  let e₂ := SplitExtensionData.ofFilteredSection S₂ s₂ hs₂_sec hs₂_fil
  let iso₁ := twoStepFL_iso_ofFilteredSection S₁' s₁ hs₁_sec hs₁_fil
  let iso₂ := twoStepFL_iso_ofFilteredSection S₂ s₂ hs₂_sec hs₂_fil
  let iso₁Symm : FLModule.Iso (FLModule.pullback S₁ ψ) (twoStepFL e₁) :=
    ⟨iso₁.inv, iso₁.hom, iso₁.inv_hom, iso₁.hom_inv⟩
  have hS₁'_π_ι : ∀ a : A.Carrier, S₁'.π.toLinearMap (S₁'.ι.toLinearMap a) = 0 := fun a =>
    LinearMap.mem_ker.mp (S₁'.exact ▸ ⟨a, rfl⟩)
  have hS₂_π_ι : ∀ y : Y.Carrier, S₂.π.toLinearMap (S₂.ι.toLinearMap y) = 0 := fun y =>
    LinearMap.mem_ker.mp (S₂.exact ▸ ⟨y, rfl⟩)
  have hs₁_apply : ∀ y : Y.Carrier, S₁'.π.toLinearMap (s₁ y) = y := fun y =>
    congrArg (fun f : Y.Carrier →ₗ[R] Y.Carrier => f y) hs₁_sec
  have hs₂_apply : ∀ c : C.Carrier, S₂.π.toLinearMap (s₂ c) = c := fun c =>
    congrArg (fun f : C.Carrier →ₗ[R] C.Carrier => f c) hs₂_sec
  have hiso₁_inv_ι : ∀ a : A.Carrier, iso₁.inv.toLinearMap (S₁'.ι.toLinearMap a) = (a, 0) := by
    intro a
    apply iso₁.hom_bijective.1
    have h1 := congrArg (fun f : FLModule.Hom (FLModule.pullback S₁ ψ) (FLModule.pullback S₁ ψ) =>
      f.toLinearMap (S₁'.ι.toLinearMap a)) iso₁.hom_inv
    change iso₁.hom.toLinearMap (iso₁.inv.toLinearMap (S₁'.ι.toLinearMap a)) =
      S₁'.ι.toLinearMap a at h1
    rw [h1]
    change S₁'.ι.toLinearMap a = S₁'.ι.toLinearMap a + s₁ 0
    rw [map_zero, add_zero]
  have hiso₁_inv_snd : ∀ z : (FLModule.pullback S₁ ψ).Carrier,
      (iso₁.inv.toLinearMap z).2 = S₁'.π.toLinearMap z := by
    intro z
    have h1 := congrArg (fun f : FLModule.Hom (FLModule.pullback S₁ ψ) (FLModule.pullback S₁ ψ) =>
      f.toLinearMap z) iso₁.hom_inv
    change S₁'.ι.toLinearMap (iso₁.inv.toLinearMap z).1 + s₁ (iso₁.inv.toLinearMap z).2 = z at h1
    have h2 := congrArg S₁'.π.toLinearMap h1
    rw [map_add, hS₁'_π_ι, zero_add, hs₁_apply] at h2
    exact h2
  refine ⟨{
    W := threeStepFL e₁ e₂
    seqLeft := (threeStep_lift_left e₁ e₂).compIsoLeft iso₁Symm
    seqRight := (threeStep_quot_right e₁ e₂).compIsoRight iso₂
    comm_ι := FLModule.Hom.ext fun a => by
      change ((iso₁.inv.toLinearMap (S₁'.ι.toLinearMap a)).1,
              (iso₁.inv.toLinearMap (S₁'.ι.toLinearMap a)).2, (0 : C.Carrier)) = (a, 0, 0)
      rw [hiso₁_inv_ι a]
    comm_π := FLModule.Hom.ext fun x => by
      change S₂.π.toLinearMap (S₂.ι.toLinearMap x.2.1 + s₂ x.2.2) = x.2.2
      rw [map_add, hS₂_π_ι, zero_add, hs₂_apply]
    comm_mid := FLModule.Hom.ext fun z => by
      change S₂.ι.toLinearMap (iso₁.inv.toLinearMap z).2 + s₂ 0 = S₂.ι.toLinearMap (S₁'.π.toLinearMap z)
      rw [map_zero, add_zero, hiso₁_inv_snd z]
  }⟩

end PullbackTower

/-! ### Section 3: Exact Contravariant 3-Step Galois Realization (`T_cris^*`) -/

section TcrisThreeStep

/-- The exact contravariant 3-step Galois-equivariant sequence obtained by applying
`T_cris^* = TcrisHom · P` to a 3-step `FLModule` tower `W` with strict short exact sequences
`0 → E₁ ×_B Y → W → C → 0` and `0 → A → W → E₂ → 0`:

* `0 → TcrisHom C P → TcrisHom W P → TcrisHom (E₁ ×_B Y) P → 0`
* `0 → TcrisHom E₂ P → TcrisHom W P → TcrisHom A P → 0` -/
structure TcrisHom.ThreeStepExactSequence
    {R : Type*} [CommRing R] {σ : R →+* R} {p : ℕ} {G : Type*} [Group G]
    (P : FLPeriodTarget R σ p G)
    {A E₁ B Y E₂ C W : FLModule R σ p}
    {S₁ : FLModule.StrictShortExact A E₁ B} {ψ : FLModule.Hom Y B}
    (S_L : FLModule.StrictShortExact (FLModule.pullback S₁ ψ) W C)
    (S_R : FLModule.StrictShortExact A W E₂) : Prop where
  left_inj : Function.Injective (TcrisHom.map P S_L.π)
  left_exact : Set.range (TcrisHom.map P S_L.π) =
    {f : TcrisHom W P | TcrisHom.map P S_L.ι f = 0}
  left_surj : Function.Surjective (TcrisHom.map P S_L.ι)
  left_π_equivariant : ∀ (g : G) (f : TcrisHom C P),
    TcrisHom.map P S_L.π (TcrisHom.galAction C P g f) =
      TcrisHom.galAction W P g (TcrisHom.map P S_L.π f)
  left_ι_equivariant : ∀ (g : G) (f : TcrisHom W P),
    TcrisHom.map P S_L.ι (TcrisHom.galAction W P g f) =
      TcrisHom.galAction (FLModule.pullback S₁ ψ) P g (TcrisHom.map P S_L.ι f)
  right_inj : Function.Injective (TcrisHom.map P S_R.π)
  right_exact : Set.range (TcrisHom.map P S_R.π) =
    {f : TcrisHom W P | TcrisHom.map P S_R.ι f = 0}
  right_surj : Function.Surjective (TcrisHom.map P S_R.ι)
  right_π_equivariant : ∀ (g : G) (f : TcrisHom E₂ P),
    TcrisHom.map P S_R.π (TcrisHom.galAction E₂ P g f) =
      TcrisHom.galAction W P g (TcrisHom.map P S_R.π f)
  right_ι_equivariant : ∀ (g : G) (f : TcrisHom W P),
    TcrisHom.map P S_R.ι (TcrisHom.galAction W P g f) =
      TcrisHom.galAction A P g (TcrisHom.map P S_R.ι f)

/-- **`T_cris^*` applied to a 3-step `FLModule` tower:**
Given a crystalline period target `P` satisfying `P.FundExactSurj`, and a 3-step `FLModule`
tower `W` from `exists_threeStepFL_of_pullback` (with `StrictShortExact (FLModule.pullback S₁ ψ) W C`
and `StrictShortExact A W E₂` where `C` and `E₂` admit rank-1 dévissage), contravariant
`T_cris^*` yields two short exact, Galois-equivariant sequences of representations:
`0 → TcrisHom C P → TcrisHom W P → TcrisHom (E₁ ×_B Y) P → 0` and
`0 → TcrisHom E₂ P → TcrisHom W P → TcrisHom A P → 0`. -/
theorem TcrisHom.threeStepGalExtension_of_fl.{u, v, w}
    {R : Type u} [CommRing R] {σ : R →+* R} {p : ℕ} {G : Type w} [Group G]
    (P : FLPeriodTarget R σ p G) (hP : P.FundExactSurj)
    {A E₁ B Y E₂ C W : FLModule.{u, v} R σ p}
    {S₁ : FLModule.StrictShortExact A E₁ B} {ψ : FLModule.Hom Y B}
    (S_L : FLModule.StrictShortExact (FLModule.pullback S₁ ψ) W C)
    (S_R : FLModule.StrictShortExact A W E₂)
    (hC : FLModule.HasRankOneDevissage C)
    (hE₂ : FLModule.HasRankOneDevissage E₂) :
    TcrisHom.ThreeStepExactSequence P S_L S_R := by
  obtain ⟨hL_inj, hL_exact, hL_surj⟩ := TcrisHom.shortExact_of_devissage P hP S_L hC
  obtain ⟨hR_inj, hR_exact, hR_surj⟩ := TcrisHom.shortExact_of_devissage P hP S_R hE₂
  exact
    { left_inj := hL_inj
      left_exact := hL_exact
      left_surj := hL_surj
      left_π_equivariant := fun g f => TcrisHom.map_galAction P S_L.π g f
      left_ι_equivariant := fun g f => TcrisHom.map_galAction P S_L.ι g f
      right_inj := hR_inj
      right_exact := hR_exact
      right_surj := hR_surj
      right_π_equivariant := fun g f => TcrisHom.map_galAction P S_R.π g f
      right_ι_equivariant := fun g f => TcrisHom.map_galAction P S_R.ι g f }

end TcrisThreeStep

/-! ### Section 4: Bridge to `YonedaVanishing` and `IsCupCoboundary` -/

section CupBridge

variable {p : ℕ} [ThePrime p] {Γ : Type} [Group Γ] [OverGp Γ p] [TopologicalSpace Γ]
  {O : CoeffRing p}

/-- A Fontaine–Laffaille pullback realization of two mod-`p^m` Galois extensions
corresponding to 1-cocycles `y : Γ → Y` and `x : Γ → L` paired by `P_pair : Pairing Y L`.

Contravariant `T_cris^* = TcrisHom · P_cris` sends:
* `0 → Y_fl → E₂ → C → 0` to `0 → T(C) → T(E₂) → T(Y_fl) → 0`, realizing the pulled-back
  dual extension for `x` with `T(C) ≃ ℤ_p/p^m(1)`;
* `0 → A → E₁ ×_B Y_fl → Y_fl → 0` to `0 → T(Y_fl) → T(E₁ ×_B Y_fl) → T(A) → 0`, realizing
  the extension for `y`. -/
structure FLPullbackRealization.{v, w} {Y L : GalLattice O Γ} (P_pair : Pairing Y L)
    (y : Γ → Y.Carrier) (x : Γ → L.Carrier)
    (P_cris : FLPeriodTarget.{0, 0, w} ℤ_[p] (RingHom.id ℤ_[p]) p Γ) where
  A : FLModule.{0, v} ℤ_[p] (RingHom.id ℤ_[p]) p
  E₁ : FLModule.{0, v} ℤ_[p] (RingHom.id ℤ_[p]) p
  B : FLModule.{0, v} ℤ_[p] (RingHom.id ℤ_[p]) p
  Y_fl : FLModule.{0, v} ℤ_[p] (RingHom.id ℤ_[p]) p
  E₂ : FLModule.{0, v} ℤ_[p] (RingHom.id ℤ_[p]) p
  C : FLModule.{0, v} ℤ_[p] (RingHom.id ℤ_[p]) p
  S₁ : FLModule.StrictShortExact A E₁ B
  ψ : FLModule.Hom Y_fl B
  S₂ : FLModule.StrictShortExact Y_fl E₂ C
  hprojY : ∀ i : ℕ, i < p - 1 → Module.Projective ℤ_[p] (Y_fl.gr i)
  hprojC : ∀ i : ℕ, i < p - 1 → Module.Projective ℤ_[p] (C.gr i)
  hC_dev : FLModule.HasRankOneDevissage C
  /-- Identification `ℤ_p / p^m (1) ≃ T_cris^*(C)` as `ℤ_[p]`-linear `Γ`-modules. -/
  eC : QuotSpan ((p : ℤ_[p]) ^ P_pair.exponent) ≃ₗ[ℤ_[p]] TcrisHom C P_cris
  eC_equivariant : ∀ (g : Γ) (a : QuotSpan ((p : ℤ_[p]) ^ P_pair.exponent)),
    TcrisHom.rep C P_cris g (eC a) = eC ((cyclotomicGp (toGp g)).val • a)
  /-- Realization map `Y → T_cris^*(Y_fl)` and its `ℤ_[p]`-linear lift `sE₂ : Y → T_cris^*(E₂)`
  with cocycle `P_pair.modPairing (Y.ρ g b) (x g)`. -/
  qY : Y.Carrier →ₗ[ℤ_[p]] TcrisHom Y_fl P_cris
  sE₂ : Y.Carrier →ₗ[ℤ_[p]] TcrisHom E₂ P_cris
  sE₂_proj : ∀ b : Y.Carrier, TcrisHom.mapLinear P_cris S₂.ι (sE₂ b) = qY b
  sE₂_cocycle : ∀ (g : Γ) (b : Y.Carrier),
    TcrisHom.rep E₂ P_cris g (sE₂ b) - sE₂ (Y.ρ g b) =
      TcrisHom.mapLinear P_cris S₂.π (eC (P_pair.modPairing (Y.ρ g b) (x g)))
  /-- Lift `w₁ ∈ T_cris^*(E₁ ×_B Y_fl)` realizing the extension class of `y`. -/
  w₁ : TcrisHom (FLModule.pullback S₁ ψ) P_cris
  w₁_coboundary : ∀ g : Γ,
    TcrisHom.rep (FLModule.pullback S₁ ψ) P_cris g w₁ - w₁ =
      TcrisHom.mapLinear P_cris (FLModule.pullback_strictShortExact S₁ ψ).π (qY (y g))
  /-- Local constancy of `g ↦ sE₂ (y g)` in the discrete torsion module `T_cris^*(E₂)`. -/
  sE₂_y_locallyConstant : IsLocallyConstant (fun g : Γ => sE₂ (y g))

/-- **Bridge from `FLPullbackRealization` to `YonedaVanishing.ThreeStepGalExtension`:**
Builds the 3-step `FLModule` tower `W` via `exists_threeStepFLPullbackTower`, applies
contravariant `T_cris^*` exactness (`TcrisHom.shortExact_of_devissage`), and extracts a
`ThreeStepGalExtension P_pair y x`. -/
theorem exists_threeStepGalExtension_of_flPullbackRealization.{v, w}
    {Y L : GalLattice O Γ} (P_pair : Pairing Y L)
    {y : Γ → Y.Carrier} {x : Γ → L.Carrier}
    {P_cris : FLPeriodTarget.{0, 0, w} ℤ_[p] (RingHom.id ℤ_[p]) p Γ}
    (hP_cris : P_cris.FundExactSurj)
    (hloc_cris : ∀ (M : FLModule.{0, v} ℤ_[p] (RingHom.id ℤ_[p]) p) (f : TcrisHom M P_cris),
      IsLocallyConstant (fun g : Γ => TcrisHom.rep M P_cris g f))
    (R_fl : FLPullbackRealization.{v, w} P_pair y x P_cris) :
    Nonempty (ThreeStepGalExtension.{max v w} P_pair y x) := by
  obtain ⟨T⟩ := exists_threeStepFLPullbackTower R_fl.S₁ R_fl.ψ R_fl.S₂ R_fl.hprojY R_fl.hprojC
  obtain ⟨hL_inj, hL_exact, hL_surj⟩ :=
    TcrisHom.shortExact_of_devissage P_cris hP_cris T.seqLeft R_fl.hC_dev
  -- Lift `w₁ ∈ T_cris^*(E₁ ×_B Y_fl)` to `w₀ ∈ T_cris^*(W)` via surjectivity of `T_cris^*(S_L.ι)`.
  obtain ⟨w₀, hw₀⟩ := hL_surj R_fl.w₁
  let ιA : QuotSpan ((p : ℤ_[p]) ^ P_pair.exponent) →ₗ[ℤ_[p]] TcrisHom T.W P_cris :=
    (TcrisHom.mapLinear P_cris T.seqLeft.π).comp R_fl.eC.toLinearMap
  have hιA_inj : Function.Injective ιA := hL_inj.comp R_fl.eC.injective
  let sB : Y.Carrier →ₗ[ℤ_[p]] TcrisHom T.W P_cris :=
    (TcrisHom.mapLinear P_cris T.seqRight.π).comp R_fl.sE₂
  -- For each `g : Γ`, `ρW g w₀ - w₀ - sB (y g)` lies in `ker (T_cris^*(S_L.ι)) = range (T_cris^*(S_L.π))`.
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
    rw [LinearEquiv.apply_symm_apply]
    exact hu g
  have hc_loc : IsLocallyConstant c := by
    have hδ_loc : IsLocallyConstant (fun g : Γ => TcrisHom.rep T.W P_cris g w₀ - w₀ - sB (y g)) := by
      have h1 : IsLocallyConstant (fun g : Γ => TcrisHom.rep T.W P_cris g w₀) := hloc_cris T.W w₀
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
    ρW := TcrisHom.rep T.W P_cris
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
      rw [hc_eq g]
      abel
  }⟩

/-- **Fontaine–Laffaille Cup-Product Vanishing Bridge:**
Given 1-cocycles `y : Γ → Y` and `x : Γ → L` paired by `P_pair : Pairing Y L`, if their
mod-`p^m` extensions lie in the essential image of `T_cris^*` for a period target `P_cris`
satisfying `FundExactSurj` (with projective graded pieces and rank-1 dévissage on `C`), then
the Galois cup product vanishes: `P_pair.IsCupCoboundary y x`. -/
theorem isCupCoboundary_of_flPullbackRealization.{v, w}
    {Y L : GalLattice O Γ} (P_pair : Pairing Y L)
    {y : Γ → Y.Carrier} {x : Γ → L.Carrier}
    (hy_cocycle : ∀ g h : Γ, y (g * h) = y g + Y.ρ g (y h))
    (hx_cocycle : ∀ g h : Γ, x (g * h) = x g + L.ρ g (x h))
    (hdiag_cont : Continuous (fun g : Γ => zmodPowToUnits P_pair.exponent (P_pair.modPairing (y g) (x g))))
    {P_cris : FLPeriodTarget.{0, 0, w} ℤ_[p] (RingHom.id ℤ_[p]) p Γ}
    (hP_cris : P_cris.FundExactSurj)
    (hloc_cris : ∀ (M : FLModule.{0, v} ℤ_[p] (RingHom.id ℤ_[p]) p) (f : TcrisHom M P_cris),
      IsLocallyConstant (fun g : Γ => TcrisHom.rep M P_cris g f))
    (R_fl : FLPullbackRealization.{v, w} P_pair y x P_cris) :
    P_pair.IsCupCoboundary y x := by
  obtain ⟨ext⟩ := exists_threeStepGalExtension_of_flPullbackRealization
    P_pair hP_cris hloc_cris R_fl
  exact isCupCoboundary_of_threeStepGalExtension P_pair hy_cocycle hx_cocycle hdiag_cont ext

/-- Specialization of `isCupCoboundary_of_flPullbackRealization` to the torsion
crystalline period ring `A_cris / p^n` (`AcrisModPeriodTarget.overGp n` from `AcrisSaturation`). -/
theorem isCupCoboundary_of_acrisModRealization.{v}
    {Y L : GalLattice O Γ} (P_pair : Pairing Y L)
    {y : Γ → Y.Carrier} {x : Γ → L.Carrier}
    (hy_cocycle : ∀ g h : Γ, y (g * h) = y g + Y.ρ g (y h))
    (hx_cocycle : ∀ g h : Γ, x (g * h) = x g + L.ρ g (x h))
    (hdiag_cont : Continuous (fun g : Γ => zmodPowToUnits P_pair.exponent (P_pair.modPairing (y g) (x g))))
    (n : ℕ)
    (hFund : (AcrisModPeriodTarget (p := p) n).FundExactSurj)
    (hloc_cris : ∀ (M : FLModule.{0, v} ℤ_[p] (RingHom.id ℤ_[p]) p)
      (f : TcrisHom M (AcrisModPeriodTarget.overGp (p := p) (Γ := Γ) n)),
      IsLocallyConstant (fun g : Γ =>
        TcrisHom.rep M (AcrisModPeriodTarget.overGp (p := p) (Γ := Γ) n) g f))
    (R_fl : FLPullbackRealization.{v, 0} P_pair y x (AcrisModPeriodTarget.overGp (p := p) (Γ := Γ) n)) :
    P_pair.IsCupCoboundary y x :=
  isCupCoboundary_of_flPullbackRealization P_pair hy_cocycle hx_cocycle hdiag_cont
    (hFund.compGroupHom toGp) hloc_cris R_fl

end CupBridge

end New.Congruences.FontaineLaffaille
