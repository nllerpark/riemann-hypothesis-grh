-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
/-
Adapted material and project-specific additions.
Upstream proof: Levent Alpöge. Readable edition: Copyright 2026 Anthropic, PBC.
Modifications and original contributions: Copyright (c) 2026 Park Junhu.
SPDX-License-Identifier: Apache-2.0
Source details and retained third-party credits: FILE_PROVENANCE_MANIFEST.tsv and ATTRIBUTION.md.
-/
import OrbitalMasses.Arithmetic.SieveFloor
import OrbitalMasses.Nonvanishing.ZetaEndpoints
import OrbitalMasses.Determinants.Selection

noncomputable section
namespace New.Filling
open Finset Floors MeasureTheory ENNReal PlaceData IntegralPlace.IsLargeLatticeData

/-- Absolute mass of the integral group and relative mass of a simultaneous
fixer. The two prices are in the original semilocal Haar measure. -/
def OrbitalPrices {E : Type} {𝔰 : Shape} [Field E] [CMType E] [WeilData E]
    (S : Filling E 𝔰) [S.IsAdmissible] : Prop :=
  ∀ {T : Finset (FinPlace E)} [T.StarStable] {P : IntegralPlace (LocProd T)}
    {F : PlaceData (Fin (𝔰.k - (6*𝔰.ϱ+13))) (S.latticeMiddle (LocProd T)) (𝔰.ϱ+1+2*𝔰.ϱ+5)},
    S.IsFillingData T F → ∀ (J : Finset (S.chosenPlaces 0)) (d : ∀ w, S.FrameVector w),
    Fact (↑S.ideleM⁻¹ ∈ integralOff T) →
    let K := unitaryLevel P.integers 1 (S.latticeMiddle (LocProd T)).splitGram
    ∃ Z : F.IntermediateGroup,
      (∀ u : S.latticeStabilizer, S.reduction u ∈ S.fixer J d → S.toPlaces T u ∈ Z.val) ∧
      F.massIntegral Z * F.groupMeasure K * .ofReal (S.b^(6*𝔰.k))^#J * (4:ℝ≥0∞)^#J ≤
        F.massIntegral K * F.groupMeasure Z ∧
      F.massIntegral K ≤ F.groupMeasure K * F.groupMeasure F.congruenceSubgroup * .ofReal (1+S.b⁻¹^6)

theorem system_of_orbitalPrices {E : Type} {𝔰 : Shape} [Field E] [CMType E] [WeilData E]
    {S : Filling E 𝔰} [S.IsAdmissible] (prices : S.OrbitalPrices)
    {T : Finset (FinPlace E)} [T.StarStable] {P : IntegralPlace (LocProd T)}
    {F : PlaceData (Fin (𝔰.k - (6*𝔰.ϱ+13))) (S.latticeMiddle (LocProd T)) (𝔰.ϱ+1+2*𝔰.ϱ+5)}
    (hF : S.IsFillingData T F) (J : Finset (S.chosenPlaces 0)) (d : ∀ w, S.FrameVector w)
    [hT : Fact (↑S.ideleM⁻¹ ∈ integralOff T)] :
    ∃ Z : F.IntermediateGroup,
      (∀ u : S.latticeStabilizer, S.reduction u ∈ S.fixer J d → S.toPlaces T u ∈ Z.val) ∧
      SieveSystem unitOrOne (fun u : (LocProd T)ˣ ↦ ratToPlaces T S.M⁻¹ * ↑u⁻¹) 𝔰.ϱ
        (fun j p q ↦ (if j ≤ 𝔰.ϱ then F.floorForm j p q Z.besselVector 1
          else F.lastEntryDensity (S.piNAt T) Z p q) / Z.massRatio.toReal)
        (S.charOnPlaces T) ((1+S.b⁻¹^6)/(S.b^(6*𝔰.k))^#J)
        (finHeadWeight (𝔰.n^6)) (S.frequencyDecay T) := by
  obtain ⟨Z,hm,hr,ha⟩ := prices hF J d hT
  exact hF.sieveSystem_of_orbital_prices J d Z hm hr ha

end New.Filling

namespace TrackA35.Transport
open Lean Meta Elab Command

/-- Insert the local price immediately after the data arguments of each
original call. The kernel checks the resulting proof at its old conclusion. -/
private def transport (mapping : NameMap (Name × Nat)) (old fresh : Name) (data : Bool) : MetaM Unit := do
  let src ← getConstInfo old
  let some original := src.value? (allowOpaque := true) | throwError "Missing proof of {old}"
  let count : Nat := if data then 2 else 7
  forallBoundedTelescope src.type (some count) (whnfType := true) fun xs result => do
    let some datum ← xs.findSomeM? (fun x => do
      let t ← inferType x
      return if t.getAppFn.constName? == some (if data then `New.Data else `New.Filling) then some x else none)
      | throwError "Missing arithmetic data in {old}"
    let filling ← if data then mkAppM `New.Data.filling #[datum] else pure datum
    let adm ← if data then mkAppM `TrackA34.Repriced.New.Data.instIsAdmissibleEFilling #[datum] else do
      let some instanceArg ← xs.findSomeM? (fun x => do
        return if (← inferType x).getAppFn.constName? == some `New.Filling.IsAdmissible then some x else none)
        | throwError "Missing admissibility instance at {old}"
      pure instanceArg
    let priceType := mkApp (← mkAppM `New.Filling.OrbitalPrices #[filling]) adm
    withLocalDeclD `prices priceType fun prices => do
      let body ← Core.transform (original.beta xs) (post := fun e => do
        let .const n us := e.getAppFn | return .done e
        let some (target, pos) := mapping.find? n | return .done e
        let args := e.getAppArgs
        if args.size < pos then return .done e
        return .done (mkAppN (mkApp (mkAppN (.const target us) args[:pos]) prices) args[pos:]))
      let ty ← mkForallFVars (xs.push prices) result
      let value ← mkLambdaFVars (xs.push prices) body
      addDecl (.thmDecl {name := fresh, levelParams := src.levelParams, type := ty, value, all := [fresh]})

elab "transport_a35_orbital_prices" : command => liftTermElabM do
  let mut m : NameMap (Name × Nat) := {}
  m := m.insert `TrackA34.Repriced.New.Filling.IsFillingData.exists_intermediateGroup_sieveSystem
    (`New.Filling.system_of_orbitalPrices,7)
  let filling := [`New.Filling.sum_norm_sum_cosetAmplitude_sq_le, `New.Filling.linkSecondMoment_jointMinorWitness_le,
    `New.Filling.secondMoment_fixer_jointMinorWitness_le, `New.Filling.flagMass_uniform_bound,
    `New.Filling.partial_stabilizer_price, `New.Filling.simultaneous_minor_mass, `New.Filling.failure_mass_tensor]
  let tail := [`New.Data.commonMinor_failure_tensor, `New.Filling.sum_norm_sum_cosetAmplitude_sq_sixth,
    `New.Filling.linkSecondMoment_jointMinorWitness_sixth, `New.Filling.regular_fixer_sixth,
    `New.Data.raw_second_sixth, `TrackA34.rawSixth, `TrackA34.rawFive]
  for name in filling ++ tail do
    let data := !(`New.Filling).isPrefixOf name
    let old := `TrackA34.Repriced ++ name
    let fresh := `TrackA35.Orbital ++ name
    transport m old fresh data
    m := m.insert old (fresh,if data then 2 else 7)
end TrackA35.Transport

transport_a35_orbital_prices

namespace TrackA35
open New
/-- Only fillings of actual original data are quantified at the endpoints. -/
def ActualOrbitalPrices : Prop :=
  ∀ (P : Parameters) (D : Data P), @Filling.OrbitalPrices _ _ _ _ _ D.filling
    (TrackA34.Repriced.New.Data.instIsAdmissibleEFilling D)

theorem nonvanishing_of_orbital_prices (localMass : ActualOrbitalPrices) (density : TrackA34.FixedDensity) :
    DirichletLNonvanishingRightOfHalf := by
  apply TrackA34.Repriced.TrackA31.grh_of_raw_separatingPortfolios
  · exact fun P D ↦ TrackA35.Orbital.TrackA34.rawFive P D (localMass P D)
  intro q inst hq β ρ hβ hρ _
  obtain ⟨σ,hσ,hs⟩ := exists_between (lt_min hβ (by norm_num : (1/2:ℝ)<1))
  obtain ⟨θ,h₀,h₁,hcount⟩ := density q hq σ |ρ.im| hσ (lt_min_iff.mp hs).2 (abs_nonneg _)
  exact TrackA34.portfolio_of_sublinear_discard hq (lt_min_iff.mp hs).1.le hρ le_rfl h₀ h₁ hcount

theorem rh_of_orbital_prices (h : ActualOrbitalPrices) (d : TrackA34.FixedDensity) : RiemannHypothesis :=
  New.zeta_zeros_on_line (nonvanishing_of_orbital_prices h d)

theorem zeta_zeros_of_orbital_prices (h : ActualOrbitalPrices) (d : TrackA34.FixedDensity) :
    RiemannZetaZerosOnLine := rh_of_orbital_prices h d

theorem dirichlet_zeros_of_orbital_prices (h : ActualOrbitalPrices) (d : TrackA34.FixedDensity) :
    DirichletLZerosOnLine := New.zeros_on_line (nonvanishing_of_orbital_prices h d)

theorem primitive_zeros_of_orbital_prices (h : ActualOrbitalPrices) (d : TrackA34.FixedDensity) :
    PrimitiveDirichletLZerosOnLine := fun N _ χ _ ↦ dirichlet_zeros_of_orbital_prices h d N χ

end TrackA35
