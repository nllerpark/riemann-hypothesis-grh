-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
/-
Park Junhu adapted the construction of proof terms from inherited declarations.
Upstream proof: Levent Alpöge. Readable edition: Copyright 2026 Anthropic, PBC.
Modifications and original contributions: Copyright (c) 2026 Park Junhu.
SPDX-License-Identifier: Apache-2.0
Source details and retained third-party credits: FILE_PROVENANCE_MANIFEST.tsv and ATTRIBUTION.md.
-/
import OrbitalMasses.Nonvanishing.OrbitalEndpoints
import OrbitalMasses.Determinants.Terminal

noncomputable section
namespace TrackA35.Final
open Lean Meta Elab Command New New.Filling NumberField Finset

/-- The independent count pays seven of the eight tail-scale powers in the
inherited unweighted one-link allowance. The pointwise gain is still used. -/
theorem oneLink {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : Filling E 𝔰}
    [HasPrimitiveRoot5040 E] [S.IsAdmissible] {Ω : Set S.ResidueGL} {z : ℕ} (hz : z ≠ 0)
    (hm : ∀ s ∈ Ω, z ≤ S.meetNorm s) :
    S.linkSecondMoment {γ : S.G E | S.termDisc γ ≠ 0} Ω ≤ ENNReal.ofReal
      ((S.b^(2*Core.numInfPlaces E)/(z:ℝ))^𝔰.k*S.mainSecondMoment*S.unipotentCovolume^2) :=
  S.a32_linkSecondMoment_meet_source_allowance hz hm

/-- The covers-fixer test and full-group singleton bound have the original
interface. The terminal proof only needs the cover, compact model and inventories. -/
theorem covered {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : Filling E 𝔰}
    [HasPrimitiveRoot5040 E] [S.IsAdmissible] (J : Finset (S.chosenPlaces 0))
    (hj : S.CoversFixer #J) (d : ∀ w : S.chosenPlaces 0, S.FrameVector w)
    (hp : ∀ s : S.ResidueGL, S.secondMoment (S.amplitudeSum .full Set.univ) {s} ≤ 2*S.sourceDim) :
    S.secondMoment (S.amplitudeSum .full Set.univ) (S.fixer J d) ≤
      (1+4/S.b^4)*(S.fixerPrice⁻¹^#J*S.mainSecondMoment) :=
  terminal_covered_source (S:=S) J hj d hp

private def replay (old fresh : Name) (mapping : NameMap Name) : CoreM Unit := do
  let src ← getConstInfo old
  let .thmInfo thm := src | throwError "Expected a proof: {old}"
  let sub (e : Expr) := e.replace fun
    | .const n us => (mapping.find? n).map fun target => .const target us
    | _ => none
  let type := sub thm.type
  let value := sub thm.value
  if thm.value == value && type == thm.type then throwError "No arithmetic replacement at {old}"
  addDecl (.thmDecl {thm with name := fresh,type,value,all := [fresh]})

elab "rebuild_a35_final_endpoints" : command => liftTermElabM do
  let mut changed : NameMap Name := {}
  for (old,fresh) in [
    (`TrackA34.Repriced.New.Filling.linkSecondMoment_le_of_le_meetNorm, `TrackA35.Final.oneLink),
    (`TrackA34.Repriced.New.Filling.secondMoment_covered_fixer_le, `TrackA35.Final.covered)] do
    let before ← getConstInfo old
    let after ← getConstInfo fresh
    unless before.levelParams == after.levelParams && (← isDefEq before.type after.type) do
      throwError "Arithmetic interface mismatch: {old} versus {fresh}"
    changed := changed.insert old fresh
  for (old,fresh) in [
    (`TrackA34.Repriced.New.Filling.secondMoment_compl_pairedFrameFixer_tight, `TrackA35.Final.Rebuilt.TrackA34.Repriced.New.Filling.secondMoment_compl_pairedFrameFixer_tight),
    (`TrackA34.Repriced.New.Filling.HasAmplitudeBlocks.pairedFrame_column_energy_tight, `TrackA35.Final.Rebuilt.TrackA34.Repriced.New.Filling.HasAmplitudeBlocks.pairedFrame_column_energy_tight),
    (`TrackA34.Repriced.New.Data.scaledPoincare_identityGram_sharp, `TrackA35.Final.Rebuilt.TrackA34.Repriced.New.Data.scaledPoincare_identityGram_sharp),
    (`TrackA34.Repriced.New.Data.scaledPoincare_unprojectedNear_sharp, `TrackA35.Final.Rebuilt.TrackA34.Repriced.New.Data.scaledPoincare_unprojectedNear_sharp),
    (`TrackA34.Repriced.New.Filling.HasAmplitudeBlocks.localTrace_error_price, `TrackA35.Final.Rebuilt.TrackA34.Repriced.New.Filling.HasAmplitudeBlocks.localTrace_error_price),
    (`TrackA34.Repriced.New.Filling.HasAmplitudeBlocks.localProjector_energy_share, `TrackA35.Final.Rebuilt.TrackA34.Repriced.New.Filling.HasAmplitudeBlocks.localProjector_energy_share),
    (`TrackA34.Repriced.New.Filling.HasAmplitudeBlocks.localProjector_bad_share, `TrackA35.Final.Rebuilt.TrackA34.Repriced.New.Filling.HasAmplitudeBlocks.localProjector_bad_share),
    (`TrackA34.Repriced.New.Data.projectedSource_share_of_localTrace, `TrackA35.Final.Rebuilt.TrackA34.Repriced.New.Data.projectedSource_share_of_localTrace),
    (`TrackA34.Repriced.New.Data.projectedSource_half_count, `TrackA35.Final.Rebuilt.TrackA34.Repriced.New.Data.projectedSource_half_count),
    (`TrackA34.Repriced.New.Filling.secondMoment_compl_besselS_le, `TrackA35.Final.Rebuilt.TrackA34.Repriced.New.Filling.secondMoment_compl_besselS_le),
    (`TrackA34.Repriced.New.Filling.HasAmplitudeBlocks.sum_hilbertSchmidtNorm_sub_besselTranslate_sq_le, `TrackA35.Final.Rebuilt.TrackA34.Repriced.New.Filling.HasAmplitudeBlocks.sum_hilbertSchmidtNorm_sub_besselTranslate_sq_le),
    (`TrackA34.Repriced.New.Filling.HasAmplitudeBlocks.hilbertSchmidtNorm_sub_one_sq_le, `TrackA35.Final.Rebuilt.TrackA34.Repriced.New.Filling.HasAmplitudeBlocks.hilbertSchmidtNorm_sub_one_sq_le),
    (`TrackA34.Repriced.New.Filling.HasAmplitudeBlocks.hilbertSchmidtNorm_adjoint_comp_sq_le, `TrackA35.Final.Rebuilt.TrackA34.Repriced.New.Filling.HasAmplitudeBlocks.hilbertSchmidtNorm_adjoint_comp_sq_le),
    (`TrackA34.Repriced.New.Filling.flagMass_uniform_bound, `TrackA35.Final.Rebuilt.TrackA34.Repriced.New.Filling.flagMass_uniform_bound),
    (`TrackA34.Repriced.New.Filling.partial_stabilizer_price, `TrackA35.Final.Rebuilt.TrackA34.Repriced.New.Filling.partial_stabilizer_price),
    (`TrackA34.Repriced.New.Filling.simultaneous_minor_mass, `TrackA35.Final.Rebuilt.TrackA34.Repriced.New.Filling.simultaneous_minor_mass),
    (`TrackA34.Repriced.New.Filling.failure_mass_tensor, `TrackA35.Final.Rebuilt.TrackA34.Repriced.New.Filling.failure_mass_tensor),
    (`TrackA34.Repriced.New.Data.commonMinor_failure_tensor, `TrackA35.Final.Rebuilt.TrackA34.Repriced.New.Data.commonMinor_failure_tensor),
    (`TrackA34.Repriced.New.Data.raw_second_sixth, `TrackA35.Final.Rebuilt.TrackA34.Repriced.New.Data.raw_second_sixth),
    (`TrackA34.Repriced.TrackA34.rawSixth, `TrackA35.Final.Rebuilt.TrackA34.Repriced.TrackA34.rawSixth),
    (`TrackA34.Repriced.TrackA34.rawFive, `TrackA35.Final.Rebuilt.TrackA34.Repriced.TrackA34.rawFive),
    (`TrackA34.Repriced.TrackA34.LFunction_ne_zero_of_half_lt_re, `TrackA35.Final.Rebuilt.TrackA34.Repriced.TrackA34.LFunction_ne_zero_of_half_lt_re),
    (`TrackA34.Repriced.TrackA34.LFunction_eq_zero_re, `TrackA35.Final.Rebuilt.TrackA34.Repriced.TrackA34.LFunction_eq_zero_re),
    (`TrackA34.Zeta.LFunction_eq_zero_re, `TrackA35.Final.Closed.LFunction_eq_zero_re),
    (`TrackA34.Repriced.TrackA34.LFunction_eq_zero_re_of_isPrimitive, `TrackA35.Final.Rebuilt.TrackA34.Repriced.TrackA34.LFunction_eq_zero_re_of_isPrimitive),
    (`TrackA34.Zeta.LFunction_eq_zero_re_of_isPrimitive, `TrackA35.Final.Closed.LFunction_eq_zero_re_of_isPrimitive),
    (`TrackA34.Zeta.LFunction_ne_zero_of_half_lt_re, `TrackA35.Final.Closed.LFunction_ne_zero_of_half_lt_re),
    (`TrackA34.Repriced.TrackA34.riemannHypothesis, `TrackA35.Final.Rebuilt.TrackA34.Repriced.TrackA34.riemannHypothesis),
    (`TrackA34.Zeta.riemannHypothesis, `TrackA35.Final.Closed.riemannHypothesis),
    (`TrackA34.Repriced.TrackA34.riemannZeta_eq_zero_re, `TrackA35.Final.Rebuilt.TrackA34.Repriced.TrackA34.riemannZeta_eq_zero_re),
    (`TrackA34.Zeta.riemannZeta_eq_zero_re, `TrackA35.Final.Closed.riemannZeta_eq_zero_re),
    (`TrackA35.Orbital.New.Filling.flagMass_uniform_bound, `TrackA35.Final.Rebuilt.TrackA35.Orbital.New.Filling.flagMass_uniform_bound),
    (`TrackA35.Orbital.New.Filling.partial_stabilizer_price, `TrackA35.Final.Rebuilt.TrackA35.Orbital.New.Filling.partial_stabilizer_price),
    (`TrackA35.Orbital.New.Filling.simultaneous_minor_mass, `TrackA35.Final.Rebuilt.TrackA35.Orbital.New.Filling.simultaneous_minor_mass),
    (`TrackA35.Orbital.New.Filling.failure_mass_tensor, `TrackA35.Final.Rebuilt.TrackA35.Orbital.New.Filling.failure_mass_tensor),
    (`TrackA35.Orbital.New.Data.commonMinor_failure_tensor, `TrackA35.Final.Rebuilt.TrackA35.Orbital.New.Data.commonMinor_failure_tensor),
    (`TrackA35.Orbital.New.Data.raw_second_sixth, `TrackA35.Final.Rebuilt.TrackA35.Orbital.New.Data.raw_second_sixth),
    (`TrackA35.Orbital.TrackA34.rawSixth, `TrackA35.Final.Rebuilt.TrackA35.Orbital.TrackA34.rawSixth),
    (`TrackA35.Orbital.TrackA34.rawFive, `TrackA35.Final.Rebuilt.TrackA35.Orbital.TrackA34.rawFive),
    (`TrackA35.nonvanishing_of_orbital_prices, `TrackA35.Final.Orbital.LFunction_ne_zero_of_half_lt_re),
    (`TrackA35.dirichlet_zeros_of_orbital_prices, `TrackA35.Final.Orbital.LFunction_eq_zero_re),
    (`TrackA35.primitive_zeros_of_orbital_prices, `TrackA35.Final.Orbital.LFunction_eq_zero_re_of_isPrimitive),
    (`TrackA35.rh_of_orbital_prices, `TrackA35.Final.Orbital.riemannHypothesis),
    (`TrackA35.zeta_zeros_of_orbital_prices, `TrackA35.Final.Orbital.riemannZeta_eq_zero_re)] do
    replay old fresh changed
    changed := changed.insert old fresh

end TrackA35.Final

rebuild_a35_final_endpoints
