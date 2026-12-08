/-
Park Junhu adapted the construction of proof terms from inherited declarations.
Upstream proof: Levent Alpöge. Readable edition: Copyright 2026 Anthropic, PBC.
Modifications and original contributions: Copyright (c) 2026 Park Junhu.
SPDX-License-Identifier: Apache-2.0
Source details and retained third-party credits: FILE_PROVENANCE_MANIFEST.tsv and ATTRIBUTION.md.
-/
import OrbitalMasses.Determinants.Final
import OrbitalMasses.Determinants.WeightedIdealZetaTwo
import Lean

noncomputable section
open Lean Elab Term Command NumberField New

namespace TrackA34.Zeta

/-- The new offset-two theorem at the old offset-four exponent actually saves
a factor of four in the excess above one. -/
theorem quarter {E : Type} [Field E] [NumberField E] (u : ℕ) {v n : ℕ}
    (h : n * Module.finrank ℚ E ≤ 2 ^ v) :
    New.idealZeta (Ô E) (u+v+4)^n ≤
      ENNReal.ofReal (1 + (2:ℝ)⁻¹ ^ (u+2)) := by
  rw [show u+v+4=(u+2)+v+2 by omega]
  exact New.a32_idealZeta_intAdeles_pow_le_two (u+2) h

theorem oldInterface {E : Type} [Field E] [NumberField E] (u : ℕ) {v n : ℕ}
    (h : n * Module.finrank ℚ E ≤ 2 ^ v) :
    New.idealZeta (Ô E) (u+v+4)^n ≤
      ENNReal.ofReal (1 + (2:ℝ)⁻¹ ^ u) := by
  refine (quarter u h).trans (ENNReal.ofReal_le_ofReal (add_le_add_right ?_ 1))
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)

end TrackA34.Zeta

/- Rebuild exactly the declarations between the old numeric inequality and the five
endpoints, in dependency order. Rewrite types as well as proof bodies, since
the choice of an admissibility proof occurs inside the actual Poincaré operator.
Each new declaration goes to Lean's kernel. Unaffected constants keep their
original identity and every other mathematical supplier is inherited. -/
private def replaceZetaPath (mapping : NameMap Name) (e : Expr) : Expr :=
  e.replace fun
    | .const n us => (mapping.find? n).map fun n' => .const n' us
    | _ => none

private def replayZetaPath (names : List Name) : TermElabM Unit := do
  let old ← getConstInfo `New.idealZeta_intAdeles_pow_le
  let replacement ← getConstInfo `TrackA34.Zeta.oldInterface
  unless old.levelParams == replacement.levelParams do
    throwError "A34 ideal-zeta universe mismatch: {old.levelParams} versus {replacement.levelParams}"
  unless ← Meta.isDefEq old.type replacement.type do
    throwError "A34 numeric interface differs from the original type"
  let mut mapping : NameMap Name := {}
  mapping := mapping.insert old.name replacement.name
  for n in names do
    let info ← getConstInfo n
    let name := `TrackA34.Repriced ++ n
    let type := replaceZetaPath mapping info.type
    let some oldBody := info.value? (allowOpaque := true)
      | throwError "A34 requires an explicit existing body for {n}"
    let value := replaceZetaPath mapping oldBody
    if type == info.type && value == oldBody then
      throwError "A34 listed a declaration without a changed dependency: {n}"
    match info with
    | .thmInfo d => addDecl (.thmDecl { d with name, type, value, all := [name] })
    | .defnInfo d =>
      unless d.safety == .safe do throwError "A34 requires a safe definition: {n}"
      addDecl (.defnDecl { d with name, type, value, all := [name] })
    | .opaqueInfo d => addDecl (.opaqueDecl { d with name, type, value, all := [name] })
    | _ => throwError "Unexpected declaration kind in A34 zeta path: {n}"
    mapping := mapping.insert n name

elab "replay_a34_ideal_zeta" : command => liftTermElabM <| replayZetaPath [
  `New.norm_sub_one_le_of_normDensity_eq,
  `New.abs_log_mass_ratio_sub_le,
  `New.Data.abs_sum_log_mass_ratio_sub_le,
  `New.Data.abs_log_mainSecondMoment_div_identitySecondMoment_sub_le,
  `New.Data.mainSecondMoment_div_identitySecondMoment_mem_Icc,
  `New.Data.abs_log_prod_unitSphereMass_sub_le,
  `New.Data.prod_frameMass_mul_le,
  `New.Data.card_sq_mul_mass_mul_prod_le,
  `New.Data.card_mul_card_classes_mul_prod_le,
  `New.Data.scaledSiegelConst_le,
  `New.Data.instIsAdmissibleEFilling,
  `New.Data.exists_poincareAt_eq_poincareMap_comp,
  `New.Data.besselForm._proof_1,
  `New.Data.besselForm,
  `New.Data.besselPoint,
  `New.Data.poincare,
  `New.Data.scaledPoincare,
  `New.Data.RawSupply,
  `TrackA31.RawFive,
  `New.Data.goodPoincare,
  `New.Data.seesawConst._proof_2,
  `New.Data.seesawConst,
  `New.Data.scaledInclusion,
  `New.Data.projectedPoincare,
  `New.Data.normalizedPoincare,
  `New.Data.exists_lowerChain_poincare_eq,
  `New.Data.normalizedPoincare_mem_integralVectors,
  `New.Data.indexLe_of_mem_image_normalizedPoincare,
  `New.Data.indexLe_normalizedPoincare,
  `New.Data.normSqAt_normalizedPoincare,
  `New.Data.span_short_integralRamified_eq_top,
  `New.exists_rank_collision,
  `New.star_inequality_of_logarithmic_family,
  `New.Data.scaledPoincare.eq_1,
  `New.Data.comap_scaledPoincare_eq_comap_goodPoincare,
  `New.Data.hasTerminalSpread_goodPoincare_of_budget,
  `New.Data.isCenteredSpread_goodPoincare_of_budget,
  `New.Data.range_normalizedPoincare,
  `New.Data.exists_logarithmic_family_of_raw,
  `TrackA30.Sharp.selectedFamily_of_five,
  `TrackA30.Sharp.determinant_of_five,
  `TrackA30.Sharp.primeRemainder_of_five,
  `TrackA31.sharp_prime_exp_bound_of_raw,
  `TrackA31.primePortfolio_order_rigidity_of_raw,
  `TrackA31.nonvanishing_of_raw_separatingPortfolio,
  `TrackA31.grh_of_raw_separatingPortfolios,
  `TrackA31.grh_of_raw_box_portfolio,
  `New.Data.singlePrimeBesselTrace_eq_reducedChar,
  `New.Data.trace_of_calibrated_conjugators,
  `New.Data.centralTrace_discrepancy,
  `New.Data.badTrace_half_countPrice,
  `New.Data.poincare_eq_poincareMap_comp,
  `New.Data.hasAmplitudeBlocks_scaledPoincare,
  `New.Filling.tsum_index_saturatedLattice_le,
  `New.Filling.sum_tsum_discWeightIfRowVanishes_le,
  `New.Filling.sum_discriminant_inv_le,
  `New.Filling.sum_pairDiscriminant_inv_le,
  `New.Filling.sum_termSize_mul_le,
  `New.Filling.sum_termSize_mul_inSameLinkClass_le,
  `New.Filling.linkSecondMoment_le_of_le_meetNorm,
  `New.Filling.sum_termSize_mul_not_inSameLinkClass_le,
  `New.Filling.secondMoment_remainingTerms_le,
  `New.Filling.sqrt_secondMoment_compl_besselS_le,
  `New.Filling.secondMoment_compl_pairedFrameFixer_tight,
  `New.Filling.HasAmplitudeBlocks.pairedFrame_column_energy_tight,
  `New.Data.scaledPoincare_identityGram_sharp,
  `New.Data.scaledPoincare_unprojectedNear_sharp,
  `New.Filling.HasAmplitudeBlocks.localTrace_error_price,
  `New.Filling.HasAmplitudeBlocks.localProjector_energy_share,
  `New.Filling.HasAmplitudeBlocks.localProjector_bad_share,
  `New.Data.projectedSource_share_of_localTrace,
  `New.Data.projectedSource_half_count,
  `New.Data.residueWeight,
  `New.Data.residueWeight.eq_1,
  `New.Filling.secondMoment_compl_besselS_le,
  `New.Filling.HasAmplitudeBlocks.sum_hilbertSchmidtNorm_sub_besselTranslate_sq_le,
  `New.Filling.HasAmplitudeBlocks.hilbertSchmidtNorm_sub_one_sq_le,
  `New.Filling.HasAmplitudeBlocks.hilbertSchmidtNorm_adjoint_comp_sq_le,
  `New.Filling.secondMoment_covered_fixer_le,
  `New.Filling.exists_isFillingData,
  `New.Filling.IsFillingData.exists_intermediateGroup_places,
  `New.Filling.IsFillingData.exists_intermediateGroup_norm_floorForm_div_le,
  `New.Filling.IsFillingData.exists_intermediateGroup_sieveSystem,
  `New.Filling.IsFillingData.enorm_normDensity_le_mul_lintegral_normFiberMeasure,
  `New.Filling.IsFillingData.siegel_sum_le_lintegral_sphere,
  `New.Filling.IsFillingData.sum_mul_norm_sum_cosetAmplitude_sq_le_lastEntryDensity,
  `New.Filling.IsFillingData.mul_sum_norm_sum_cosetAmplitude_sq_le,
  `New.Filling.sum_norm_sum_cosetAmplitude_sq_le,
  `New.Filling.linkSecondMoment_jointMinorWitness_le,
  `New.Filling.secondMoment_fixer_jointMinorWitness_le,
  `New.Filling.flagMass_uniform_bound,
  `New.Filling.partial_stabilizer_price,
  `New.Filling.simultaneous_minor_mass,
  `New.Filling.failure_mass_tensor,
  `New.Data.commonMinor_failure_tensor,
  `New.Filling.sum_norm_sum_cosetAmplitude_sq_sixth,
  `New.Filling.linkSecondMoment_jointMinorWitness_sixth,
  `New.Filling.regular_fixer_sixth,
  `New.Data.raw_second_sixth,
  `TrackA34.rawSixth,
  `TrackA34.rawFive,
  `TrackA34.LFunction_ne_zero_of_half_lt_re,
  `TrackA34.riemannHypothesis,
  `TrackA34.riemannZeta_eq_zero_re,
  `TrackA34.LFunction_eq_zero_re,
  `TrackA34.LFunction_eq_zero_re_of_isPrimitive]

replay_a34_ideal_zeta

namespace TrackA34.Zeta

theorem riemannHypothesis : RiemannHypothesis :=
  TrackA34.Repriced.TrackA34.riemannHypothesis

theorem riemannZeta_eq_zero_re : RiemannZetaZerosOnLine :=
  TrackA34.Repriced.TrackA34.riemannZeta_eq_zero_re

theorem LFunction_ne_zero_of_half_lt_re : DirichletLNonvanishingRightOfHalf :=
  TrackA34.Repriced.TrackA34.LFunction_ne_zero_of_half_lt_re

theorem LFunction_eq_zero_re : DirichletLZerosOnLine :=
  TrackA34.Repriced.TrackA34.LFunction_eq_zero_re

theorem LFunction_eq_zero_re_of_isPrimitive : PrimitiveDirichletLZerosOnLine :=
  TrackA34.Repriced.TrackA34.LFunction_eq_zero_re_of_isPrimitive

end TrackA34.Zeta
