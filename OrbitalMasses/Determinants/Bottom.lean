/-
Adapted material and project-specific additions.
Upstream proof: Levent Alpöge. Readable edition: Copyright 2026 Anthropic, PBC.
Modifications and original contributions: Copyright (c) 2026 Park Junhu.
SPDX-License-Identifier: Apache-2.0
Source details and retained third-party credits: FILE_PROVENANCE_MANIFEST.tsv and ATTRIBUTION.md.
-/
import New.Spanning.MainTerm.FiniteSieveSystem

noncomputable section
namespace New.Filling
open Finset ComplexOrder MeasureTheory Floors ENNReal PlaceData IntegralPlace.IsLargeLatticeData

/-- Use the finite fixer's fourfold gain per selected place in the original
zeroth floor form. The absolute product can spend that gain on auxiliary places.
The denominator and Haar comparison follow the original finite sieve consumer. -/
lemma IsFillingData.floor_price_from_fourfold_relative {E : Type} {𝔰 : Shape} [Field E]
    [CMType E] [WeilData E] {S : Filling E 𝔰} [S.IsAdmissible] {T : Finset (FinPlace E)}
    [T.StarStable] {P : IntegralPlace (LocProd T)}
    {F : PlaceData (Fin (𝔰.k - (6 * 𝔰.ϱ + 13))) (S.latticeMiddle (LocProd T)) (𝔰.ϱ + 1 + 2 * 𝔰.ϱ +
      5)}
    (hF : S.IsFillingData T F) (Z : F.IntermediateGroup) (s : ℕ)
    (hrelative : let K := unitaryLevel P.integers 1 (S.latticeMiddle (LocProd T)).splitGram
      F.massIntegral Z * F.groupMeasure K * .ofReal (S.b ^ (6 * 𝔰.k)) ^ s * (4 : ℝ≥0∞)^s ≤
        F.massIntegral K * F.groupMeasure Z)
    (habsolute : let K := unitaryLevel P.integers 1 (S.latticeMiddle (LocProd T)).splitGram
      F.massIntegral K ≤ F.groupMeasure K * F.groupMeasure F.congruenceSubgroup *
        .ofReal (1 + S.b⁻¹ ^ 6) * (4 : ℝ≥0∞)^s)
    (p q : ℕ → (LocProd T)ˣ) :
    ‖F.floorForm 0 p q Z.besselVector 1 / Z.massRatio.toReal‖ ≤
      (1 + S.b⁻¹ ^ 6) / (S.b ^ (6 * 𝔰.k)) ^ s := by
  let K := unitaryLevel P.integers 1 (S.latticeMiddle (LocProd T)).splitGram
  let vol : Measure (S.latticeMiddle (LocProd T)).G := F.groupMeasure
  have one_le_b : 1 ≤ S.b := S.one_le_b
  have hgain : (4 : ℝ≥0∞)^s ≠ 0 := by positivity
  have hfinite : (4 : ℝ≥0∞)^s ≠ ∞ := by finiteness
  have hcost : (F.massIntegral Z * vol K * .ofReal (S.b ^ (6 * 𝔰.k)) ^ s) * (4 : ℝ≥0∞)^s ≤
      (vol Z * vol F.congruenceSubgroup * .ofReal (1+S.b⁻¹^6) * vol K) * (4 : ℝ≥0∞)^s := calc
    _ ≤ F.massIntegral K * vol Z := hrelative
    _ ≤ (vol K * vol F.congruenceSubgroup * .ofReal (1+S.b⁻¹^6) * (4 : ℝ≥0∞)^s) * vol Z :=
      mul_le_mul_left habsolute _
    _ = _ := by ring
  have h_cleared : ‖F.floorForm 0 p q Z.besselVector 1‖ₑ * F.unipotentMass ^ 2 *
        .ofReal (S.b ^ (6 * 𝔰.k)) ^ s * vol K ≤
      vol Z * vol F.congruenceSubgroup * .ofReal (1 + S.b⁻¹ ^ 6) * vol K := calc
    _ ≤ F.massIntegral Z * vol K * .ofReal (S.b ^ (6 * 𝔰.k)) ^ s := by
      grw [hF.enorm_floorForm_zero_mul_le, mul_right_comm]
    _ ≤ _ := (ENNReal.mul_le_mul_iff_left hgain hfinite).mp hcost
  refine (norm_div_massRatio_le Z ofReal_ne_top ?_).trans_eq (toReal_ofReal (by positivity))
  -- clear the denominators and multiply by `vol K`, which is finite and nonzero
  rwa [ofReal_div_of_pos (by positivity), IntermediateGroup.massRatio,
    ← ENNReal.mul_div_mul_comm (by simp) (by simp),
    ENNReal.le_div_iff_mul_le (by simp; left; positivity) (by simp [mul_eq_top]),
    ← ENNReal.mul_le_mul_iff_left (P.unitaryLevel_open_compact.1.measure_ne_zero _ (by simp))
      (hF.groupMeasure_ne_top le_rfl : vol K ≠ ∞), ← mul_assoc, ofReal_pow (by positivity)]

end New.Filling
