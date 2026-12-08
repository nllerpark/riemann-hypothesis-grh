/-
Adapted material and project-specific additions.
Upstream proof: Levent Alpöge. Readable edition: Copyright 2026 Anthropic, PBC.
Modifications and original contributions: Copyright (c) 2026 Park Junhu.
SPDX-License-Identifier: Apache-2.0
Source details and retained third-party credits: FILE_PROVENANCE_MANIFEST.tsv and ATTRIBUTION.md.
-/
import OrbitalMasses.Determinants.Bottom

noncomputable section
namespace New.Filling
open Finset ComplexOrder MeasureTheory Floors ENNReal PlaceData IntegralPlace.IsLargeLatticeData

/-- Insert absolute and relative orbital prices for the actual fixer directly
in the finite sieve. The higher floors retain their original arithmetic proofs. -/
lemma IsFillingData.sieveSystem_of_orbital_prices {E : Type} {𝔰 : Shape} [Field E] [CMType E]
    [WeilData E] {S : Filling E 𝔰} [S.IsAdmissible] {T : Finset (FinPlace E)} [T.StarStable]
    {P : IntegralPlace (LocProd T)}
    {F : PlaceData (Fin (𝔰.k - (6 * 𝔰.ϱ + 13))) (S.latticeMiddle (LocProd T)) (𝔰.ϱ + 1 + 2 * 𝔰.ϱ +
      5)}
    (hF : S.IsFillingData T F) (Sg : Finset (S.chosenPlaces 0))
    (d : ∀ w : S.chosenPlaces 0, S.FrameVector w) [Fact (↑S.ideleM⁻¹ ∈ integralOff T)]
    (Z : F.IntermediateGroup)
    (h_mem : ∀ k : S.latticeStabilizer, S.reduction k ∈ S.fixer Sg d → S.toPlaces T k ∈ Z.val)
    (hrelative : let K := unitaryLevel P.integers 1 (S.latticeMiddle (LocProd T)).splitGram
      F.massIntegral Z * F.groupMeasure K * .ofReal (S.b ^ (6 * 𝔰.k)) ^ #Sg * (4 : ℝ≥0∞)^#Sg ≤
        F.massIntegral K * F.groupMeasure Z)
    (habsolute : let K := unitaryLevel P.integers 1 (S.latticeMiddle (LocProd T)).splitGram
      F.massIntegral K ≤ F.groupMeasure K * F.groupMeasure F.congruenceSubgroup *
        .ofReal (1 + S.b⁻¹ ^ 6)) :
    ∃ Z : F.IntermediateGroup,
      -- (a)
      (∀ k : S.latticeStabilizer, S.reduction k ∈ S.fixer Sg d → S.toPlaces T k ∈ Z.val) ∧
      -- (b)
      SieveSystem unitOrOne (fun u : (LocProd T)ˣ ↦ ratToPlaces T S.M⁻¹ * ↑u⁻¹) 𝔰.ϱ
        (fun (j : ℕ) (p q : ℕ → (LocProd T)ˣ) ↦ (if j ≤ 𝔰.ϱ then F.floorForm j p q Z.besselVector 1
          else F.lastEntryDensity (S.piNAt T) Z p q) / Z.massRatio.toReal)
        (S.charOnPlaces T) ((1 + S.b⁻¹ ^ 6) / (S.b ^ (6 * 𝔰.k)) ^ #Sg)
        (finHeadWeight (𝔰.n ^ 6)) (S.frequencyDecay T) := by
  have hrelaxed : let K := unitaryLevel P.integers 1 (S.latticeMiddle (LocProd T)).splitGram
      F.massIntegral K ≤ F.groupMeasure K * F.groupMeasure F.congruenceSubgroup *
        .ofReal (1 + S.b⁻¹ ^ 6) * (4 : ℝ≥0∞)^#Sg :=
    habsolute.trans (le_mul_of_one_le_right' (one_le_pow₀ (by norm_num)))
  have h_floor_zero := hF.floor_price_from_fourfold_relative Z #Sg hrelative hrelaxed
  obtain ⟨pow_four_le, half_pow_le_inv_pow_six, pow_seven_le⟩ : 10 ^ 10 * 𝔰.n ^ 4 ≤ 𝔰.n ^ 6 ∧
    3 * 𝔰.n ^ 6 + 12 ≤ 𝔰.n ^ 7 ∧ 𝔰.n ^ 7 ≤ 𝔰.k := S.pow_chain
  rw [← hF.psi_eq]
  refine ⟨Z, h_mem, by simp, fun j p q ξ hj ↦ ?step, fun a t ha ↦ ?posSemidef, ?continuous,
    fun p q ↦ ?bottom, fun j p q hj hξ ↦ ?off_diagonal⟩
  case step =>
    -- floor `j` is the integral of floor `j + 1`
    simp_rw [← mul_div_assoc, integral_div, ite_eq_left hj]
    split_ifs with hj'
    · obtain ⟨h_int, h_eq⟩ := hF.gauge.integral_psi_mul_floorForm_succ (p := p) (q := q)
        (isCut_besselVector Z) ⟨j, hj'⟩ 1 ξ (hF.lintegral_formMajorant_ne_top Z 0 hj (by omega))
      simp only [one_mul] at h_int h_eq
      rw [h_eq]
      exact ⟨h_int.div_const _, fun hξ ↦ by simp [hξ, Pi.one_def],
        fun hξ ↦ hF.norm_floorForm_div_massRatio_le Z hj hξ (.inl rfl)⟩
    · obtain rfl : j = 𝔰.ϱ := by omega
      obtain ⟨h_int, h_eq⟩ := integral_lastEntryDensity Z p q piNAt_mul_star ξ
      rw [h_eq]
      exact ⟨h_int.div_const _, fun hξ ↦ by simp [hξ, Pi.one_def],
        fun hξ ↦ hF.norm_floorForm_div_massRatio_le Z hj hξ (.inl rfl)⟩
  case posSemidef =>
    simp only [Nat.not_succ_le_self, ↓reduceIte, div_eq_inv_mul]
    exact .smul (α := ℂ) (hF.posSemidef_lastEntryDensity Z a t ha) (by positivity)
  case continuous =>
    simpa [Function.uncurry_def] using (continuous_lastEntryDensity Z piNAt_mul_star).div_const _
  case bottom => simpa only [ite_eq_left zero_le] using (h_floor_zero p q)
  case off_diagonal =>
    -- the second case of `norm_floorForm_div_massRatio_le`
    rw [ite_eq_left (Nat.succ_le_of_lt hj)]
    refine hF.norm_floorForm_div_massRatio_le Z hj hξ (.inr ⟨j, rfl, rfl, ?_⟩)
    rw [hF.levelUnit_eq, mul_sub]
    rfl

end New.Filling
