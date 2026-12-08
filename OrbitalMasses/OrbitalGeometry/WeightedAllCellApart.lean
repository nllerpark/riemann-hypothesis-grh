-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
/-
Adapted material and project-specific additions.
Upstream proof: Levent Alpöge. Readable edition: Copyright 2026 Anthropic, PBC.
Modifications and original contributions: Copyright (c) 2026 Park Junhu.
SPDX-License-Identifier: Apache-2.0
Source details and retained third-party credits: FILE_PROVENANCE_MANIFEST.tsv and ATTRIBUTION.md.
-/
import OrbitalMasses.OrbitalGeometry.WeightedAllCellGainSum

/-! The literal original complement of InSameLinkClass, now priced using the
independent all-cell count. Singular same-link pairs are included. The pointwise
Gain and the definition of proper-cell second-moment constants are retained. -/
noncomputable section
namespace New.Filling
open NumberField Matrix Module Fintype ENNReal Finset
open scoped Classical
theorem a32_all_cell_sum_termSize_mul_not_inSameLinkClass_le {E : Type} [Field E] [CMType E]
    {𝔰 : Shape} {S : Filling E 𝔰} [HasPrimitiveRoot5040 E] [S.IsAdmissible] :
    ∑ c : S.Classes, ∑ c' : S.Classes,
      ∑' q : {q : S.G E × S.G E |
        S.IsNearPairOverAgreeingBlock c c' q ∧ ¬S.InSameLinkClass q.1 q.2},
        ENNReal.ofReal
          (S.termSize c c' (q : S.G E × S.G E).1 * S.termSize c c' (q : S.G E × S.G E).2) ≤
      .ofReal (S.identitySecondMoment / S.tailScale^9) := by
  -- Apply `sum_termSize_mul_le` with `B = τ ^ (-10) 𝒟_id`, according to the corank of the links.
  have hM : 2 ≤ S.M := two_le_M
  have hτ : 1 ≤ S.tailScale := one_le_tailScale
  have h_id : 0 ≤ S.identitySecondMoment := identitySecondMoment_nonneg
  have h_const : S.tailScale * (S.identitySecondMoment / S.tailScale ^ 10) =
      S.identitySecondMoment / S.tailScale^9 := by field_simp
  have hB : 0 ≤ S.identitySecondMoment / S.tailScale ^ 10 := by positivity
  refine (a32_all_cell_sum_termSize_mul_le _ (fun c c' q hq ↦ hq.left) hB ?_).trans_eq (congrArg ENNReal.ofReal h_const)
  rintro c c' γ γ' ⟨hq, h_class : ¬S.InSameLinkClass γ γ'⟩
  set j : Fin (𝔰.ϱ + 2) := S.cellRank γ
  set j' : Fin (𝔰.ϱ + 2) := S.cellRank γ'
  set i : ℕ := S.linkCorank γ γ'
  have h_gain : S.pairDiscriminant c c' γ γ' ^ 2 ≤ (2 / S.M) ^ (2 * i * numInfPlaces E) *
      (S.levelGauge j c c' γ * S.levelGauge j' c c' γ') := hq.pairDiscriminant_sq_le
  obtain ⟨⟨-, h_cell : S.HasCellRank j γ⟩, ⟨-, h_cell' : S.HasCellRank j' γ'⟩, -⟩ := hq
  have h_corank : 𝔰.k ≤ finrank E (commonLink γ γ') + i + (j - 𝔰.ϱ) :=
    le_finrank_commonLink_add h_cell γ'
  rcases eq_or_ne i 0 with hi | hi
  · -- Equal links: `𝗀` vanishes for both terms, so both lie below the top cell rank, corank `0`.
    have h_link : link γ = link γ' := linkCorank_eq_zero_iff.1 hi
    have h_both : S.termDisc γ = 0 ↔ S.termDisc γ' = 0 :=
      termDisc_eq_zero_iff_of_link_eq h_cell h_cell' h_link
    have h_disc : S.termDisc γ = 0 :=
      by_contra fun h_ne ↦ h_class ⟨h_ne, mt h_both.2 h_ne, h_link⟩
    have h_low : ¬𝔰.ϱ < j := fun h_top ↦ h_cell.lt_iff_termDisc_ne_zero.1 h_top h_disc
    have h_low' : ¬𝔰.ϱ < j' := fun h_top ↦
      h_cell'.lt_iff_termDisc_ne_zero.1 h_top (h_both.1 h_disc)
    have h_full : 𝔰.k - finrank E (commonLink γ γ') = 0 := by lia
    have h_one : (S.pairDiscriminant c c' γ γ' * 1) ^ 2 ≤
        S.levelGauge j c c' γ * S.levelGauge j' c c' γ' := by simpa [hi] using h_gain
    have h_moment : S.cellRankSecondMoment j = S.identitySecondMoment / S.tailScale ^ 16 :=
      ite_eq_right h_low
    have h_moment' : S.cellRankSecondMoment j' = S.identitySecondMoment / S.tailScale ^ 16 :=
      ite_eq_right h_low'
    refine ⟨1, S.identitySecondMoment / S.tailScale ^ 16, one_pos, h_one, h_moment.le, h_moment'.le,
      le_of_eq ?_⟩
    rw [h_full, one_pow, zero_add]
    field_simp
  · -- Different links: the gain is `(M / 2) ^ (i f)`, and the corank is at most `i + 1`.
    have h_corank_le : 𝔰.k - finrank E (commonLink γ γ') ≤ i + 1 := by lia
    refine ⟨(S.M / 2) ^ (i * numInfPlaces E), S.mainSecondMoment, by positivity, ?_,
      cellRankSecondMoment_le_mainSecondMoment j, cellRankSecondMoment_le_mainSecondMoment j',
        pow_mul_mainSecondMoment_div_le hi h_corank_le⟩
    calc
      _ ≤ (2 / S.M) ^ (2 * i * numInfPlaces E) * (S.levelGauge j c c' γ * S.levelGauge j' c c' γ') *
          ((S.M / 2) ^ (i * numInfPlaces E)) ^ 2 := by grw [mul_pow, h_gain]
      _ = _ := by
        rw [← inv_div 2 (S.M : ℝ), inv_pow]
        field_simp
        ring


end New.Filling
