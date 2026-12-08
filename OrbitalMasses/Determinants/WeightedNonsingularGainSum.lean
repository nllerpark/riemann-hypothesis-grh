-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
/-
Adapted material and project-specific additions.
Upstream proof: Levent Alpöge. Readable edition: Copyright 2026 Anthropic, PBC.
Modifications and original contributions: Copyright (c) 2026 Park Junhu.
SPDX-License-Identifier: Apache-2.0
Source details and retained third-party credits: FILE_PROVENANCE_MANIFEST.tsv and ATTRIBUTION.md.
-/
import OrbitalMasses.Determinants.WeightedAllCorankPairInventory

/-! Corank summation with the new nonsingular numerical count. The exact
source partition and pointwise Gain/orbit hypotheses are exposed. This theorem
does not import the old aggregate count through a numerical wrapper. -/
noncomputable section
namespace New.Filling
open NumberField Matrix Module Fintype ENNReal Finset
open scoped Classical
theorem a32_nonsingular_sum_termSize_mul_le {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : Filling E 𝔰}
    [HasPrimitiveRoot5040 E] [S.IsAdmissible] (P : S.Classes → S.Classes → Set (S.G E × S.G E))
    (h_nearPair : ∀ c c' : S.Classes, ∀ q ∈ P c c', S.IsNearPairOverAgreeingBlock c c' q)
    (h_nonzero : ∀ c c' : S.Classes, ∀ q ∈ P c c', S.termDisc q.1≠0 ∧ S.termDisc q.2≠0)
    {B : ℝ} (hB : 0 ≤ B)
    (h_gain : ∀ (c c' : S.Classes) (γ γ' : S.G E), (γ, γ') ∈ P c c' → ∃ η D : ℝ, 0 < η ∧
      (S.pairDiscriminant c c' γ γ' * η) ^ 2 ≤
        S.levelGauge (S.cellRank γ) c c' γ * S.levelGauge (S.cellRank γ') c c' γ' ∧
      S.cellRankSecondMoment (S.cellRank γ) ≤ D ∧
      S.cellRankSecondMoment (S.cellRank γ') ≤ D ∧
      S.tailScale ^ (𝔰.k - finrank E (commonLink γ γ') + 6) * D / η ^ 𝔰.k ≤ B) :
    ∑ c : S.Classes, ∑ c' : S.Classes, ∑' q : P c c', ENNReal.ofReal
        (S.termSize c c' (q : S.G E × S.G E).1 * S.termSize c c' (q : S.G E × S.G E).2) ≤
      .ofReal (S.tailScale * B) := by
  -- Sort the pairs by the corank `l ≤ n³`. By the count each value of `l` contributes at most `B`.
  have hτ : 0 < S.tailScale := zero_lt_one.trans_le one_le_tailScale
  have h_pairCountScale_pos : 0 < S.pairCountScale := pairCountScale_pos
  let weight (l : ℕ) (c c' : S.Classes) (q : S.G E × S.G E) : ℝ≥0∞ :=
    .ofReal (B / (S.tailScale ^ (l + 2) * S.pairCountScale)) *
      .ofReal (S.pairDiscriminant c c' q.1 q.2 ^ 𝔰.k)⁻¹
  have h_pair (c c' : S.Classes) (q : S.G E × S.G E) (hq : q ∈ P c c') :
      ENNReal.ofReal (S.termSize c c' q.1 * S.termSize c c' q.2) ≤
        ∑ l ∈ range (𝔰.n ^ 3 + 1), (S.a32NonsingularAllCorankPairs l c c').indicator (weight l c c') q := by
    obtain ⟨η, D, hη, h_sq, hD, hD', h_budget⟩ := h_gain c c' q.1 q.2 hq
    have hq_near : S.IsNearPairOverAgreeingBlock c c' (q.1, q.2) := h_nearPair c c' q hq
    set l : ℕ := 𝔰.k - finrank E (commonLink q.1 q.2)
    have hl : l ≤ 𝔰.n ^ 3 := hq_near.corank_le_and_pairDiscriminant_le.left
    have hmem : q∈S.a32NonsingularAllCorankPairs l c c' :=
      ⟨hq_near.mem_boundedDiscNearPairs,h_nonzero c c' q hq⟩
    calc
      _ ≤ weight l c c' q := hq_near.ofReal_termSize_mul_le hη h_sq hD hD' h_budget
      _ = (S.a32NonsingularAllCorankPairs l c c').indicator (weight l c c') q :=
        (Set.indicator_of_mem hmem _).symm
      _ ≤ _ := single_le_sum (f := fun l ↦
        (S.a32NonsingularAllCorankPairs l c c').indicator (weight l c c') q)
        (fun _ _ ↦ zero_le) (mem_range_succ_iff.2 hl)
  have h_corank (l : ℕ) (hl : l ∈ range (𝔰.n ^ 3 + 1)) :
      ∑ c, ∑ c', ∑' q : S.a32NonsingularAllCorankPairs l c c', weight l c c' q ≤ .ofReal B := by
    simp only [weight, ENNReal.tsum_mul_left, ← mul_sum]
    calc
      _ ≤ ENNReal.ofReal (B / (S.tailScale ^ (l + 2) * S.pairCountScale)) *
          .ofReal (S.tailScale ^ (l + 2) * S.pairCountScale) := by
        grw [S.a32_all_corank_pairDiscriminant_inv_le_tail (mem_range_succ_iff.1 hl)]
      _ = .ofReal B := by rw [← ofReal_mul (by positivity), div_mul_cancel₀ _ (by positivity)]
  calc
    _ ≤ ∑ c, ∑ c', ∑ l ∈ range (𝔰.n ^ 3 + 1),
        ∑' q : S.a32NonsingularAllCorankPairs l c c', weight l c c' q := by
      gcongr with c _ c' _
      -- Bound each pair by its weights, then extend the sum from `P c c'` to all pairs.
      simp only [_root_.tsum_subtype]
      rw [← Summable.tsum_finsetSum fun _ _ ↦ ENNReal.summable]
      refine (ENNReal.tsum_le_tsum fun q : P c c' ↦ h_pair c c' q q.property).trans ?_
      exact tsum_comp_le_tsum_of_injective Subtype.val_injective fun q ↦
        ∑ l ∈ range (𝔰.n ^ 3 + 1), (S.a32NonsingularAllCorankPairs l c c').indicator (weight l c c') q
    _ = ∑ l ∈ range (𝔰.n ^ 3 + 1), ∑ c, ∑ c',
        ∑' q : S.a32NonsingularAllCorankPairs l c c', weight l c c' q := by
          simp only [sum_comm (t := range _)]
    _ ≤ ∑ _l ∈ range (𝔰.n ^ 3 + 1), .ofReal B := sum_le_sum h_corank
    _ = .ofReal ((𝔰.n ^ 3 + 1 : ℕ) * B) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ofReal_mul (Nat.cast_nonneg _),
        ofReal_natCast]
    _ ≤ .ofReal (S.tailScale * B) := by grw [S.cube_add_one_le_tailScale]


end New.Filling
