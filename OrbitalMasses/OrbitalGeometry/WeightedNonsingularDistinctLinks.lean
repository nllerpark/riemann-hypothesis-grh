-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
/-
Adapted material and project-specific additions.
Upstream proof: Levent Alpöge. Readable edition: Copyright 2026 Anthropic, PBC.
Modifications and original contributions: Copyright (c) 2026 Park Junhu.
SPDX-License-Identifier: Apache-2.0
Source details and retained third-party credits: FILE_PROVENANCE_MANIFEST.tsv and ATTRIBUTION.md.
-/
import OrbitalMasses.Determinants.WeightedNonsingularGainSum

/-! Actual nonsingular distinct-link termSize sum. The new numerical count
replaces the old aggregate supplier; pointwise Gain/orbit estimates are retained. -/
noncomputable section
namespace New.Filling
open NumberField Matrix Module Fintype ENNReal Finset
open scoped Classical
variable {E : Type} [Field E] [CMType E] [HasPrimitiveRoot5040 E]
  {𝔰 : Shape} (S : Filling E 𝔰) [S.IsAdmissible]

 def a32NonsingularDistinctPairs (c c' : S.Classes) : Set (S.G E × S.G E) :=
   {q | S.IsNearPairOverAgreeingBlock c c' q ∧ S.termDisc q.1≠0 ∧
     S.termDisc q.2≠0 ∧ link q.1≠link q.2}

 theorem a32_nonsingular_distinct_link_sum_le :
    ∑c : S.Classes,∑c' : S.Classes,∑'q : S.a32NonsingularDistinctPairs c c',
      ENNReal.ofReal (S.termSize c c' q.val.1*S.termSize c c' q.val.2) ≤
      ENNReal.ofReal (S.identitySecondMoment/S.tailScale^9) := by
  have hM : 2≤S.M := two_le_M
  have hτ : 0<S.tailScale := zero_lt_one.trans_le one_le_tailScale
  have h_id : 0≤S.identitySecondMoment := identitySecondMoment_nonneg
  have hB : 0≤S.identitySecondMoment/S.tailScale^10 := by positivity
  refine (a32_nonsingular_sum_termSize_mul_le (S.a32NonsingularDistinctPairs)
    (fun _ _ _ h=>h.1) (fun _ _ _ h=>⟨h.2.1,h.2.2.1⟩) hB ?_).trans_eq ?_
  · rintro c c' γ γ' ⟨hq,_,_,hne⟩
    set j : Fin (𝔰.ϱ+2) := S.cellRank γ
    set j' : Fin (𝔰.ϱ+2) := S.cellRank γ'
    set i : ℕ := S.linkCorank γ γ'
    have hi : i≠0 := fun h=>hne (linkCorank_eq_zero_iff.mp h)
    have h_gain : S.pairDiscriminant c c' γ γ'^2≤(2/S.M)^(2*i*Core.numInfPlaces E)*
        (S.levelGauge j c c' γ*S.levelGauge j' c c' γ') := hq.pairDiscriminant_sq_le
    obtain ⟨⟨_,hcell : S.HasCellRank j γ⟩,⟨_,hcell' : S.HasCellRank j' γ'⟩,_⟩ := hq
    have hcorank : 𝔰.k≤finrank E (commonLink γ γ')+i+(j-𝔰.ϱ) := le_finrank_commonLink_add hcell γ'
    have hcorank_le : 𝔰.k-finrank E (commonLink γ γ')≤ i+1 := by omega
    refine ⟨(S.M/2)^(i*Core.numInfPlaces E),S.mainSecondMoment,by positivity,?_,
      cellRankSecondMoment_le_mainSecondMoment j,cellRankSecondMoment_le_mainSecondMoment j',
      pow_mul_mainSecondMoment_div_le hi hcorank_le⟩
    calc
      _ ≤ (2/S.M)^(2*i*Core.numInfPlaces E)*(S.levelGauge j c c' γ*S.levelGauge j' c c' γ')*
          ((S.M/2)^(i*Core.numInfPlaces E))^2 := by grw [mul_pow,h_gain]
      _ = _ := by rw [← inv_div 2 (S.M:ℝ),inv_pow];field_simp;ring
  · congr 1
    field_simp

 theorem a32_nonsingular_distinct_link_source_allowance :
    ∑c : S.Classes,∑c' : S.Classes,∑'q : S.a32NonsingularDistinctPairs c c',
      ENNReal.ofReal (S.termSize c c' q.val.1*S.termSize c c' q.val.2) ≤
      ENNReal.ofReal (S.identitySecondMoment/S.b^(𝔰.k*Core.numInfPlaces E)) := by
  refine S.a32_nonsingular_distinct_link_sum_le.trans (ENNReal.ofReal_le_ofReal ?_)
  have h_id : 0≤S.identitySecondMoment := identitySecondMoment_nonneg
  have hτ : 1≤S.tailScale := one_le_tailScale
  calc
    _ ≤ S.identitySecondMoment/S.tailScale^4 := by
      gcongr
      norm_num
    _ = _ := by rw [tailScale_pow_four]

end New.Filling
