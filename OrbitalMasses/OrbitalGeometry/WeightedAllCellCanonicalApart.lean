-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
/-
Adapted material and project-specific additions.
Upstream proof: Levent Alpöge. Readable edition: Copyright 2026 Anthropic, PBC.
Modifications and original contributions: Copyright (c) 2026 Park Junhu.
SPDX-License-Identifier: Apache-2.0
Source details and retained third-party credits: FILE_PROVENANCE_MANIFEST.tsv and ATTRIBUTION.md.
-/
import OrbitalMasses.Determinants.WeightedCanonicalCrossBudget
import OrbitalMasses.OrbitalGeometry.WeightedAllCellApart

/-! Exact weighted off-link majorant for all actual remaining source blocks.
Every pair determines its residue, so there is no residue cardinality loss. -/
noncomputable section
namespace New.Filling
open NumberField Matrix Module ENNReal Finset
open scoped Classical
variable {E : Type} [Field E] [CMType E] [HasPrimitiveRoot5040 E]
  {𝔰 : Shape} (S : Filling E 𝔰) [S.IsAdmissible]

 def a32AllCellApartPairs (c c' : S.Classes) : Set (S.G E × S.G E) :=
  {q | S.IsNearPairOverAgreeingBlock c c' q ∧ ¬S.InSameLinkClass q.1 q.2}

 def a32AllCellApartOver (c : S.Classes) (s : S.ResidueGL) (c' : S.Classes) :
    Set (S.G E × S.G E) :=
  {q ∈ S.nearRepresentativesOver S.remainingTerms c s c' ×ˢ
    S.nearRepresentativesOver S.remainingTerms c s c' |
    ¬S.InSameLinkClass q.1 q.2}

 omit [HasPrimitiveRoot5040 E] [S.IsAdmissible] in
 theorem a32_all_cell_apart_residue_sum_le (c c' : S.Classes) (Ω : Set S.ResidueGL) :
    (∑'s : Ω,∑'q : S.a32AllCellApartOver c s c',
      ENNReal.ofReal (S.termSize c c' q.val.1*S.termSize c c' q.val.2))≤
      ∑'q : S.a32AllCellApartPairs c c',
        ENNReal.ofReal (S.termSize c c' q.val.1*S.termSize c c' q.val.2) := by
  have hmem {s : S.ResidueGL} : S.a32AllCellApartOver c s c'⊆S.a32AllCellApartPairs c c' := by
    rintro q ⟨⟨hq,hq'⟩,hne⟩
    exact ⟨isNearPairOverAgreeingBlock_of_mem_nearRepresentativesOver hq hq',
      hne⟩
  let pair (x : Σs : Ω,S.a32AllCellApartOver c s c') : S.a32AllCellApartPairs c c' :=
    ⟨x.2,hmem x.2.property⟩
  have hinj : pair.Injective := by
    rintro ⟨⟨s,_⟩,q,⟨hq,_⟩,_⟩ ⟨⟨s',_⟩,q',⟨hq',_⟩,_⟩ ⟨⟩
    obtain rfl : s=s' := eq_of_mem_termsOver (mem_termsOver_of_mem_nearRepresentativesOver hq)
      (mem_termsOver_of_mem_nearRepresentativesOver hq')
    rfl
  exact (ENNReal.tsum_sigma' fun x=>ENNReal.ofReal
    (S.termSize c c' (pair x).val.1*S.termSize c c' (pair x).val.2)).symm.trans_le
      (tsum_comp_le_tsum_of_injective hinj fun q=>ENNReal.ofReal
        (S.termSize c c' q.val.1*S.termSize c c' q.val.2))

 theorem a32_weighted_all_cell_apart_sum_le (Ω : Set S.ResidueGL) :
    (∑c : S.Classes,∑c' : S.Classes,∑'s : Ω,
      ENNReal.ofReal (∑l : Fin 𝔰.n,∑w : S.chosenPlaces 0,S.a32ActualShallowWeight w l s)*
        ∑'q : S.a32AllCellApartOver c s c',
          ENNReal.ofReal (S.termSize c c' q.val.1*S.termSize c c' q.val.2))≤
      ENNReal.ofReal (S.mainSecondMoment/S.b^(7*𝔰.k)) := by
  calc
    _ ≤ ∑c : S.Classes,∑c' : S.Classes,∑'s : Ω,
        ENNReal.ofReal (S.b^(6*𝔰.k))*
          ∑'q : S.a32AllCellApartOver c s c',
            ENNReal.ofReal (S.termSize c c' q.val.1*S.termSize c c' q.val.2) := by
      apply sum_le_sum
      intro c _
      apply sum_le_sum
      intro c' _
      exact ENNReal.tsum_le_tsum fun s=>mul_le_mul' (ENNReal.ofReal_le_ofReal
        (S.a32_actual_shallow_total_le s)) le_rfl
    _ = ENNReal.ofReal (S.b^(6*𝔰.k))*
        ∑c : S.Classes,∑c' : S.Classes,∑'s : Ω,∑'q : S.a32AllCellApartOver c s c',
          ENNReal.ofReal (S.termSize c c' q.val.1*S.termSize c c' q.val.2) := by
      simp only [ENNReal.tsum_mul_left,← mul_sum]
    _ ≤ ENNReal.ofReal (S.b^(6*𝔰.k))*
        ∑c : S.Classes,∑c' : S.Classes,∑'q : S.a32AllCellApartPairs c c',
          ENNReal.ofReal (S.termSize c c' q.val.1*S.termSize c c' q.val.2) := by
      apply mul_le_mul' le_rfl
      exact sum_le_sum fun c _=>sum_le_sum fun c' _=>S.a32_all_cell_apart_residue_sum_le c c' Ω
    _ ≤ ENNReal.ofReal (S.b^(6*𝔰.k))*ENNReal.ofReal (S.identitySecondMoment/S.tailScale^9) :=
      mul_le_mul' le_rfl (a32_all_cell_sum_termSize_mul_not_inSameLinkClass_le (S:=S))
    _ = ENNReal.ofReal (S.b^(6*𝔰.k)*(S.identitySecondMoment/S.tailScale^9)) :=
      (ENNReal.ofReal_mul (by positivity [S.b_pos])).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal S.a32_canonical_cross_budget

end New.Filling
