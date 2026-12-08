-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
/-
Adapted material and project-specific additions.
Upstream proof: Levent Alpöge. Readable edition: Copyright 2026 Anthropic, PBC.
Modifications and original contributions: Copyright (c) 2026 Park Junhu.
SPDX-License-Identifier: Apache-2.0
Source details and retained third-party credits: FILE_PROVENANCE_MANIFEST.tsv and ATTRIBUTION.md.
-/
import OrbitalMasses.OrbitalGeometry.WeightedAllCellCanonicalApart
import OrbitalMasses.OrbitalGeometry.WeightedCanonicalLinkReduction

/-! Exact canonical weighted complete remaining-term cut moment reduces to weighted
same-link squares with an explicitly priced off-link error. -/
noncomputable section
namespace New.Filling
open NumberField Matrix Module ENNReal Finset
open scoped Classical
variable {E : Type} [Field E] [CMType E] [HasPrimitiveRoot5040 E]
  {𝔰 : Shape} (S : Filling E 𝔰) [S.IsAdmissible]

 theorem a32_canonical_remaining_secondMoment_le_link {Ω : Set S.ResidueGL} {w : ℝ}
    (hw : 0≤w) (hlink : S.a32CanonicalLinkMoment Ω≤ENNReal.ofReal (w*S.unipotentCovolume^2)) :
    S.a32WeightedSecondMoment
      (fun s=>∑l : Fin 𝔰.n,∑w : S.chosenPlaces 0,S.a32ActualShallowWeight w l s)
      (S.amplitudeSum .cut S.remainingTerms) Ω≤
      w+S.mainSecondMoment/S.b^(7*𝔰.k) := by
  let T : Set (S.G E) := S.remainingTerms
  let W (s : S.ResidueGL) := ∑l : Fin 𝔰.n,∑w : S.chosenPlaces 0,S.a32ActualShallowWeight w l s
  have hW (s : S.ResidueGL) : 0≤W s := sum_nonneg fun l _=>sum_nonneg fun w _=>
    S.a32ActualShallowWeight_nonneg w l s
  have h_stable : S.IsStable T := isStable_remainingTerms
  have h_sub : T⊆S.remainingTerms := Set.Subset.refl _
  have hinter : T ∩ {γ : S.G E | S.termDisc γ≠0}={γ : S.G E | S.termDisc γ≠0} :=
    Set.inter_eq_right.mpr fun _ h=>Or.inl h
  have hν : 0<S.unipotentCovolume := S.unipotentCovolume_pos
  have hM : 0≤S.mainSecondMoment := mainSecondMoment_nonneg
  have hb : 0<S.b := S.b_pos
  let size (c c' : S.Classes) (q : S.G E × S.G E) : ℝ≥0∞ :=
    ENNReal.ofReal (S.termSize c c' q.1*S.termSize c c' q.2)
  have hblock (c c' : S.Classes) (s : S.ResidueGL) :
      ‖S.amplitudeSum .cut T c s c'‖ₑ^2≤
        (∑'Λ : Submodule E (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex→E),
          ‖S.amplitudeSum .cut ({γ : S.G E | S.termDisc γ≠0} ∩ link ⁻¹' {Λ}) c s c'‖ₑ^2)+
        ENNReal.ofReal (S.unipotentCovolume^2)*∑'q : S.a32AllCellApartOver c s c',size c c' q := by
    have h := enorm_amplitudeSum_sq_le (c:=c) (c':=c') h_stable h_sub s
    simpa only [hinter,size,T,a32AllCellApartOver] using h
  suffices ENNReal.ofReal (∑c : S.Classes,∑c' : S.Classes,∑s : S.ResidueGL with s∈Ω,
      W s*‖S.amplitudeSum .cut T c s c'‖^2)≤
      ENNReal.ofReal ((w+S.mainSecondMoment/S.b^(7*𝔰.k))*S.unipotentCovolume^2) by
    change S.a32WeightedSecondMoment W (S.amplitudeSum .cut T) Ω≤_
    simp_rw [a32WeightedSecondMoment,← mul_div_assoc,← Finset.sum_div]
    rwa [div_le_iff₀ (by positivity),← ENNReal.ofReal_le_ofReal_iff (by positivity)]
  calc
    _ = ∑c : S.Classes,∑c' : S.Classes,∑'s : Ω,
        ENNReal.ofReal (W s)*‖S.amplitudeSum .cut T c s c'‖ₑ^2 := by
      simp only [← sum_subtype_eq_sum_filter,tsum_fintype,Finset.subtype_univ]
      rw [ofReal_sum_of_nonneg (fun (c : S.Classes) _=>sum_nonneg fun (c' : S.Classes) _=>
        sum_nonneg fun (s : Ω) _=>mul_nonneg (hW s) (sq_nonneg ‖S.amplitudeSum .cut T c s c'‖))]
      apply sum_congr rfl
      intro c _
      rw [ofReal_sum_of_nonneg (fun (c' : S.Classes) _=>sum_nonneg fun (s : Ω) _=>mul_nonneg (hW s) (sq_nonneg ‖S.amplitudeSum .cut T c s c'‖))]
      apply sum_congr rfl
      intro c' _
      rw [ofReal_sum_of_nonneg (fun (s : Ω) _=>mul_nonneg (hW s) (sq_nonneg ‖S.amplitudeSum .cut T c s c'‖))]
      apply sum_congr rfl
      intro s _
      simp [ofReal_mul (hW s)]
    _ ≤ S.a32CanonicalLinkMoment Ω+ENNReal.ofReal (S.unipotentCovolume^2)*
        ∑c : S.Classes,∑c' : S.Classes,∑'s : Ω,
          ENNReal.ofReal (W s)*∑'q : S.a32AllCellApartOver c s c',size c c' q := by
      grw [hblock]
      simp only [a32CanonicalLinkMoment,W,mul_add,ENNReal.tsum_add,sum_add_distrib,
        mul_sum,← ENNReal.tsum_mul_left,mul_left_comm,le_refl]
    _ ≤ ENNReal.ofReal (w*S.unipotentCovolume^2)+ENNReal.ofReal (S.unipotentCovolume^2)*
        ENNReal.ofReal (S.mainSecondMoment/S.b^(7*𝔰.k)) :=
      add_le_add hlink (mul_le_mul' le_rfl (S.a32_weighted_all_cell_apart_sum_le Ω))
    _ = _ := by
      rw [add_mul,ofReal_add (by positivity) (by positivity),
        mul_comm (S.mainSecondMoment/_),ofReal_mul (sq_nonneg S.unipotentCovolume)]

end New.Filling
