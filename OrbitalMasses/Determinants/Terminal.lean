/-
Adapted material and project-specific additions.
Upstream proof: Levent Alpöge. Readable edition: Copyright 2026 Anthropic, PBC.
Modifications and original contributions: Copyright (c) 2026 Park Junhu.
SPDX-License-Identifier: Apache-2.0
Source details and retained third-party credits: FILE_PROVENANCE_MANIFEST.tsv and ATTRIBUTION.md.
-/
import OrbitalMasses.FourierAnalysis.WeightedLinkMomentPrice
import OrbitalMasses.OrbitalGeometry.WeightedAllCellApart
import OrbitalMasses.OrbitalGeometry.WeightedCompactRemainder
import OrbitalMasses.Determinants.WeightedScalarDual

noncomputable section
open scoped Classical BigOperators
open ENNReal Finset Module NumberField
namespace New.Filling

/-- The unweighted square expansion with the new all-cell inventory in identity units. -/
theorem terminal_cut_le_link_apart {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : Filling E 𝔰}
    [HasPrimitiveRoot5040 E] [S.IsAdmissible] {w : ℝ} {Ω : Set S.ResidueGL} (hw : 0 ≤ w)
    (h_linkMoment : linkSecondMoment {γ : S.G E | S.termDisc γ ≠ 0} Ω ≤
      ENNReal.ofReal (w * S.unipotentCovolume ^ 2)) :
    secondMoment (S.amplitudeSum .cut S.remainingTerms) Ω ≤
      w + S.identitySecondMoment / S.tailScale ^ 9 := by
  classical
  set T : Set (S.G E) := S.remainingTerms with hT
  have h_inter : T ∩ {γ | S.termDisc γ ≠ 0} = {γ | S.termDisc γ ≠ 0} :=
    Set.inter_eq_right.2 fun γ hγ ↦ .inl hγ
  rw [← h_inter] at h_linkMoment
  have h_id : 0 ≤ S.identitySecondMoment := identitySecondMoment_nonneg
  have hν : 0 < S.unipotentCovolume := S.unipotentCovolume_pos
  have hτ : 0 < S.tailScale := zero_lt_one.trans_le one_le_tailScale
  let size (c c' : S.Classes) (q : S.G E × S.G E) : ℝ≥0∞ :=
    .ofReal (S.termSize c c' q.1 * S.termSize c c' q.2)
  let apartOver (c : S.Classes) (s : S.ResidueGL) (c' : S.Classes) : Set (S.G E × S.G E) :=
    {q ∈ S.nearRepresentativesOver T c s c' ×ˢ S.nearRepresentativesOver T c s c' |
      ¬S.InSameLinkClass q.1 q.2}
  let apart (c c' : S.Classes) : Set (S.G E × S.G E) :=
    {q | S.IsNearPairOverAgreeingBlock c c' q ∧ ¬S.InSameLinkClass q.1 q.2}
  have h_mem {c c' : S.Classes} {s : S.ResidueGL} : apartOver c s c' ⊆ apart c c' :=
    fun q ⟨⟨hq, hq'⟩, h_class⟩ ↦ ⟨isNearPairOverAgreeingBlock_of_mem_nearRepresentativesOver hq hq',
      h_class⟩
  -- A pair of terms determines its `s`.
  have h_blocks (c c' : S.Classes) :
      ∑' s : Ω, ∑' q : apartOver c s c', size c c' q ≤ ∑' q : apart c c', size c c' q := by
    let pair (x : Σ s : Ω, apartOver c s c') : apart c c' := ⟨x.2, h_mem x.2.prop⟩
    have h_injective : pair.Injective := by
      rintro ⟨⟨s, _⟩, q, ⟨hq, _⟩, _⟩ ⟨⟨s', _⟩, q', ⟨hq', _⟩, _⟩ ⟨⟩
      obtain rfl : s = s' := eq_of_mem_termsOver (mem_termsOver_of_mem_nearRepresentativesOver hq)
        (mem_termsOver_of_mem_nearRepresentativesOver hq')
      rfl
    exact (ENNReal.tsum_sigma' fun x ↦ size c c' (pair x)).symm.trans_le
      (tsum_comp_le_tsum_of_injective h_injective fun q ↦ size c c' q)
  have h_block (c c' : S.Classes) (s : Ω) : ‖S.amplitudeSum .cut T c s c'‖ₑ ^ 2 ≤
      ∑' Λ, ‖S.amplitudeSum .cut (T ∩ {γ | S.termDisc γ ≠ 0} ∩ link ⁻¹' {Λ}) c s c'‖ₑ ^ 2 +
        .ofReal (S.unipotentCovolume ^ 2) * ∑' q : apartOver c s c', size c c' q :=
    enorm_amplitudeSum_sq_le isStable_remainingTerms hT.subset s
  suffices ENNReal.ofReal (∑ c, ∑ c', ∑ s with s ∈ Ω, ‖S.amplitudeSum .cut T c s c'‖ ^ 2) ≤
      .ofReal ((w + S.identitySecondMoment / S.tailScale ^ 9) * S.unipotentCovolume ^
        2) by
    simp_rw [secondMoment, ← Finset.sum_div]
    rwa [div_le_iff₀ (by positivity), ← ofReal_le_ofReal_iff (by positivity)]
  calc
    _ = ∑ c, ∑ c', ∑' s : Ω, ‖S.amplitudeSum .cut T c s c'‖ₑ ^ 2 := by
      simp (disch := (intros; positivity)) [← sum_subtype_eq_sum_filter, ofReal_sum_of_nonneg]
    _ ≤ linkSecondMoment (T ∩ {γ | S.termDisc γ ≠ 0}) Ω + .ofReal (S.unipotentCovolume ^ 2) *
        ∑ c, ∑ c', ∑' s : Ω, ∑' q : apartOver c s c', size c c' q := by
      grw [h_block]
      simp [linkSecondMoment, sum_add_distrib, mul_sum]
    _ ≤ .ofReal (w * S.unipotentCovolume ^ 2) + .ofReal (S.unipotentCovolume ^ 2) *
        .ofReal (S.identitySecondMoment / S.tailScale ^ 9) := by
      grw [h_blocks, h_linkMoment]
      gcongr
      exact a32_all_cell_sum_termSize_mul_not_inSameLinkClass_le
    _ = _ := by
      rw [add_mul, ofReal_add (by positivity) (by positivity),
        mul_comm (S.identitySecondMoment / _), ofReal_mul (sq_nonneg S.unipotentCovolume)]

open Matrix Complex InnerProductSpace EuclideanSpace Fintype
attribute [local instance low] Fintype.ofFinite
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : Filling E 𝔰}
variable [HasPrimitiveRoot5040 E] [S.IsAdmissible]

omit [HasPrimitiveRoot5040 E] [S.IsAdmissible] in
private theorem terminal_add_le {V : Type*} [NormedAddCommGroup V]
    {A B : S.Classes → S.ResidueGL → S.Classes → V} {Ω : Set S.ResidueGL} :
    S.secondMoment (A+B) Ω ≤ 2*(S.secondMoment A Ω+S.secondMoment B Ω) := by
  have h := sqrt_secondMoment_add_le (S:=S) (A:=A) (B:=B) (Ω:=Ω)
  have h' := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  nlinarith only [h',Real.sq_sqrt (secondMoment_nonneg (A:=A+B) (Ω:=Ω)),
    Real.sq_sqrt (secondMoment_nonneg (A:=A) (Ω:=Ω)),
    Real.sq_sqrt (secondMoment_nonneg (A:=B) (Ω:=Ω)),
    sq_nonneg (√(S.secondMoment A Ω)-√(S.secondMoment B Ω))]

/-- The actual compact block energy on any set costs at most the identity mass. -/
theorem terminal_compact_mass (Ω : Set S.ResidueGL) :
    S.secondMoment (S.amplitudeSum .full (S.ratMiddle E).besselS) Ω ≤ S.identitySecondMoment := by
  classical
  have he (s : S.ResidueGL) :
      hilbertSchmidtNorm (S.besselTranslate s)^2 =
        S.secondMoment (S.amplitudeSum .full (S.ratMiddle E).besselS) {s} := by
    have h_entry (x y : S.Classes × S.BesselCoord) :
        ⟪S.besselTranslate s (.single y 1), .single x 1⟫_ℂ =
          S.amplitudeSum .full (S.ratMiddle E).besselS x.1 s y.1 (x.2,y.2)/S.unipotentCovolume := by
      simp [besselTranslate,inner_single_right]
    rw [hilbertSchmidtNorm_sq_eq_sum_entries (basisFun _ ℂ) (basisFun _ ℂ)]
    simp only [basisFun_apply,h_entry]
    simp [secondMoment,sum_filter,norm_sq_eq,sum_prod_type,Finset.sum_div,div_pow,
      sum_comm (α := S.Classes) (γ := S.BesselCoord)]
  rw [secondMoment_eq_sum_secondMoment_singleton]
  simpa only [he] using S.a32_compact_restricted_sum_le (univ.filter (· ∈ Ω))

/-- All covered nonempty fixers inherit the improved unweighted count for each
rational link. The full Bessel witness is priced separately. -/
theorem terminal_covered_gain (places : Finset (S.chosenPlaces 0))
    (hj : S.CoversFixer #places) (vectors : ∀ w : S.chosenPlaces 0, S.FrameVector w) :
    S.secondMoment (S.amplitudeSum .full Set.univ) (S.fixer places vectors) ≤
      14*(S.fixerPrice⁻¹ ^ #places*S.mainSecondMoment)/S.tailScale := by
  classical
  let Ω : Set S.ResidueGL := (S.fixer places vectors : Set S.ResidueGL)
  let T := S.fixerPrice⁻¹^#places*S.mainSecondMoment
  let z := S.levelPrime 0 ^ #places
  let C := S.tailScale^7*S.mainSecondMoment/(z:ℝ)^𝔰.k
  have ht : 0 < S.tailScale := zero_lt_one.trans_le one_le_tailScale
  have hτ : 1 ≤ S.tailScale := one_le_tailScale
  have hb := S.one_le_b
  have hM := mainSecondMoment_nonneg (S:=S)
  have hI := identitySecondMoment_nonneg (S:=S)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hz : z≠0 := pow_ne_zero _ (S.levelPrime_prime_and_ne 0).1.ne_zero
  have hkf := S.forty_le_k_mul_numInfPlaces
  have hplaces : places.Nonempty := by
    by_contra hn
    rw [Finset.not_nonempty_iff_eq_empty.mp hn] at hj
    have hh : 1 < S.b^(2*Core.numInfPlaces E*𝔰.k) := one_lt_pow₀
      (lt_of_lt_of_le (by norm_num) S.thousand_le_b) (by nlinarith)
    exact hh.not_ge (by simpa [CoversFixer] using hj)
  have hlink := S.a32_linkSecondMoment_meet_tail (Ω:=Ω) hz
    (fun s hs ↦ levelPrime_pow_le_meetNorm_of_mem_partial_fixer hs)
  have hcT : C ≤ T/S.tailScale := by
    apply (le_div_iff₀ ht).mpr
    have hex : (S.b^(2*Core.numInfPlaces E))^𝔰.k = S.tailScale^8 := by
      calc (S.b^(2*Core.numInfPlaces E))^𝔰.k = (S.b^(𝔰.k*Core.numInfPlaces E))^2 := by
             rw [←pow_mul,←pow_mul]; congr 1; ring
           _ = (S.tailScale^4)^2 := by rw [tailScale_pow_four]
           _ = _ := by ring
    calc C*S.tailScale = (S.b^(2*Core.numInfPlaces E)/(z:ℝ))^𝔰.k*S.mainSecondMoment := by
           dsimp only [C]
           rw [div_pow,hex]
           ring
         _ ≤ _ := coversFixer_link_budget places hj
  have hIτ : S.identitySecondMoment ≤ T/S.tailScale := by
    apply (le_div_iff₀ ht).mpr
    calc S.identitySecondMoment*S.tailScale ≤ S.b^(5*(𝔰.k*Core.numInfPlaces E))*S.identitySecondMoment := by
           rw [mul_comm]
           apply mul_le_mul_of_nonneg_right _ hI
           calc S.tailScale ≤ S.tailScale^4 := le_self_pow₀ hτ (by decide)
                _ = _ := tailScale_pow_four
                _ ≤ _ := pow_le_pow_right₀ hb (by omega)
         _ ≤ _ := (pow_mul_identitySecondMoment_le_mul_mainSecondMoment places).trans
           (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
             (inv_anti₀ fixerPrice_pos fixerPrice_le) _) hM)
  have hcut := terminal_cut_le_link_apart hC hlink
  have hap : S.identitySecondMoment/S.tailScale^9 ≤ S.identitySecondMoment :=
    div_le_self hI (one_le_pow₀ hτ)
  have htail := S.secondMoment_sub_cut_le (Ω:=Ω) S.remainingTerms
  have htail0 : (S.b^40)⁻¹*S.identitySecondMoment ≤ S.identitySecondMoment :=
    mul_le_of_le_one_left hI (inv_le_one_of_one_le₀ (one_le_pow₀ hb))
  have hfull := terminal_add_le (S:=S) (Ω:=Ω)
    (A:=S.amplitudeSum .full S.remainingTerms-S.amplitudeSum .cut S.remainingTerms)
    (B:=S.amplitudeSum .cut S.remainingTerms)
  rw [sub_add_cancel] at hfull
  obtain ⟨w,hw⟩ := hplaces
  have he : S.secondMoment (S.amplitudeSum .full (S.ratMiddle E).besselSᶜ) Ω =
      S.secondMoment (S.amplitudeSum .full S.remainingTerms) Ω :=
    sum_congr rfl fun c _ ↦ sum_congr rfl fun c' _ ↦ sum_congr rfl fun s hs ↦ by
      rw [S.a32_vectorFixer_amplitude_eq w (vectors w)
        (mem_fixer.1 (mem_filter.1 hs).2 w hw) .full c c']
  have hadd := terminal_add_le (S:=S) (Ω:=Ω)
    (A:=S.amplitudeSum .full (S.ratMiddle E).besselSᶜ) (B:=S.amplitudeSum .full (S.ratMiddle E).besselS)
  rw [he] at hadd
  change S.secondMoment (S.amplitudeSum .full Set.univ) Ω ≤ 14*T/S.tailScale
  rw [amplitudeSum_eq_inter_compl_add_inter Set.univ (S.ratMiddle E).besselS,
    Set.univ_inter,Set.univ_inter]
  linarith only [hadd, terminal_compact_mass (S:=S) Ω,hfull,htail,htail0,hcut,hap,hcT,hIτ,
    show 14*T/S.tailScale=14*(T/S.tailScale) by ring]

/-- Original source interface, including the redundant pointwise hypothesis. -/
theorem terminal_covered_source
    (places : Finset (S.chosenPlaces 0)) (hj : S.CoversFixer #places)
    (vectors : ∀ w : S.chosenPlaces 0, S.FrameVector w)
    (_h_le : ∀ s : S.ResidueGL, secondMoment (S.amplitudeSum .full Set.univ) {s} ≤ 2*S.sourceDim) :
    secondMoment (S.amplitudeSum .full Set.univ) (S.fixer places vectors) ≤
      (1+4/S.b^4)*(S.fixerPrice⁻¹ ^ #places*S.mainSecondMoment) := by
  have ht : (0:ℝ) < S.tailScale := zero_lt_one.trans_le one_le_tailScale
  have h14 : 14 ≤ S.tailScale := by
    have hs : S.b^1 ≤ S.tailScale := pow_le_tailScale (by
      have h₁ : 0 < 𝔰.n := Nat.succ_pos _
      have h₂ : 0 < Core.numInfPlaces E := NeZero.pos _
      exact Nat.succ_le_of_lt (by positivity))
    simpa only [pow_one] using (le_trans (show (14:ℝ)≤S.b^1 by rw [pow_one]; linarith [S.thousand_le_b]) hs)
  have hnon : 0 ≤ S.fixerPrice⁻¹ ^ #places*S.mainSecondMoment :=
    mul_nonneg (by positivity [fixerPrice_pos (S:=S)]) mainSecondMoment_nonneg
  refine (terminal_covered_gain places hj vectors).trans ?_
  calc _ ≤ S.fixerPrice⁻¹ ^ #places*S.mainSecondMoment := by
         rw [div_le_iff₀ ht, mul_comm _ S.tailScale]
         exact mul_le_mul_of_nonneg_right h14 hnon
       _ ≤ _ := le_mul_of_one_le_left hnon (le_add_of_nonneg_right (by positivity))

end New.Filling
