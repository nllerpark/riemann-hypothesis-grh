-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
/-
Adapted material and project-specific additions.
Upstream proof: Levent Alpöge. Readable edition: Copyright 2026 Anthropic, PBC.
Modifications and original contributions: Copyright (c) 2026 Park Junhu.
SPDX-License-Identifier: Apache-2.0
Source details and retained third-party credits: FILE_PROVENANCE_MANIFEST.tsv and ATTRIBUTION.md.
-/
import OrbitalMasses.OrbitalGeometry.WeightedSameLinkPrice

/-! Exact link-block injection interface extracted from the established source
structural argument. The numerical same-link supplier is not used. The analytic
amplitude-to-orbit envelope remains an explicit transitive input. -/
noncomputable section
namespace New.Filling
open NumberField Matrix Module Fintype ENNReal Finset
open scoped Classical
variable {E : Type} [Field E] [CMType E] [HasPrimitiveRoot5040 E]
  {𝔰 : Shape} (S : Filling E 𝔰) [S.IsAdmissible]

 theorem a32_linkSecondMoment_le_same_link_size_sum {Ω : Set S.ResidueGL} {z : ℕ}
    (h_meet : ∀s∈Ω,z≤S.meetNorm s) :
    S.linkSecondMoment {γ : S.G E | S.termDisc γ≠0} Ω ≤
      ENNReal.ofReal (S.unipotentCovolume^2)*
        (∑c : S.Classes,∑c' : S.Classes,∑'q : S.a32SameLinkMeetPairs c c' z,
          ENNReal.ofReal (S.termSize c c' q.val.1*S.termSize c c' q.val.2)) := by
  -- The square of the block of one link is bounded by pairs of near representatives in the same
  -- link class.
  let Link : Type := Submodule E (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex → E)
  let terms (Λ : Link) : Set (S.G E) := {γ : S.G E | S.termDisc γ ≠ 0} ∩ link ⁻¹' {Λ}
  have h_stable (Λ : Link) : S.IsStable (terms Λ) := by
    intro u hu u' hu' γ
    simp [terms, frameDisc_frameGram_inv_mul_mul_of_mem_besselU hu hu',
      link_inv_mul_mul_of_mem_besselU hu hu']
  have h_sub (Λ : Link) : terms Λ ⊆ S.remainingTerms := fun γ ⟨h_disc, _⟩ ↦ .inl h_disc
  let nearRepsInLink (c c' : S.Classes) (p : Ω × Link) : Set (S.G E) :=
    S.nearRepresentativesOver (terms p.2) c p.1 c'
  let sameLinkPairs (c c' : S.Classes) : Set (S.G E × S.G E) :=
    {q : S.G E × S.G E | S.IsNearPairOverAgreeingBlock c c' q ∧ S.InSameLinkClass q.1 q.2 ∧
      ∃ s : S.ResidueGL, z ≤ S.meetNorm s ∧ q.1 ∈ S.termsOver c s c'}
  let size (c c' : S.Classes) (q : S.G E × S.G E) : ℝ≥0∞ :=
    .ofReal (S.termSize c c' q.1 * S.termSize c c' q.2)
  have h_mem {c c' : S.Classes} (p : Ω × Link) (q q' : nearRepsInLink c c' p) :
      (q.val, q'.val) ∈ sameLinkPairs c c' := by
    obtain ⟨⟨s, hs⟩, Λ⟩ := p
    obtain ⟨γ, hγ⟩ := q
    obtain ⟨γ', hγ'⟩ := q'
    obtain ⟨h_disc : S.termDisc γ ≠ 0, h_link : link γ = Λ⟩ := mem_of_mem_nearRepresentativesOver hγ
    obtain ⟨h_disc' : S.termDisc γ' ≠ 0, h_link' : link γ' = Λ⟩ :=
      mem_of_mem_nearRepresentativesOver hγ'
    have h_pair : S.IsNearPairOverAgreeingBlock c c' (γ, γ') :=
      isNearPairOverAgreeingBlock_of_mem_nearRepresentativesOver hγ hγ'
    have h_class : S.InSameLinkClass γ γ' := ⟨h_disc, h_disc', h_link.trans h_link'.symm⟩
    exact ⟨h_pair, h_class, s, h_meet s hs, mem_termsOver_of_mem_nearRepresentativesOver hγ⟩
  have h_blocks (c c' : S.Classes) :
      ∑' (s : Ω) (Λ : Link), ‖S.amplitudeSum .cut (terms Λ) c s c'‖ₑ ^ 2 ≤
        .ofReal (S.unipotentCovolume ^ 2) * ∑' q : sameLinkPairs c c', size c c' q := by
    -- A pair of terms determines its `s` and its link.
    let pair (x : Σ p : Ω × Link, nearRepsInLink c c' p × nearRepsInLink c c' p) :
        sameLinkPairs c c' :=
      ⟨(x.2.1, x.2.2), h_mem x.1 x.2.1 x.2.2⟩
    have h_injective : pair.Injective := by
      rintro ⟨⟨⟨s, _⟩, Λ⟩, ⟨q, hq⟩, q', _⟩ ⟨⟨⟨s', _⟩, Λ'⟩, ⟨_, hq'⟩, _, _⟩ ⟨⟩
      obtain rfl : s = s' := eq_of_mem_termsOver (mem_termsOver_of_mem_nearRepresentativesOver hq)
        (mem_termsOver_of_mem_nearRepresentativesOver hq')
      obtain ⟨-, h_link : link q = Λ⟩ := mem_of_mem_nearRepresentativesOver hq
      obtain ⟨-, h_link' : link q = Λ'⟩ := mem_of_mem_nearRepresentativesOver hq'
      obtain rfl : Λ = Λ' := h_link.symm.trans h_link'
      rfl
    calc
      _ = ∑' p : Ω × Link, ‖S.amplitudeSum .cut (terms p.2) c p.1 c'‖ₑ ^ 2 :=
        ENNReal.tsum_prod.symm
      _ ≤ ∑' (p : Ω × Link) (q : nearRepsInLink c c' p × nearRepsInLink c c' p),
          .ofReal (S.unipotentCovolume ^ 2) * size c c' (q.1, q.2) :=
        ENNReal.tsum_le_tsum fun p ↦ (sq _).trans_le
          (enorm_amplitudeSum_mul_le (h_stable p.2) (h_stable p.2) (h_sub p.2) (h_sub p.2))
      _ = ∑' x, .ofReal (S.unipotentCovolume ^ 2) * size c c' (pair x) :=
        (ENNReal.tsum_sigma' fun x ↦ .ofReal (S.unipotentCovolume ^ 2) * size c c' (pair x)).symm
      _ ≤ ∑' q : sameLinkPairs c c', .ofReal (S.unipotentCovolume ^ 2) * size c c' q :=
        tsum_comp_le_tsum_of_injective h_injective fun q ↦
          .ofReal (S.unipotentCovolume ^ 2) * size c c' q
      _ = _ := ENNReal.tsum_mul_left
  calc
    _ = ∑ c : S.Classes, ∑ c' : S.Classes,
        ∑' (s : Ω) (Λ : Link), ‖S.amplitudeSum .cut (terms Λ) c s c'‖ₑ ^ 2 := by
      simp only [linkSecondMoment, tsum_fintype (β := S.Classes), terms, Link]
    _ ≤ .ofReal (S.unipotentCovolume ^ 2) *
        ∑ c : S.Classes, ∑ c' : S.Classes, ∑' q : sameLinkPairs c c', size c c' q := by
      grw [h_blocks]
      simp only [mul_sum, le_refl]

end New.Filling
