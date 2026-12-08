-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.OrbitalGeometry.AllCell
import OrbitalMasses.OrbitalGeometry.WeightedMeetEnvelopeFloor

noncomputable section
namespace New.Filling
open NumberField Matrix Module Fintype ENNReal Finset
open scoped Classical
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰)

abbrev shallowWeight (s : S.ResidueGL) : ℝ :=
  ∑ l : Fin 𝔰.n, ∑ w : S.chosenPlaces 0, S.a32ActualShallowWeight w l s

variable [HasPrimitiveRoot5040 E] [S.IsAdmissible]

omit [HasPrimitiveRoot5040 E] [S.IsAdmissible] in
private theorem stable_link (Λ : Submodule E (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex → E)) :
    S.IsStable (S.termsOfLink Λ) := by
  intro u hu u' hu' γ
  simp [termsOfLink, frameDisc_frameGram_inv_mul_mul_of_mem_besselU hu hu',
    link_inv_mul_mul_of_mem_besselU hu hu']

private theorem cancel_inventory (v J τ M C D : ℝ) (hc : C ≠ 0) :
    v*(J*τ^4*M/C)*(C*τ^2*D) = v*(J*τ^6*D*M) := by
  field_simp

/-- Keep the weight and the full meet norm of the same residue until after the
near-pair injection. The result charges the entire union against one lattice inventory. -/
theorem weighted_link_meet_price (Ω : Set S.ResidueGL) {J : ℝ} (hJ : 0 ≤ J)
    (hW : ∀ s ∈ Ω, S.Agrees s → S.shallowWeight s ≤ J*(S.meetNorm s : ℝ)^𝔰.k) :
    S.a32CanonicalLinkMoment Ω ≤ ENNReal.ofReal (S.unipotentCovolume^2 *
      (J*S.tailScale^6*S.b^(2260*𝔰.n^4*Core.numInfPlaces E)*S.mainSecondMoment)) := by
  let W := S.shallowWeight
  let ν := S.unipotentCovolume
  let Link := Submodule E (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex → E)
  let near (c c' : S.Classes) (p : Ω × Link) :=
    S.nearRepresentativesOver (S.termsOfLink p.2) c p.1 c'
  let a := J*S.tailScale^4*S.mainSecondMoment/S.pairCountScale
  have hcount : 0 < S.pairCountScale := pairCountScale_pos
  have hM : 0 ≤ S.mainSecondMoment := mainSecondMoment_nonneg
  have hτ : 0 ≤ S.tailScale := S.tailScale_nonneg
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hsub (Λ : Link) : S.termsOfLink Λ ⊆ S.remainingTerms := fun _ h ↦ Or.inl h.1
  let size (c c' : S.Classes) (q : S.G E × S.G E) := ENNReal.ofReal (S.termSize c c' q.1*S.termSize c c' q.2)
  let disc (c c' : S.Classes) (q : S.G E × S.G E) := ENNReal.ofReal (S.pairDiscriminant c c' q.1 q.2^𝔰.k)⁻¹
  have hpair {c c' : S.Classes} {p : Ω × Link} (x y : near c c' p) :
      (x.val,y.val) ∈ S.a32SameLinkMeetPairs c c' (S.meetNorm p.1) := by
    obtain ⟨hd,hL⟩ := mem_of_mem_nearRepresentativesOver x.prop
    obtain ⟨hd',hL'⟩ := mem_of_mem_nearRepresentativesOver y.prop
    exact ⟨isNearPairOverAgreeingBlock_of_mem_nearRepresentativesOver x.prop y.prop,
      ⟨hd,hd',hL.trans hL'.symm⟩,p.1,le_rfl,mem_termsOver_of_mem_nearRepresentativesOver x.prop⟩
  have hblocks (c c' : S.Classes) :
      (∑' (s : Ω), ENNReal.ofReal (W s) * ∑' Λ : Link, ‖S.amplitudeSum .cut (S.termsOfLink Λ) c s c'‖ₑ^2) ≤
      (ENNReal.ofReal (ν^2)*ENNReal.ofReal a) * ∑' q : S.a32NonsingularCorankOnePairs c c', disc c c' q := by
    let pair (x : Σ p : Ω × Link, (near c c' p) × (near c c' p)) :
        S.a32NonsingularCorankOnePairs c c' :=
      ⟨(x.2.1,x.2.2), S.a32_same_link_mem_nonsingular_corank_one
          (hpair x.2.1 x.2.2).1 (hpair x.2.1 x.2.2).2.1⟩
    have hinj : pair.Injective := by
      rintro ⟨⟨⟨s,_⟩,Λ⟩,⟨x,hx⟩,y,_⟩ ⟨⟨⟨s',_⟩,Λ'⟩,⟨_,hx'⟩,_,_⟩ ⟨⟩
      obtain rfl : s=s' := eq_of_mem_termsOver (mem_termsOver_of_mem_nearRepresentativesOver hx)
        (mem_termsOver_of_mem_nearRepresentativesOver hx')
      obtain ⟨-,hL⟩ : x ∈ S.termsOfLink Λ := mem_of_mem_nearRepresentativesOver hx
      obtain ⟨-,hL'⟩ : x ∈ S.termsOfLink Λ' := mem_of_mem_nearRepresentativesOver hx'
      obtain rfl : Λ=Λ' := hL.symm.trans hL'
      rfl
    have hterm (p : Ω × Link) (x : near c c' p × near c c' p) :
        ENNReal.ofReal (W p.1) * size c c' (x.1,x.2) ≤ ENNReal.ofReal a * disc c c' (x.1,x.2) := by
      have hz : 0 < S.meetNorm p.1 := zero_lt_one.trans_le (S.one_le_meetNorm _)
      have hzw : 0 < (S.meetNorm p.1 : ℝ)^𝔰.k := by positivity
      have hag := (hpair x.1 x.2).1
      obtain ⟨_,_,s,hs,hx,_⟩ := hag
      have heq : s=(p.1 : S.ResidueGL) := eq_of_mem_termsOver hx (mem_termsOver_of_mem_nearRepresentativesOver x.1.prop)
      subst s
      have price : W p.1 ≤ J*(S.meetNorm p.1 : ℝ)^𝔰.k := hW _ p.1.prop hs
      have hmul : W p.1*(S.tailScale^4*S.mainSecondMoment/(S.meetNorm p.1 : ℝ)^𝔰.k/S.pairCountScale) ≤ a := by
        calc _ ≤ (J*(S.meetNorm p.1 : ℝ)^𝔰.k)*(S.tailScale^4*S.mainSecondMoment/(S.meetNorm p.1 : ℝ)^𝔰.k/S.pairCountScale) :=
                   mul_le_mul_of_nonneg_right price (by positivity)
             _ = _ := by dsimp [a]; field_simp
      have hnon : 0 ≤ W p.1 := sum_nonneg fun l _ ↦ sum_nonneg fun w _ ↦ S.a32ActualShallowWeight_nonneg w l _
      refine (mul_le_mul' le_rfl (S.a32_same_link_meet_termSize_price hz.ne' (hpair x.1 x.2))).trans ?_
      rw [←mul_assoc, ←ofReal_mul hnon]
      exact mul_le_mul' (ofReal_le_ofReal hmul) le_rfl
    calc
      _ = ∑' p : Ω × Link, ENNReal.ofReal (W p.1) * ‖S.amplitudeSum .cut (S.termsOfLink p.2) c p.1 c'‖ₑ^2 := by
        simp_rw [← ENNReal.tsum_mul_left]
        exact ENNReal.tsum_prod.symm
      _ ≤ ∑' (p : Ω × Link) (x : near c c' p × near c c' p), (ENNReal.ofReal (ν^2)*ENNReal.ofReal a)*disc c c' (x.1,x.2) := by
        apply ENNReal.tsum_le_tsum
        intro p
        have h := (sq _).trans_le (enorm_amplitudeSum_mul_le (S.stable_link p.2) (S.stable_link p.2)
          (hsub p.2) (hsub p.2) (s:=p.1.val) (c:=c) (c':=c'))
        refine (mul_le_mul' le_rfl h).trans ?_
        rw [←ENNReal.tsum_mul_left]
        apply ENNReal.tsum_le_tsum
        intro x
        change _ * (_ * size c c' (x.1,x.2)) ≤ _
        rw [mul_left_comm, mul_assoc]
        exact mul_le_mul' le_rfl (hterm p x)
      _ = ∑' x, (ENNReal.ofReal (ν^2)*ENNReal.ofReal a)*disc c c' (pair x) :=
        (ENNReal.tsum_sigma' fun x ↦ (ENNReal.ofReal (ν^2)*ENNReal.ofReal a)*disc c c' (pair x)).symm
      _ ≤ _ := (tsum_comp_le_tsum_of_injective hinj fun q ↦
        (ENNReal.ofReal (ν^2)*ENNReal.ofReal a)*disc c c' q).trans_eq ENNReal.tsum_mul_left
  calc
    _ ≤ (ENNReal.ofReal (ν^2)*ENNReal.ofReal a) * (∑ c : S.Classes, ∑ c' : S.Classes,
          ∑' q : S.a32NonsingularCorankOnePairs c c', disc c c' q) := by
      unfold a32CanonicalLinkMoment
      simp only [mul_sum]
      exact sum_le_sum fun c _ ↦ sum_le_sum fun c' _ ↦ hblocks c c'
    _ ≤ _ := mul_le_mul' le_rfl S.a32_nonsingular_pairDiscriminant_inv_le_exact
    _ = _ := by
      rw [←ofReal_mul (sq_nonneg _),←ofReal_mul (mul_nonneg (sq_nonneg _) ha)]
      congr 1
      exact cancel_inventory _ _ _ _ _ _ hcount.ne'

end New.Filling
