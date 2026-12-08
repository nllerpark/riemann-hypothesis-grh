-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.OrbitalGeometry.WeightedSameLinkGeometry
import OrbitalMasses.Determinants.WeightedNonsingularPairInventory

/-! Same-link meet-normalized term-size pricing with the new independent
pair count. Pointwise Gain and analytic orbit/termSize inputs are explicitly
retained; their mathematical independence is not inferred from this module. -/
noncomputable section
namespace New.Filling
open NumberField Matrix Module Fintype ENNReal
open scoped Classical
variable {E : Type} [Field E] [CMType E] [HasPrimitiveRoot5040 E]
  {𝔰 : Shape} (S : Filling E 𝔰) [S.IsAdmissible]

 def a32SameLinkMeetPairs (c c' : S.Classes) (z : ℕ) : Set (S.G E × S.G E) :=
  {q | S.IsNearPairOverAgreeingBlock c c' q ∧ S.InSameLinkClass q.1 q.2 ∧
    ∃s : S.ResidueGL,z≤S.meetNorm s ∧ q.1∈S.termsOver c s c'}

 theorem a32_same_link_meet_termSize_price {c c' : S.Classes} {γ γ' : S.G E}
    {z : ℕ} (hz : z≠0) (hp : (γ,γ')∈S.a32SameLinkMeetPairs c c' z) :
    ENNReal.ofReal (S.termSize c c' γ*S.termSize c c' γ') ≤
      ENNReal.ofReal (S.tailScale^4*S.mainSecondMoment/(z:ℝ)^𝔰.k/S.pairCountScale)*
        ENNReal.ofReal (S.pairDiscriminant c c' γ γ'^𝔰.k)⁻¹ := by
  have hq := hp.1
  obtain ⟨⟨⟨_,hcell⟩,⟨_,hcell'⟩,s,hag,hover,hover'⟩,
    hsame,s',hmeet,hover_s'⟩ := hp
  obtain rfl : s'=s := eq_of_mem_termsOver hover_s' hover
  have hzero : S.linkCorank γ γ'=0 := linkCorank_eq_zero_iff.mpr hsame.2.2
  have htop : 𝔰.ϱ<S.cellRank γ := hcell.lt_iff_termDisc_ne_zero.mpr hsame.1
  have hg : (S.pairDiscriminant c c' γ γ'*(z:ℝ))^2≤
      S.levelGauge (S.cellRank γ) c c' γ*S.levelGauge (S.cellRank γ') c c' γ' := by
    simpa [hzero,htop] using pairDiscriminant_sq_le hag hmeet hover hover' hcell hcell'
  have hr : 𝔰.k-finrank E (commonLink γ γ')=1 := by
    have hh := S.a32_same_link_common_finrank hsame.1 hsame.2.2
    rw [← hh,Nat.add_sub_cancel_left]
  have hh := hq.ofReal_termSize_mul_le (by positivity : (0:ℝ)<z) hg
    (cellRankSecondMoment_le_mainSecondMoment _) (cellRankSecondMoment_le_mainSecondMoment _)
    (le_refl (S.tailScale^(𝔰.k-finrank E (commonLink γ γ')+6)*S.mainSecondMoment/(z:ℝ)^𝔰.k))
  have hτ : 0<S.tailScale := zero_lt_one.trans_le (one_le_tailScale (S:=S))
  have hnp : 0<S.pairCountScale := pairCountScale_pos
  convert hh using 2
  rw [hr]
  congr 1
  field_simp
  ring

 theorem a32_same_link_meet_sum_exact {z : ℕ} (hz : z≠0) :
    (∑c : S.Classes,∑c' : S.Classes,∑'q : S.a32SameLinkMeetPairs c c' z,
      ENNReal.ofReal (S.termSize c c' q.val.1*S.termSize c c' q.val.2)) ≤
      ENNReal.ofReal (S.tailScale^6*S.b^(2260*𝔰.n^4*Core.numInfPlaces E)*
        S.mainSecondMoment/(z:ℝ)^𝔰.k) := by
  let A : ℝ := S.tailScale^4*S.mainSecondMoment/(z:ℝ)^𝔰.k/S.pairCountScale
  have hA : 0≤A := by positivity [mainSecondMoment_nonneg (S:=S),pairCountScale_pos (S:=S)]
  have hincl (c c' : S.Classes) : S.a32SameLinkMeetPairs c c' z⊆S.a32NonsingularCorankOnePairs c c' :=
    fun _ hp=>S.a32_same_link_mem_nonsingular_corank_one hp.1 hp.2.1
  have hsum : (∑c : S.Classes,∑c' : S.Classes,∑'q : S.a32SameLinkMeetPairs c c' z,
      ENNReal.ofReal (S.termSize c c' q.val.1*S.termSize c c' q.val.2)) ≤
      ENNReal.ofReal A*(∑c : S.Classes,∑c' : S.Classes,∑'q : S.a32NonsingularCorankOnePairs c c',
        ENNReal.ofReal (S.pairDiscriminant c c' q.val.1 q.val.2^𝔰.k)⁻¹) := by
    calc
      _ ≤ ∑c : S.Classes,∑c' : S.Classes,∑'q : S.a32SameLinkMeetPairs c c' z,
          ENNReal.ofReal A*ENNReal.ofReal (S.pairDiscriminant c c' q.val.1 q.val.2^𝔰.k)⁻¹ := by
        apply Finset.sum_le_sum
        intro c _
        apply Finset.sum_le_sum
        intro c' _
        exact ENNReal.tsum_le_tsum fun q=>S.a32_same_link_meet_termSize_price hz q.property
      _ = ENNReal.ofReal A*(∑c : S.Classes,∑c' : S.Classes,∑'q : S.a32SameLinkMeetPairs c c' z,
          ENNReal.ofReal (S.pairDiscriminant c c' q.val.1 q.val.2^𝔰.k)⁻¹) := by
        simp only [ENNReal.tsum_mul_left,← Finset.mul_sum]
      _ ≤ _ := by
        gcongr with c _ c' _
        exact ENNReal.tsum_mono_subtype (fun q : S.G E × S.G E=>
          ENNReal.ofReal (S.pairDiscriminant c c' q.1 q.2^𝔰.k)⁻¹) (hincl c c')
  refine hsum.trans ((mul_le_mul' le_rfl S.a32_nonsingular_pairDiscriminant_inv_le_exact).trans_eq ?_)
  rw [← ENNReal.ofReal_mul hA]
  congr 1
  have hnp : S.pairCountScale≠0 := pairCountScale_pos.ne'
  calc
    _ = (S.tailScale^4*S.mainSecondMoment/(z:ℝ)^𝔰.k)*
        (S.tailScale^2*S.b^(2260*𝔰.n^4*Core.numInfPlaces E)) := by
      dsimp only [A]
      rw [mul_assoc S.pairCountScale,← mul_assoc,div_mul_cancel₀ _ hnp]
    _ = _ := by ring

 theorem a32_same_link_meet_sum_tail {z : ℕ} (hz : z≠0) :
    (∑c : S.Classes,∑c' : S.Classes,∑'q : S.a32SameLinkMeetPairs c c' z,
      ENNReal.ofReal (S.termSize c c' q.val.1*S.termSize c c' q.val.2)) ≤
      ENNReal.ofReal (S.tailScale^7*S.mainSecondMoment/(z:ℝ)^𝔰.k) := by
  refine (S.a32_same_link_meet_sum_exact hz).trans (ENNReal.ofReal_le_ofReal ?_)
  have h := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left S.a32_corank_one_pair_coefficient_le_tailScale
      (show 0≤S.tailScale^6 from pow_nonneg S.tailScale_nonneg _))
    (show 0≤S.mainSecondMoment/(z:ℝ)^𝔰.k by positivity [mainSecondMoment_nonneg (S:=S)])
  convert h using 1 <;> ring

end New.Filling
