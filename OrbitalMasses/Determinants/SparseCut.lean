import OrbitalMasses.Determinants.WeightedDense
import OrbitalMasses.Determinants.Integration

noncomputable section
namespace New.Filling
open Matrix NumberField Finset
open scoped Classical
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰)

theorem a35_link_partition (Ω : Set S.ResidueGL) :
    S.a32CanonicalLinkMoment Ω + S.a32CanonicalLinkMoment Ωᶜ =
      S.a32CanonicalLinkMoment Set.univ := by
  unfold a32CanonicalLinkMoment
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro c _
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro c' _
  let g (s : S.ResidueGL) := ENNReal.ofReal
    (∑ l : Fin 𝔰.n, ∑ w : S.chosenPlaces 0, S.a32ActualShallowWeight w l s) *
    ∑' Λ : Submodule E (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex → E),
      ‖S.amplitudeSum .cut ({γ : S.G E | S.termDisc γ ≠ 0} ∩ link ⁻¹' {Λ}) c s c'‖ₑ^2
  change (∑' s : Ω, g s) + (∑' s : ↥(Ωᶜ), g s) = ∑' s : (Set.univ : Set S.ResidueGL), g s
  rw [tsum_univ,tsum_subtype Ω,tsum_subtype Ωᶜ,← ENNReal.tsum_add]
  apply tsum_congr
  intro s
  by_cases hs : s ∈ Ω <;> simp [Set.indicator,hs]

end New.Filling

namespace New.Data
open Matrix Finset Filling Real
open scoped Classical
attribute [local instance low] Fintype.ofFinite
variable {P : Parameters} (D : Data P)

/-- The nonsingular cut cost on sparse residues is the sole unpaid directional
input. Every dense residue has already been paid from the same moment. -/
theorem a35_raw_fourth_of_sparse_cut (z : ℝ) (hz : 0 ≤ z)
    (hbudget : z+1/D.b^7 ≤ D.filling.allcellFourthLinkCap ((499/100:ℝ)*D.f))
    (hwitness : (∑ s : D.filling.ResidueGL with D.filling.JointMinorWitness s, D.residueWeight s) ≤
      (1+(20000001/10000000:ℝ)/D.b^6+4/D.b^15)*D.filling.mainSecondMoment)
    (hsparse : D.filling.a32CanonicalLinkMoment
      {s | (12+3*D.f)*D.shape.k+4520*D.shape.n^4*D.f+2*7 ≤ 20*D.filling.a32MeetingPlaceCount s*D.shape.k}ᶜ ≤
      ENNReal.ofReal (z*D.filling.mainSecondMoment*D.filling.unipotentCovolume^2)) :
    D.RawSupply (5/D.b^4) := by
  let S := D.filling
  have hb : 0 < D.b := S.b_pos
  have hM : 0 ≤ S.mainSecondMoment := mainSecondMoment_nonneg
  have h := add_le_add (S.canonical_dense_meeting_price 7) hsparse
  apply D.a35_raw_fourth_of_cut hwitness
  rw [S.a35_link_partition] at h
  apply h.trans
  have hden : 0 ≤ S.unipotentCovolume^2*S.mainSecondMoment/S.b^7 :=
    div_nonneg (mul_nonneg (sq_nonneg _) hM) (pow_nonneg S.b_pos.le _)
  have hrest : 0 ≤ z*S.mainSecondMoment*S.unipotentCovolume^2 := mul_nonneg (mul_nonneg hz hM) (sq_nonneg _)
  rw [← ENNReal.ofReal_add hden hrest]
  apply ENNReal.ofReal_le_ofReal
  convert mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hbudget hM) (sq_nonneg S.unipotentCovolume) using 1
  change S.unipotentCovolume^2*S.mainSecondMoment/D.b^7 + z*S.mainSecondMoment*S.unipotentCovolume^2 = _
  ring

end New.Data
