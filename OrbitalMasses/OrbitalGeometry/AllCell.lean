-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.OrbitalGeometry.WeightedAllCellLinkReduction
import OrbitalMasses.OrbitalGeometry.WeightedSelectedBlockNormalization

noncomputable section
open scoped Classical BigOperators
namespace New.Filling
open Matrix Finset
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰)

/-- Minkowski for the actual covolume-normalized canonical block measure,
valid for any nonnegative weight and including its zero fibers. -/
theorem weighted_sqrt_triangle {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (w : S.ResidueGL → ℝ) (hw : ∀ s, 0 ≤ w s)
    (A B : S.Classes → S.ResidueGL → S.Classes → V) (Ω : Set S.ResidueGL) :
    Real.sqrt (S.a32WeightedSecondMoment w (A+B) Ω) ≤
      Real.sqrt (S.a32WeightedSecondMoment w A Ω) + Real.sqrt (S.a32WeightedSecondMoment w B Ω) := by
  let weight (C : S.Classes → S.ResidueGL → S.Classes → V) :=
    fun (c : S.Classes) (s : S.ResidueGL) (c' : S.Classes) ↦ Real.sqrt (w s) • C c s c'
  have eqm (C : S.Classes → S.ResidueGL → S.Classes → V) :
      S.a32WeightedSecondMoment w C Ω = S.secondMoment (weight C) Ω := by
    simp only [a32WeightedSecondMoment, secondMoment, weight, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (hw _), mul_div_assoc]
  have eqadd : weight (A+B) = weight A + weight B := by
    funext c s c'
    exact smul_add _ _ _
  simp only [eqm,eqadd]
  exact sqrt_secondMoment_add_le

variable [HasPrimitiveRoot5040 E] [S.IsAdmissible]

/-- Unrounded amplitude tail and normalized all-cell apart cost. The only
open block price in this statement is the nonsingular same-link cut square. -/
theorem full_remaining_norm_of_allcell_link (Ω : Set S.ResidueGL) {z : ℝ} (hz : 0 ≤ z)
    (hlink : S.a32CanonicalLinkMoment Ω ≤
      ENNReal.ofReal (z*S.mainSecondMoment*S.unipotentCovolume^2)) :
    Real.sqrt (S.a32WeightedSecondMoment
      (fun s ↦ ∑ l : Fin 𝔰.n, ∑ w : S.chosenPlaces 0, S.a32ActualShallowWeight w l s)
      (S.amplitudeSum .full S.remainingTerms) Ω) ≤
      (Real.sqrt (z+(S.b^(7*𝔰.k))⁻¹) + Real.sqrt ((S.b^(5*𝔰.k+40))⁻¹)) *
        Real.sqrt S.mainSecondMoment := by
  let W (s : S.ResidueGL) := ∑ l : Fin 𝔰.n, ∑ w : S.chosenPlaces 0, S.a32ActualShallowWeight w l s
  have hW (s : S.ResidueGL) : 0 ≤ W s :=
    sum_nonneg fun l _ ↦ sum_nonneg fun w _ ↦ S.a32ActualShallowWeight_nonneg w l s
  have hM : 0 ≤ S.mainSecondMoment := mainSecondMoment_nonneg
  have hb := S.b_pos
  have hC := S.a32_canonical_remaining_secondMoment_le_link (mul_nonneg hz hM) hlink
  have hT := S.a32_actual_weighted_cutoff_tail S.remainingTerms Ω
  have ht := S.weighted_sqrt_triangle W hW (S.amplitudeSum .cut S.remainingTerms)
    (S.amplitudeSum .full S.remainingTerms - S.amplitudeSum .cut S.remainingTerms) Ω
  rw [add_sub_cancel] at ht
  refine ht.trans ((add_le_add (Real.sqrt_le_sqrt hC) (Real.sqrt_le_sqrt hT)).trans_eq ?_)
  rw [show z*S.mainSecondMoment+S.mainSecondMoment/S.b^(7*𝔰.k) =
      (z+(S.b^(7*𝔰.k))⁻¹)*S.mainSecondMoment by ring,
    show S.mainSecondMoment/S.b^(5*𝔰.k+40) =
      (S.b^(5*𝔰.k+40))⁻¹*S.mainSecondMoment by ring,
    Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), add_mul]

/-- The exact normalized cut same-link allowance after the triangle inequality.
No additional singular-sector allowance occurs here. -/
def allcellFourthLinkCap (a : ℝ) : ℝ :=
  (Real.sqrt a/S.b^2-Real.sqrt ((S.b^(5*𝔰.k+40))⁻¹))^2 - (S.b^(7*𝔰.k))⁻¹

theorem full_remaining_fourth_of_allcell_link (Ω : Set S.ResidueGL) {a : ℝ} (ha : 0 ≤ a)
    (hmargin : Real.sqrt ((S.b^(7*𝔰.k))⁻¹) + Real.sqrt ((S.b^(5*𝔰.k+40))⁻¹) ≤
      Real.sqrt a / S.b^2)
    (hlink : S.a32CanonicalLinkMoment Ω ≤
      ENNReal.ofReal (S.allcellFourthLinkCap a * S.mainSecondMoment * S.unipotentCovolume^2)) :
    S.a32WeightedSecondMoment
      (fun s ↦ ∑ l : Fin 𝔰.n, ∑ w : S.chosenPlaces 0, S.a32ActualShallowWeight w l s)
      (S.amplitudeSum .full S.remainingTerms) Ω ≤ a/S.b^4*S.mainSecondMoment := by
  let e := (S.b^(7*𝔰.k))⁻¹
  let t := Real.sqrt ((S.b^(5*𝔰.k+40))⁻¹)
  let s := Real.sqrt a/S.b^2
  have hb := S.b_pos
  have he : 0 ≤ e := by dsimp [e]; positivity
  have hm : Real.sqrt e ≤ s-t := by change Real.sqrt e+t ≤ s at hmargin; linarith
  have hm0 : 0 ≤ s-t := (Real.sqrt_nonneg _).trans hm
  have hcap : 0 ≤ S.allcellFourthLinkCap a := by
    change 0 ≤ (s-t)^2-e
    linarith only [sq_le_sq' (by linarith [Real.sqrt_nonneg e]) hm, Real.sq_sqrt he]
  have h := S.full_remaining_norm_of_allcell_link Ω hcap hlink
  change _ ≤ (Real.sqrt (((s-t)^2-e)+e)+t)*Real.sqrt S.mainSecondMoment at h
  rw [sub_add_cancel,Real.sqrt_sq hm0,sub_add_cancel] at h
  have hsq := (Real.sqrt_le_iff.mp h).2
  have hM : 0 ≤ S.mainSecondMoment := mainSecondMoment_nonneg
  simpa only [s, mul_pow,div_pow,Real.sq_sqrt ha,Real.sq_sqrt hM,
    show (S.b^2)^2=S.b^4 by ring] using hsq

omit [HasPrimitiveRoot5040 E] [S.IsAdmissible] in
/-- A rational fourth-order allowance losing at most six inverse eighteenth
powers in its numerator, for the complete canonical remainder. -/
theorem allcell_fourth_simple_price {a : ℝ} (ha : 1 ≤ a) (ha9 : a ≤ 9) :
    (Real.sqrt ((S.b^(7*𝔰.k))⁻¹) + Real.sqrt ((S.b^(5*𝔰.k+40))⁻¹) ≤ Real.sqrt a / S.b^2) ∧
    (a-6/S.b^18)/S.b^4 ≤ S.allcellFourthLinkCap a := by
  have hb := S.b_pos
  have hb1 := S.one_le_b
  have hk := S.thousand_mul_le_k
  let s := Real.sqrt a / S.b^2
  let c := (S.b^20)⁻¹
  let t := Real.sqrt ((S.b^(5*𝔰.k+40))⁻¹)
  let e := (S.b^(7*𝔰.k))⁻¹
  have c2 : c^2=(S.b^40)⁻¹ := by dsimp [c]; ring
  have c0 : 0 ≤ c := by dsimp [c]; positivity
  have e0 : 0 ≤ e := by dsimp [e]; positivity
  have e2 : e ≤ c^2 := by rw [c2]; exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hb1 (by omega))
  have ht : t ≤ c := by
    apply Real.sqrt_le_iff.mpr ⟨c0,?_⟩
    rw [c2]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hb1 (by omega))
  have ha1 : 1 ≤ Real.sqrt a := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt ha
  have ha3 : Real.sqrt a ≤ 3 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  have hc : 2*c ≤ s := by
    have h18 : 2 ≤ S.b^18 := (S.two_le_b).trans (le_self_pow₀ hb1 (by decide))
    have hpow : S.b^20 = S.b^2*S.b^18 := by ring
    dsimp [c,s]
    rw [hpow]
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_right ha1 (pow_nonneg hb.le 18), h18]
  have hs : Real.sqrt e + t ≤ s := (add_le_add (Real.sqrt_le_iff.mpr ⟨c0,e2⟩) ht).trans (by linarith)
  refine ⟨hs,?_⟩
  change _ ≤ (s-t)^2-e
  have hsq : (s-c)^2 ≤ (s-t)^2 := by
    apply sq_le_sq' <;> linarith
  calc (a-6/S.b^18)/S.b^4 = s^2-2*(3/S.b^2)*c := by
         dsimp [s,c]
         rw [div_pow,Real.sq_sqrt (by linarith : 0 ≤ a)]
         ring
       _ ≤ s^2-2*s*c := by
         have hu : s ≤ 3/S.b^2 := div_le_div_of_nonneg_right ha3 (by positivity)
         nlinarith only [mul_le_mul_of_nonneg_right hu c0]
       _ = (s-c)^2-c^2 := by ring
       _ ≤ _ := sub_le_sub hsq e2

end New.Filling

namespace New.Data
open Matrix InnerProductSpace
variable {P : Parameters} (D : Data P)


end New.Data
