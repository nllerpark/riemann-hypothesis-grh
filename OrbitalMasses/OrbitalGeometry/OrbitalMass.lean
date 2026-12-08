-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.OrbitalGeometry.Orbital

noncomputable section
namespace New.Filling
open NumberField Matrix Finset Fintype Floors Subgroup IntegralPlace MeasureTheory PlaceData
open scoped Classical BigOperators ENNReal
attribute [local instance low] Fintype.ofFinite
variable {E : Type} {𝔰 : Shape} [Field E] [CMType E] [WeilData E]
variable {S : Filling E 𝔰} [S.IsAdmissible] {T : Finset (FinPlace E)} [T.StarStable]
  [P : IntegralPlace (LocProd T)]
variable {F : PlaceData (Fin (𝔰.k - (6 * 𝔰.ϱ + 13))) (S.latticeMiddle (LocProd T))
  (𝔰.ϱ + 1 + 2 * 𝔰.ϱ + 5)} [hT : Fact (S.ideleM⁻¹.val ∈ integralOff T)]
variable (h : S.IsFillingData T F) (d : ∀ w : S.chosenPlaces 0, S.FrameVector w)

include h d

/-- The original compact contribution at the full integral group disintegrates
over the entire two-prime residue product, with the two Haar factors explicit. -/
theorem IsFillingData.compact_full_orbital_eq :
    let K := S.integralGroupAt T
    (∫ x in (K : Set _),
      ‖∫ y in (K : Set _), extendedBesselChar F.levelUnit (y*x*y⁻¹) ∂F.groupMeasure‖^2
        ∂F.groupMeasure) =
      (F.groupMeasure.real K)^2 * F.groupMeasure.real F.congruenceSubgroup *
        ∑ s : S.ResidueGL, ‖S.reducedCharMean s‖^2 := by
  classical
  intro K
  have hfix : S.fixer ∅ d = ⊤ := by ext; simp [mem_fixer]
  have hK : (h.leastFixerGroup ∅ d hT.out).val = K := by
    change ((S.fixer ∅ d).comap S.reduction).map _ = _
    rw [hfix,Subgroup.comap_top,Subgroup.map_top]
    exact range_toPlaces_latticeStabilizer
  have result := h.compact_fixer_orbital ∅ d
  dsimp only at result
  rw [hK,hfix] at result
  convert result using 3
  simp [reducedCharMean, Fintype.expect_eq_sum_div_card, div_eq_inv_mul, Complex.real_smul]

/-- The same identity for the nonnegative lower integral occurring in the definition
of massIntegral. This conversion retains the original, unnormalized Haar measure. -/
theorem IsFillingData.lintegral_compact_full_orbital :
    let K := S.integralGroupAt T
    (∫⁻ x in (K : Set _),
      ‖∫ y in (K : Set _), extendedBesselChar F.levelUnit (y*x*y⁻¹) ∂F.groupMeasure‖ₑ^2
        ∂F.groupMeasure) =
      F.groupMeasure K ^ 2 * F.groupMeasure F.congruenceSubgroup *
        ENNReal.ofReal (∑ s : S.ResidueGL, ‖S.reducedCharMean s‖^2) := by
  intro K
  let a := fun x : (S.latticeMiddle (LocProd T)).G ↦
    ∫ y in (K : Set _), extendedBesselChar F.levelUnit (y*x*y⁻¹) ∂F.groupMeasure
  have hK : F.groupMeasure K < ⊤ := lt_top_iff_ne_top.mpr (h.groupMeasure_ne_top le_rfl)
  let : IsFiniteMeasure (F.groupMeasure.restrict K) := isFiniteMeasure_restrict.2 hK.ne
  have ha : IntegrableOn (fun x ↦ ‖a x‖^2) K F.groupMeasure := by
    refine Integrable.of_bound ?_ ((F.groupMeasure.real K)^2) ?_
    · have hf : StronglyMeasurable (Function.uncurry fun x y : (S.latticeMiddle (LocProd T)).G ↦
          extendedBesselChar F.levelUnit (y*x*y⁻¹)) := by
        apply Continuous.stronglyMeasurable
        unfold Function.uncurry
        exact continuous_extendedBesselChar.comp (by fun_prop)
      exact ((hf.integral_prod_right (ν:=F.groupMeasure.restrict K)).norm.pow 2).aestronglyMeasurable
    · apply Filter.Eventually.of_forall
      intro x
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      gcongr
      exact (norm_setIntegral_le_of_norm_le_const hK (C:=1) (fun _ _ ↦ norm_extendedBesselChar_le_one)).trans_eq (one_mul _)
  have conv := ofReal_integral_eq_lintegral_ofReal ha (Filter.Eventually.of_forall (fun x ↦ sq_nonneg ‖a x‖))
  change (∫⁻ x in (K : Set _), ‖a x‖ₑ^2 ∂F.groupMeasure) = _
  rw [show (∫⁻ x in (K : Set _), ‖a x‖ₑ^2 ∂F.groupMeasure) =
    ENNReal.ofReal (∫ x in (K : Set _), ‖a x‖^2 ∂F.groupMeasure) by
      simpa only [ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm] using conv.symm]
  rw [show (∫ x in (K : Set _), ‖a x‖^2 ∂F.groupMeasure) = _ from h.compact_full_orbital_eq d]
  simp only [Measure.real, ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) ENNReal.toReal_nonneg),
    ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (h.groupMeasure_ne_top unitaryLevel_le_unitaryLevel_one)]
  rfl
end New.Filling

namespace New.Filling
open NumberField Matrix Finset Fintype Floors Subgroup IntegralPlace MeasureTheory PlaceData
open scoped Classical BigOperators ENNReal
attribute [local instance low] Fintype.ofFinite
variable {E : Type} {𝔰 : Shape} [Field E] [CMType E]

/-- A rational margin for the two-prime finite loss and the Haar normalization. -/
theorem normalized_compact_orbital_budget {b : ℝ} (hb : 1000 ≤ b) :
    (1+b⁻¹^6/2) * (1+(b^36)⁻¹)^2 ≤ 1 + (500001/1000000 : ℝ)*b⁻¹^6 := by
  let t := b⁻¹^6
  let e := (b^36)⁻¹
  have hb₁ : 1 ≤ b := by linarith
  have hb₀ : 0 < b := by linarith
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have ht₁ : t ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hb₁)
  have he : 0 ≤ e := by dsimp [e]; positivity
  have he₁ : e ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hb₁)
  have hB : (1000000000 : ℝ) ≤ b^30 := calc
    _ = (1000:ℝ)^3 := by norm_num
    _ ≤ b^3 := pow_le_pow_left₀ (by norm_num) hb _
    _ ≤ b^30 := pow_le_pow_right₀ hb₁ (by decide)
  have hcost : e ≤ t / 1000000000 := by
    change (b^36)⁻¹ ≤ b⁻¹^6 / _
    rw [show 36 = 6 + 30 from rfl, pow_add, mul_inv,inv_pow, div_eq_mul_inv]
    gcongr
  change (1+t/2)*(1+e)^2 ≤ 1+_*t
  have hsq : (1+e)^2 ≤ 1+3*e := by nlinarith [mul_nonneg he (sub_nonneg.mpr he₁)]
  calc (1+t/2)*(1+e)^2 ≤ (1+t/2)*(1+3*e) := by gcongr
    _ ≤ 1 + (500001/1000000:ℝ)*t := by nlinarith [mul_nonneg he (sub_nonneg.mpr ht₁)]

variable [WeilData E] {S : Filling E 𝔰} [S.IsAdmissible] {T : Finset (FinPlace E)} [T.StarStable]
  [P : IntegralPlace (LocProd T)]
variable {F : PlaceData (Fin (𝔰.k - (6 * 𝔰.ϱ + 13))) (S.latticeMiddle (LocProd T))
  (𝔰.ϱ + 1 + 2 * 𝔰.ϱ + 5)} [hT : Fact (S.ideleM⁻¹.val ∈ integralOff T)]
variable (h : S.IsFillingData T F) (d : ∀ w : S.chosenPlaces 0, S.FrameVector w)
include h d

/-- The compact part pays its share of the actual absolute-price inequality before
any estimate on the complement is used. The finite bound holds for all fillings. -/
theorem IsFillingData.compact_full_orbital_le :
    let K := S.integralGroupAt T
    (∫⁻ x in (K : Set _),
      ‖∫ y in (K : Set _), extendedBesselChar F.levelUnit (y*x*y⁻¹) ∂F.groupMeasure‖ₑ^2
        ∂F.groupMeasure) ≤ F.groupMeasure K * F.groupMeasure F.congruenceSubgroup *
          ENNReal.ofReal (1 + (500001/1000000:ℝ)*S.b⁻¹^6) := by
  intro K
  have he (i : Fin 2) : ∑ t, ‖S.reducedCharMean (Pi.mulSingle i t)‖^2 ≤ 1 + (S.b^36)⁻¹ :=
    by linarith only [S.a32_independent_primeSlice i]
  have henergy : ∑ t : S.ResidueGL, ‖S.reducedCharMean t‖^2 ≤ (1+(S.b^36)⁻¹)^2 := by
    rw [S.two_level_energy,Fin.prod_univ_two,pow_two]
    exact mul_le_mul (he 0) (he 1) (by positivity) (by have hb := S.one_le_b; positivity)
  obtain ⟨_,hbox,_⟩ := h.volume_le_and_boxSet_closePairs_positions_eq
  have hvol : F.groupMeasure K ≤ ENNReal.ofReal (1+S.b⁻¹^6/2) := by
    change F.groupMeasure (unitaryLevel P.integers 1 (S.latticeMiddle (LocProd T)).splitGram : Set _) ≤ _
    rw [←hbox]
    refine h.groupMeasure_boxSet_le.trans (ENNReal.ofReal_le_ofReal ?_)
    have hhalf := S.half_pow_le_inv_pow_six
    change 1+(2:ℝ)⁻¹^(𝔰.ϱ+1) ≤ _
    rw [pow_succ]
    linarith
  rw [h.lintegral_compact_full_orbital d]
  have hb : 0 < S.b := lt_of_lt_of_le zero_lt_one S.one_le_b
  calc _ = F.groupMeasure K * F.groupMeasure F.congruenceSubgroup *
        (F.groupMeasure K * ENNReal.ofReal (∑ s : S.ResidueGL, ‖S.reducedCharMean s‖^2)) := by ring
    _ ≤ F.groupMeasure K * F.groupMeasure F.congruenceSubgroup *
        (ENNReal.ofReal (1+S.b⁻¹^6/2) * ENNReal.ofReal ((1+(S.b^36)⁻¹)^2)) := by
          gcongr
    _ ≤ _ := by
      rw [←ENNReal.ofReal_mul (by positivity)]
      gcongr
      exact normalized_compact_orbital_budget S.thousand_le_b

end New.Filling
