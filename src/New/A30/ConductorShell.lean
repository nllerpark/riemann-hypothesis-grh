/-
Adapted material and project-specific additions.
Upstream proof: Levent Alpöge. Readable edition: Copyright 2026 Anthropic, PBC.
Modifications and original contributions: Copyright (c) 2026 Park Junhu.
SPDX-License-Identifier: Apache-2.0
Source details and retained third-party credits: FILE_PROVENANCE_MANIFEST.tsv and ATTRIBUTION.md.
-/
import New.A30.SourceTracePrice

/-! Sharpening the shared adelic shell estimate by keeping its conductor
and separating the finite identity term. The disjoint-coset unfolding below
adapts the reduction in New.Spanning.Unfolding.Moments. -/
noncomputable section
namespace New.Filling
open NumberField Pi MeasureTheory Floors IntegralPlace Finset ENNReal Complex
open scoped Classical BigOperators
variable {E : Type} [Field E] [CMType E] [WeilData E] {𝔰 : Shape}
  (S : Filling E 𝔰) [ok : S.IsAdmissible]
lemma sum_sq_norm_integral_extendedBesselChar_conductor {T : Finset (FinPlace E)} [T.StarStable]
    [Fact (S.ideleM⁻¹.val ∈ integralOff T)] (hT : T ⊆ S.chosenPlacesAndConj)
    [hInt : IntegralPlace (LocProd T)]
    {F : PlaceData (Fin (𝔰.k - (6 * 𝔰.ϱ + 13))) (S.latticeMiddle (LocProd T)) (𝔰.ϱ + 1 + 2 * 𝔰.ϱ +
      5)}
    (hF : S.IsFillingData T F) {ι : Type*} [Fintype ι] {σ : ι → S.latticeStabilizer}
    (hσ : Function.Injective fun s : ι ↦ S.reduction (σ s)) :
    ∑ s : ι,
        ‖∫ y : (S.latticeMiddle (LocProd T)).G
            in unitaryLevel hInt.integers 1 (S.latticeMiddle (LocProd T)).splitGram,
          extendedBesselChar F.levelUnit (y * S.toPlaces T (σ s) * y⁻¹) ∂F.groupMeasure‖ ^ 2 ≤
      (1+(2/S.b^9)^𝔰.n) * F.groupMeasure.real
        (unitaryLevel hInt.integers 1 (S.latticeMiddle (LocProd T)).splitGram) ^ 2 := by
  set K : Subgroup (U (S.latticeMiddle (LocProd T)).splitGram) :=
    unitaryLevel hInt.integers 1 (S.latticeMiddle (LocProd T)).splitGram
  let a (z : (S.latticeMiddle (LocProd T)).G) : ℂ := ∫ y in K,
    extendedBesselChar F.levelUnit (y * z * y⁻¹) ∂F.groupMeasure
  -- `a` is constant on the cosets `C s = σ(s) K(M)`: `K` normalises `K(M)`, and `χ_M` is right
  -- invariant under `K(M)`.
  let C (s : ι) : Set (U (S.latticeMiddle (LocProd T)).splitGram) :=
    ((S.toPlaces T (σ s))⁻¹ * ·) ⁻¹' F.congruenceSubgroup
  have hC_meas (s : ι) : MeasurableSet (C s) := measurable_const_mul _ measurableSet_unitaryLevel
  have ha_const (s : ι) : ∀ z ∈ C s, a z = a (S.toPlaces T (σ s)) := fun z hz ↦
    setIntegral_congr_fun measurableSet_unitaryLevel fun y hy ↦ by
      simpa using extendedBesselChar_mul_of_mem_unitaryLevel (y := y * S.toPlaces T (σ s) * y⁻¹)
        (conj_mem_unitaryLevel hy hz)
  -- The cosets are disjoint, since the `σ s` have different reductions.
  have hC_disj : Pairwise (Function.onFun Disjoint C) := by
    intro s t hst
    refine Set.disjoint_left.mpr fun z hs ht ↦ hst <| hσ <| ?_
    simpa [← hF.reduction_eq_iff, eq_comm] using div_mem hs.out ht.out
  -- The integral of `|a|²` over these cosets is at most `massIntegral K = ∫ |a|²`; bound this by
  -- `IsLargeLatticeData.massIntegral_le_main_add_error` with `Q = b^9`, and by
  -- `2⁻¹ ^ n ≤ groupMeasure(K)`.
  let ε : ℝ := (2/S.b^9)^𝔰.n
  let Q := ENNReal.ofReal (S.b^9)
  have hb := S.thousand_le_b
  have hb0 : 0 < S.b := by linarith
  have hQ := S.volume_integers_diff_intUnits_le (P:=hInt) hT
  have hprice : Q⁻¹ ^ 𝔰.n ≤ F.groupMeasure K * ENNReal.ofReal ε := by
    have hk := hF.inv_two_pow_le_groupMeasure hQ
    apply le_trans (b := (2:ℝ≥0∞)⁻¹^𝔰.n * ENNReal.ofReal ε) _ (by simpa [K,mul_comm] using mul_le_mul_right hk (ENNReal.ofReal ε))
    have hreal : (S.b^9)⁻¹^𝔰.n = (2:ℝ)⁻¹^𝔰.n * ε := by
      dsimp [ε]
      rw [←mul_pow]
      ring
    have he := congrArg ENNReal.ofReal hreal
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (2:ℝ)⁻¹^𝔰.n),
      ENNReal.ofReal_pow (by positivity : 0 ≤ (S.b^9)⁻¹),
      ENNReal.ofReal_pow (by norm_num : 0 ≤ (2:ℝ)⁻¹),
      ENNReal.ofReal_inv_of_pos (pow_pos hb0 9),
      ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ)<2)] at he
    simpa only [Q, ENNReal.ofReal_ofNat] using he.le
  have h_lintegral :
      (∑ s : ι, ‖a (S.toPlaces T (σ s))‖ₑ ^ 2) * F.groupMeasure F.congruenceSubgroup ≤
        (1+ENNReal.ofReal ε) * F.groupMeasure K ^ 2 * F.groupMeasure F.congruenceSubgroup := by
    have h_coset (s : ι) : ∫⁻ z in C s, ‖a z‖ₑ ^ 2 ∂F.groupMeasure =
        ‖a (S.toPlaces T (σ s))‖ₑ ^ 2 * F.groupMeasure F.congruenceSubgroup := by
      rw [setLIntegral_congr_fun (hC_meas s) fun z hz ↦ by rw [ha_const s z hz]]
      simp [C]
    have h_rank : 𝔰.n + 2 * 10 ^ 9 * 𝔰.n ^ 4 ≤ 𝔰.k := by
      grind [S.pow_chain, Nat.le_self_pow (n := 4) (by norm_num) 𝔰.n]
    calc (∑ s : ι, ‖a (S.toPlaces T (σ s))‖ₑ ^ 2) * F.groupMeasure F.congruenceSubgroup
        = ∑' s : ι, ∫⁻ z in C s, ‖a z‖ₑ ^ 2 ∂F.groupMeasure := by
          simp only [h_coset, sum_mul, tsum_fintype]
      _ = ∫⁻ z in ⋃ s, C s, ‖a z‖ₑ ^ 2 ∂F.groupMeasure := (lintegral_iUnion hC_meas hC_disj _).symm
      _ ≤ F.massIntegral K := setLIntegral_le_lintegral ..
      _ ≤ F.groupMeasure K * F.groupMeasure F.congruenceSubgroup * (F.groupMeasure K + Q⁻¹ ^ 𝔰.n) :=
          hF.massIntegral_le_main_add_error ⟨_, unitaryLevel_le_unitaryLevel_one, le_rfl⟩ hQ.1
            (fun c hc hi ↦ (IsLargeLatticeData.modulus_le_volume_nonunits c hc hi).trans hQ.2) h_rank
      _ ≤ (1+ENNReal.ofReal ε) * F.groupMeasure K ^ 2 * F.groupMeasure F.congruenceSubgroup := by
          grw [hprice]
          exact le_of_eq (by ring)
  -- Pass to real numbers and cancel `groupMeasure(K(M)) > 0`.
  have h_pos : 0 < F.groupMeasure.real F.congruenceSubgroup :=
    toReal_pos ((unitaryLevel_open_compact.1 (g := F.levelUnit)).measure_ne_zero _ (by simp))
      (hF.groupMeasure_ne_top unitaryLevel_le_unitaryLevel_one)
  refine le_of_mul_le_mul_right ?_ h_pos
  simpa [toReal_sum, Measure.real, ENNReal.toReal_add, ε, ENNReal.toReal_ofReal (by positivity : 0 ≤ (2 / S.b ^ 9) ^ 𝔰.n)] using
    toReal_mono (by simp [mul_eq_top, K, hF.groupMeasure_ne_top unitaryLevel_le_unitaryLevel_one])
      h_lintegral

theorem sum_norm_reducedCharMean_sq_conductor :
    ∑ s : S.ResidueGL, ‖S.reducedCharMean s‖ ^ 2 ≤ 1+(2/S.b^9)^𝔰.n := by
  -- Work at the set `T` of the chosen places and their conjugates, with a lift `σ s` of each `s`.
  choose σ hσ using ok.reduction_surjective
  let T : Finset (FinPlace E) := S.chosenPlacesAndConj
  have : T.StarStable := by
    refine ⟨fun w hw ↦ ?_⟩
    obtain ⟨i, s, hs, rfl | rfl⟩ := mem_chosenPlacesAndConj.1 hw
    · exact mem_chosenPlacesAndConj.2 ⟨i, w, hs, .inr rfl⟩
    · exact mem_chosenPlacesAndConj.2 ⟨i, s, hs, .inl (star_star s)⟩
  have hT_mem (i : Fin 2) (w : S.chosenPlaces i) : w.val ∈ T ∧ star w.val ∈ T :=
    ⟨mem_chosenPlacesAndConj.2 ⟨i, w, w.prop, .inl rfl⟩,
      mem_chosenPlacesAndConj.2 ⟨i, w, w.prop, .inr rfl⟩⟩
  have : Fact (S.ideleM⁻¹.val ∈ integralOff T) := ⟨S.inv_ideleM_mem_integralOff hT_mem⟩
  -- The product of the completions at `T` has a large lattice datum `F` of modulus `M`.
  obtain ⟨hInt, F, hF⟩ := S.exists_isFillingData T
  set K : Subgroup (U (S.latticeMiddle (LocProd T)).splitGram) :=
    unitaryLevel hInt.integers 1 (S.latticeMiddle (LocProd T)).splitGram
  have hK_pos : 0 < F.groupMeasure.real K :=
    toReal_pos ((unitaryLevel_open_compact.1 (g := 1)).measure_ne_zero _ (by simp))
      (hF.groupMeasure_ne_top unitaryLevel_le_unitaryLevel_one)
  -- The integrals in `sum_sq_norm_integral_extendedBesselChar_conjugate_le` are the measure of `K`
  -- times `ψ_U^♮(s)`.
  have h_sq : F.groupMeasure.real K ^ 2 * ∑ s, ‖S.reducedCharMean s‖ ^ 2 ≤
      F.groupMeasure.real K ^ 2 * (1+(2/S.b^9)^𝔰.n) := by
    have h_inj : Function.Injective fun s : S.ResidueGL ↦ S.reduction (σ s) := fun s t hst ↦ by
      simpa [hσ] using hst
    simpa only [S.integral_extendedBesselChar_conj_eq hF, hσ,
      norm_smul_of_nonneg measureReal_nonneg, mul_pow,
      ← mul_sum, mul_comm (1+(2/S.b^9)^𝔰.n : ℝ)] using S.sum_sq_norm_integral_extendedBesselChar_conductor
        (T := T) subset_rfl hF h_inj
  exact le_of_mul_le_mul_left h_sq (pow_pos hK_pos 2)

end New.Filling
