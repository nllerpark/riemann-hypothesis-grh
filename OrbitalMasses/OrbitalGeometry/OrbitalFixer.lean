import OrbitalMasses.OrbitalGeometry.OrbitalMass

noncomputable section
namespace New.Filling
open NumberField Matrix Finset Fintype Floors Subgroup IntegralPlace MeasureTheory PlaceData
open scoped ENNReal Classical
variable {E : Type} {𝔰 : Shape} [Field E] [CMType E]
  {S : Filling E 𝔰} {T : Finset (FinPlace E)} [T.StarStable]
  {P : IntegralPlace (LocProd T)}
  {F : PlaceData (Fin (𝔰.k - (6*𝔰.ϱ+13))) (S.latticeMiddle (LocProd T)) (𝔰.ϱ+1+2*𝔰.ϱ+5)}
  (h : S.IsFillingData T F) (w : S.chosenPlaces 0) (d : S.FrameVector w)

abbrev integralProjection (S : Filling E 𝔰) (T : Finset (FinPlace E)) [T.StarStable] :=
  (S.toPlaces T).comp S.latticeStabilizer.subtype

/-- Image of the actual one-direction fixer, in either orientation. -/
def canonicalPairFixer (S : Filling E 𝔰) (T : Finset (FinPlace E)) [T.StarStable]
    (w : S.chosenPlaces 0) (d : S.FrameVector w) :=
  ((S.vectorFixer w d).comap S.reduction).map (S.integralProjection T)

include h in
private theorem pair_congruence (hw : (w : FinPlace E) ∈ T) :
    F.congruenceSubgroup.comap (S.integralProjection T) ≤ (S.vectorFixer w d).comap S.reduction := by
  intro k hk
  have h1 : S.reduction k 0 w = 1 := h.reduction_eq_one hw hk
  simp [vectorFixer,h1]

include h in
theorem IsFillingData.canonicalPairFixer_comap (hw : (w : FinPlace E) ∈ T) :
    (S.canonicalPairFixer T w d).comap (S.integralProjection T) =
    (S.vectorFixer w d).comap S.reduction := by
  apply Subgroup.comap_map_eq_self
  exact ((S.integralProjection T).ker_le_comap F.congruenceSubgroup).trans (pair_congruence h w d hw)

variable [WeilData E]
include h in
theorem IsFillingData.canonicalPairFixer_between (hw : (w : FinPlace E) ∈ T) :
    S.canonicalPairFixer T w d ∈ Set.Icc F.congruenceSubgroup (S.integralGroupAt T) := by
  have hr : (S.integralProjection T).range = S.integralGroupAt T := range_toPlaces_latticeStabilizer
  constructor
  · have hc : F.congruenceSubgroup ≤ (S.integralProjection T).range := unitaryLevel_le_unitaryLevel_one.trans hr.ge
    rw [←Subgroup.map_comap_eq_self hc]
    exact Subgroup.map_mono (pair_congruence h w d hw)
  · exact (Subgroup.map_le_range _ _).trans hr.le

variable [S.IsAdmissible]
include h in
theorem IsFillingData.canonicalPairFixer_index (hw : (w : FinPlace E) ∈ T) :
    (S.canonicalPairFixer T w d).relIndex (S.integralGroupAt T) = S.levelPrime 0^𝔰.r-1 := by
  have hr : (S.integralProjection T).range = S.integralGroupAt T := range_toPlaces_latticeStabilizer
  rw [←hr, ←Subgroup.index_comap,h.canonicalPairFixer_comap w d hw]
  exact index_comap_vectorFixer w d

include h in
theorem IsFillingData.canonicalPairFixer_volume (hw : (w : FinPlace E) ∈ T) :
    ((S.levelPrime 0^𝔰.r-1 : ℕ):ℝ≥0∞)*F.groupMeasure (S.canonicalPairFixer T w d) =
      F.groupMeasure (S.integralGroupAt T) := by
  let Z : F.IntermediateGroup := ⟨_,h.canonicalPairFixer_between w d hw⟩
  rw [←h.canonicalPairFixer_index w d hw,←relIndex_mul_measure_inf unitaryLevel_open_compact.right Z.isOpen,
    inf_of_le_left Z.prop.right]

include h in
/-- Exact raw condition at a selected pair. Clearing μ(H) is valid because the
canonical group is compact open. No quotient of orbital masses is formed. -/
theorem IsFillingData.canonicalPairFixer_relative_iff (hw : (w : FinPlace E) ∈ T) (B : ℝ≥0∞) :
    let H := S.canonicalPairFixer T w d
    let K := S.integralGroupAt T
    F.massIntegral H * F.groupMeasure K * B ≤ F.massIntegral K * F.groupMeasure H ↔
      F.massIntegral H * ((S.levelPrime 0^𝔰.r-1 : ℕ):ℝ≥0∞) * B ≤ F.massIntegral K := by
  intro H K
  let Z : F.IntermediateGroup := ⟨H,h.canonicalPairFixer_between w d hw⟩
  have hpos : F.groupMeasure H ≠ 0 := Z.isOpen.measure_ne_zero _ ⟨1,H.one_mem⟩
  have hfin : F.groupMeasure H ≠ ⊤ := h.groupMeasure_ne_top Z.prop.right
  rw [← h.canonicalPairFixer_volume w d hw]
  calc _ ↔ ((F.massIntegral H * ((S.levelPrime 0^𝔰.r-1:ℕ):ℝ≥0∞) * B)*F.groupMeasure H ≤
      F.massIntegral K * F.groupMeasure H) := by
        dsimp only [H,K]
        rw [show ∀ (a j v c : ℝ≥0∞), a*(j*v)*c = (a*j*c)*v from fun _ _ _ _ ↦ by ring]
    _ ↔ _ := ENNReal.mul_le_mul_iff_left hpos hfin

include h in
/-- The identity congruence cell of the full group supplies a simple sufficient
price for the canonically normalized fixer. -/
theorem IsFillingData.canonicalPairFixer_relative_of_energy (hw : (w : FinPlace E) ∈ T) (B : ℝ≥0∞)
    (hs : let H := S.canonicalPairFixer T w d
      F.massIntegral H*B ≤ F.groupMeasure H^2 * F.groupMeasure F.congruenceSubgroup *
        ((S.levelPrime 0^𝔰.r-1:ℕ):ℝ≥0∞)) :
    let H := S.canonicalPairFixer T w d
    let K := S.integralGroupAt T
    F.massIntegral H * F.groupMeasure K * B ≤ F.massIntegral K * F.groupMeasure H := by
  intro H K
  let I : ℝ≥0∞ := (S.levelPrime 0^𝔰.r-1 : ℕ)
  apply (h.canonicalPairFixer_relative_iff w d hw B).2
  change F.massIntegral H * I * B ≤ F.massIntegral K
  have hv : I*F.groupMeasure H = F.groupMeasure K := h.canonicalPairFixer_volume w d hw
  have hK : K ∈ Set.Icc F.congruenceSubgroup K := ⟨unitaryLevel_le_unitaryLevel_one,le_rfl⟩
  calc _ = (F.massIntegral H*B)*I := by ring
    _ ≤ (F.groupMeasure H^2*F.groupMeasure F.congruenceSubgroup*I)*I := by gcongr
    _ = F.groupMeasure K^2 * F.groupMeasure F.congruenceSubgroup := by rw [←hv]; ring
    _ ≤ _ := by
      rw [←h.setLIntegral_congruenceSubgroup_integral_sq ⟨K,hK⟩]
      exact setLIntegral_le_lintegral _ _
end New.Filling
