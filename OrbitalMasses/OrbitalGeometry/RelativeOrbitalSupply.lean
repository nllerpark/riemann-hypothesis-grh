-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.OrbitalGeometry.SelectedCoordinates
import OrbitalMasses.OrbitalGeometry.OrbitalPairConsumer

noncomputable section
namespace New.Filling
open NumberField Matrix Finset Fintype Floors Subgroup IntegralPlace MeasureTheory PlaceData
open Valued WithZero
open scoped ENNReal Classical
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 500000
attribute [local instance low] Fintype.ofFinite
variable {E : Type} {𝔰 : Shape} [Field E] [CMType E] {S : Filling E 𝔰}
  {T : Finset (FinPlace E)} [T.StarStable] {P : IntegralPlace (LocProd T)}
  {F : PlaceData (Fin (𝔰.k-(6*𝔰.ϱ+13))) (S.latticeMiddle (LocProd T)) (𝔰.ϱ+1+2*𝔰.ϱ+5)}

/-- With verified split coordinates, the entire orbital mass of every intermediate
subgroup on this pair lies on the integral outer domain. Both Haar measures are original. -/
theorem IsFillingData.a42MassIntegral_eq_compact (h : S.IsFillingData T F)
    {L : Type*} [Field L] [Valued L ℤᵐ⁰]
    (C : TrackA42.SplitSupport.Coordinates L (S.latticeMiddle (LocProd T)) F.levelUnit)
    (Z : F.IntermediateGroup) :
    F.massIntegral Z.val =
      ∫⁻ x in (S.integralGroupAt T : Set _),
        ‖∫ y in (Z.val : Set _), extendedBesselChar F.levelUnit (y*x*y⁻¹) ∂F.groupMeasure‖ₑ^2
          ∂F.groupMeasure := by
  let := h.isHaarMeasure_groupMeasure
  let := h.isHaarMeasure_groupMeasure.sigmaFinite
  rw [PlaceData.massIntegral, ←lintegral_add_compl _ (measurableSet_unitaryLevel (g:=1)
    (T:=S.latticeMiddle (LocProd T)))]
  have hz (x : (S.latticeMiddle (LocProd T)).G) (hx : x ∉ S.integralGroupAt T) :
      (∫ y in (Z.val : Set _), extendedBesselChar F.levelUnit (y*x*y⁻¹) ∂F.groupMeasure) = 0 := by
    apply TrackA42.SplitSupport.coupled_zero F.groupMeasure Z.val Z.isOpen
      (unitaryLevel_open_compact.2.of_isClosed_subset (Z.val.isClosed_of_isOpen Z.isOpen) Z.prop.2)
      Z.prop.1
    intro y hy
    apply TrackA42.SplitSupport.actual_zero_off_integral F.groupMeasure C
    intro hi
    apply hx
    have hk := Z.le_unitaryLevel_one hy
    simpa [mul_assoc] using
      mul_mem (inv_mem hk) (mul_mem hi hk)
  suffices (∫⁻ x in (S.integralGroupAt T : Set _)ᶜ,
      ‖∫ y in (Z.val : Set _), extendedBesselChar F.levelUnit (y*x*y⁻¹) ∂F.groupMeasure‖ₑ^2
        ∂F.groupMeasure) = 0 by simp only [this,add_zero]
  calc _ = ∫⁻ _ in (S.integralGroupAt T : Set _)ᶜ, (0 : ℝ≥0∞) ∂F.groupMeasure := by
            apply setLIntegral_congr_fun (measurableSet_unitaryLevel (g:=1)
              (T:=S.latticeMiddle (LocProd T))).compl
            intro x hx
            simp [hz x hx]
       _ = 0 := by simp

/-- Physical support on the literal chosen pair, independent of the orientation
or subgroup being priced. No split-coordinate or compactness input is needed. -/
theorem IsFillingData.a42SelectedMassIntegral_eq_compact (h : S.IsFillingData T F)
    {i : Fin 2} (w : S.chosenPlaces i) (hw : w.val ∈ T)
    (hpair : ∀ v ∈ T, v = w ∨ star v = w) (Z : F.IntermediateGroup) :
    F.massIntegral Z.val =
      ∫⁻ x in (S.integralGroupAt T : Set _),
        ‖∫ y in (Z.val : Set _), extendedBesselChar F.levelUnit (y*x*y⁻¹) ∂F.groupMeasure‖ₑ^2
          ∂F.groupMeasure := by
  have hp (u : T) : u = ⟨w.val,hw⟩ ∨ u.val = star w.val := by
    rcases hpair u u.property with hz|hz
    · exact Or.inl (Subtype.ext hz)
    · exact Or.inr (by rw [←hz,star_star])
  obtain ⟨C⟩ := TrackA42.Pair.selected_coordinates S w hw h hp
  exact h.a42MassIntegral_eq_compact C Z

/-- At each actual selected pair, it suffices to test the compact cost of its
canonical vector or covector fixer. The fixed field for split matrix coordinates
is the completion at the chosen place. -/
def SelectedCompactPrices (S : Filling E 𝔰) : Prop :=
  ∀ (w : S.chosenPlaces 0) (d : S.FrameVector w) {T : Finset (FinPlace E)} [T.StarStable]
    {_P : IntegralPlace (LocProd T)}
    {F : PlaceData (Fin (𝔰.k-(6*𝔰.ϱ+13))) (S.latticeMiddle (LocProd T)) (𝔰.ϱ+1+2*𝔰.ϱ+5)},
    (w : FinPlace E) ∈ T → (∀ v ∈ T, v = w ∨ star v = w) → S.IsFillingData T F →
    let K := S.integralGroupAt T
    let compact := fun H : Subgroup (S.latticeMiddle (LocProd T)).G ↦
      ∫⁻ x in (K : Set _), ‖∫ y in (H : Set _), extendedBesselChar F.levelUnit (y*x*y⁻¹)
        ∂F.groupMeasure‖ₑ^2 ∂F.groupMeasure
    compact (S.canonicalPairFixer T w d) * ((S.levelPrime 0^𝔰.r-1:ℕ):ℝ≥0∞) *
      (ENNReal.ofReal (S.b^(6*𝔰.k))*4) ≤ compact K


end New.Filling
