-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.OrbitalGeometry.OrbitalAllowance

noncomputable section
open New NumberField Matrix Finset Fintype Floors Subgroup IntegralPlace MeasureTheory PlaceData
open scoped ENNReal Classical
attribute [local instance low] Fintype.ofFinite
set_option maxHeartbeats 3000000

namespace TrackA39.OrbitalRelative

variable {E : Type} {𝔰 : Shape} [Field E] [CMType E] [WeilData E]
  {S : Filling E 𝔰} [S.IsAdmissible] {T : Finset (FinPlace E)} [T.StarStable]
  [P : IntegralPlace (LocProd T)]
  {F : PlaceData (Fin (𝔰.k - (6*𝔰.ϱ+13))) (S.latticeMiddle (LocProd T)) (𝔰.ϱ+1+2*𝔰.ϱ+5)}
  [Fact (S.ideleM⁻¹.val ∈ integralOff T)]

/-- The largest absolute price for the outside integral, with the measured compact
Haar volume and the entire two-prime finite energy retained. -/
theorem absolute_price_iff (h : S.IsFillingData T F)
    (d : ∀ w : S.chosenPlaces 0, S.FrameVector w) :
    let K := S.integralGroupAt T
    let Z := F.groupMeasure K * F.groupMeasure F.congruenceSubgroup * ENNReal.ofReal (1+S.b⁻¹^6)
    let C := F.groupMeasure K ^ 2 * F.groupMeasure F.congruenceSubgroup *
      ENNReal.ofReal (∑ s : S.ResidueGL, ‖S.reducedCharMean s‖^2)
    F.massIntegral K ≤ Z ↔
      (∫⁻ x in (K : Set _)ᶜ, ‖∫ y in (K : Set _), extendedBesselChar F.levelUnit
        (y*x*y⁻¹) ∂F.groupMeasure‖ₑ^2 ∂F.groupMeasure) ≤ Z - C := by
  intro K Z C
  have hK : F.groupMeasure K ≠ ⊤ := h.groupMeasure_ne_top (le_refl K)
  have hL : F.groupMeasure F.congruenceSubgroup ≠ ⊤ :=
    h.groupMeasure_ne_top unitaryLevel_le_unitaryLevel_one
  have hC : C ≠ ⊤ := by
    dsimp only [C]
    finiteness
  have hc : C ≤ Z := by
    have e := h.compact_full_orbital_le d
    dsimp only at e
    rw [h.lintegral_compact_full_orbital d] at e
    apply e.trans
    dsimp only [Z,K]
    gcongr _ * ENNReal.ofReal (1 + ?_)
    nlinarith only [show 0 ≤ S.b⁻¹^6 by positivity]
  change F.massIntegral K ≤ Z ↔ _
  rw [PlaceData.massIntegral, ←lintegral_add_compl _ (measurableSet_unitaryLevel (g:=1)
    (T:=S.latticeMiddle (LocProd T))), h.lintegral_compact_full_orbital d]
  exact (ENNReal.le_sub_iff_add_le_left hC hc).symm

/-- The exact remaining absolute allowance on each original semilocal field. -/
def ExactComplement {A : Type} {shape : Shape} [Field A] [CMType A] (S : Filling A shape) : Prop :=
  ∀ {T : Finset (FinPlace A)} [T.StarStable] {_P : IntegralPlace (LocProd T)}
    {F : PlaceData (Fin (shape.k - (6*shape.ϱ+13))) (S.latticeMiddle (LocProd T))
      (shape.ϱ+1+2*shape.ϱ+5)},
    S.IsFillingData T F → S.ideleM⁻¹.val ∈ integralOff T →
    let K := S.integralGroupAt T
    (∫⁻ x in (K : Set _)ᶜ, ‖∫ y in (K : Set _), extendedBesselChar F.levelUnit
        (y*x*y⁻¹) ∂F.groupMeasure‖ₑ^2 ∂F.groupMeasure) ≤
      F.groupMeasure K * F.groupMeasure F.congruenceSubgroup * ENNReal.ofReal (1+S.b⁻¹^6) -
      F.groupMeasure K ^ 2 * F.groupMeasure F.congruenceSubgroup *
        ENNReal.ofReal (∑ s : S.ResidueGL, ‖S.reducedCharMean s‖^2)

end TrackA39.OrbitalRelative
