-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.OrbitalGeometry.AuxiliaryOrbital
import OrbitalMasses.Arithmetic.SmallInertExclusion
import OrbitalMasses.Arithmetic.CNPrice

noncomputable section
namespace TrackA43.Factors
open New NumberField Finset Module Real TrackA43.Auxiliary
open New.Filling Floors IntegralPlace PlaceData MeasureTheory
open scoped ENNReal Classical
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 950000
attribute [local instance low] Fintype.ofFinite

/-- The only input is the measured physical inequality on one unselected orbit,
with its site bound chosen by the explicit arithmetic classification above. -/
def Measured {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰)
    (U : Finset (FinPlace E)) (r : ℝ) : Prop :=
  ∀ [U.StarStable] [_P₀ : IntegralPlace (LocProd U)]
    {F₀ : PlaceData (Fin (𝔰.k-(6*𝔰.ϱ+13))) (S.latticeMiddle (LocProd U))
      (𝔰.ϱ+1+2*𝔰.ϱ+5)}, S.IsFillingData U F₀ → let K := S.integralGroupAt U
    F₀.massIntegral K ≤ (∫⁻ x in (K:Set _), integrand F₀ K x ∂F₀.groupMeasure)*ENNReal.ofReal r

end TrackA43.Factors
