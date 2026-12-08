-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.OrbitalGeometry.StructuralActualMirabolicSite
import OrbitalMasses.Determinants.ActualSiteBudget
import OrbitalMasses.Determinants.ActualCentralBudget

/-! Actual endpoint integration of the NEW independent finite supplier.
There is no supplied local-energy hypothesis and no old conductor estimate.
This is a finite source-price conclusion, not the remaining RawSupply bound. -/
noncomputable section
open scoped Classical
namespace New.Filling
open Matrix Complex Finset Fintype NumberField
attribute [local instance low] Fintype.ofFinite
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰)

theorem a32_independent_primeSlice (i : Fin 2) :
    (∑ s, ‖S.reducedCharMean (Pi.mulSingle i s)‖^2)-1 ≤ (S.b^36)⁻¹ :=
  S.a32_primeSlice_of_localMirabolic i (S.a32_siteOffEnergy_le_mirabolic i)

end New.Filling
namespace New.Data
open Matrix Complex Finset Fintype NumberField Filling
attribute [local instance low] Fintype.ofFinite
variable {P : Parameters} (D : Data P)

theorem a32_independent_sliceEnergy (i : Fin 2) : D.sliceEnergy i ≤ (D.b^36)⁻¹ :=
  D.a32_sliceEnergy_of_localMirabolic i (D.filling.a32_siteOffEnergy_le_mirabolic i)


end New.Data
