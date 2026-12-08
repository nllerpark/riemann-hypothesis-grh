-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.IntegralGeometry.NonzeroTotal
noncomputable section
open scoped Classical
namespace New.Data
open Matrix Complex Finset Fintype Filling NumberField Real
open A32.NonzeroConsumer
attribute [local instance low] Fintype.ofFinite
attribute [local instance 2000] TrackA35.Cumulative.Rebuilt.TrackA34.Repriced.New.Data.instIsAdmissibleEFilling
variable {P : Parameters} (D : Data P)
local notation "β" => TrackA35.Cumulative.Rebuilt.TrackA34.Repriced.New.Data.residueWeight D
local notation "C" => TrackA35.Cumulative.Rebuilt.TrackA35.Sparse.New.Data.rootDirectionCost D
local notation "L" => TrackA35.Cumulative.Rebuilt.TrackA34.Repriced.New.Data.scaledPoincare D

/-- Actual cumulative normalization from the residue total to the unprojected raw conjunct. -/
theorem a32_cumulative_mixed_of_total [Fintype D.chosenGL] (e : ℝ)
    (htotal : (∑ s : D.filling.ResidueGL,β s) ≤ (1+e)*D.filling.mainSecondMoment) :
    D.targetDim * ∑ g : D.chosenGL,hilbertSchmidtNorm ((L).adjoint ∘ₗ
        D.principalRep (D.spaceY 0) g ∘ₗ L)^2 ≤
      card D.chosenGL*((1+e)*D.filling.sourceDim^2) := by
  have hraw : (∑ g : D.chosenGL,hilbertSchmidtNorm ((L).adjoint ∘ₗ
      D.principalRep (D.spaceY 0) g ∘ₗ L)^2) ≤ (1+e)*D.filling.mainSecondMoment := by
    refine le_of_eq_of_le (Eq.symm ?_) htotal
    refine Finset.sum_equiv (κ:=D.chosenGL) (Equiv.piCurry _).symm (by simp) fun s _ => ?_
    rw [TrackA35.Cumulative.Rebuilt.TrackA34.Repriced.New.Data.residueWeight,levelRepresentation_apply]
    congr 4
  have hdeg := D.filling.besselDegree_pos
  have hm := mass_pos D.E D.r
  calc _ ≤ (Nat.card D.chosenGL*D.filling.besselDegree*mass D.E D.r)*
        ((1+e)*D.filling.mainSecondMoment) :=
      mul_le_mul D.targetDim_le_card_mul_besselDegree_mul_mass hraw (by positivity) (by positivity)
    _ = _ := by rw [mainSecondMoment,Shape.r,card_rowIndex,Nat.card_eq_fintype_card]; field

end New.Data
