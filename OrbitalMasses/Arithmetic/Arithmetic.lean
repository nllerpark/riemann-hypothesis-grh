-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.OrbitalGeometry.Overlap
import OrbitalMasses.Arithmetic.Exceptional
import OrbitalMasses.OrbitalGeometry.Contrast
import OrbitalMasses.Nonvanishing.RegionEndpoint
import OrbitalMasses.Determinants.JointUniformCoefficient

noncomputable section
open scoped Classical
namespace TrackA38.Arithmetic
open New Finset Fintype NumberField Matrix TrackA36.Histogram
open TrackA35.Cumulative.Rebuilt.TrackA34.Repriced.New.Data
attribute [local instance 2000] TrackA35.Cumulative.Rebuilt.TrackA34.Repriced.New.Data.instIsAdmissibleEFilling
attribute [local instance low] Fintype.ofFinite
variable {P : Parameters} (D : Data P)
local notation "β" => residueWeight D
variable (w₀ : D.filling.chosenPlaces 0) (w₁ : D.filling.chosenPlaces 1)

def witnessed : ℝ := ∑ s : D.filling.ResidueGL with D.filling.JointMinorWitness s, β s

def lineShare : ℝ :=
  let U := Overlap.atLine D 0 w₀ ⊓ Overlap.atLine D 1 w₁
  (#(univ.filter (fun l : Fin D.shape.n ↦ Overlap.anchor D < l)) : ℝ) *
    ((card U : ℝ)/(card D.filling.ResidueGL : ℝ))


def coefficient : ℝ := D.jointVarianceCoefficient w₀ w₁+D.cumulativeJointKernelDenom*lineShare D w₀ w₁


theorem measured_with_refund (p : Fin D.shape.n → Fin D.shape.n) :
    D.jointVarianceCoefficient w₀ w₁*(∑ s,β s)+
      D.cumulativeJointKernelDenom*Incidence.refund D (fun _ ↦ w₀) (fun _ ↦ w₁) p ≤
      D.cumulativeJointKernelDenom*witnessed D+D.jointVarianceMeasuredPrice w₀ w₁ := by
  have h := Incidence.joint_total D (fun _ ↦ w₀) (fun _ ↦ w₁) p
  simp_rw [New.Data.cumulativeJointMinorCost,D.cumulativeJointFixerCost_eq_variance] at h
  have he : (∑ l : Fin D.shape.n,D.cumulativeJointKernelFactor l*
      (D.cumulativePairIncidenceCost 0 w₀ l+D.cumulativePairIncidenceCost 1 w₁ l+
      (D.jointVarianceUniformCoefficient w₀ w₁ l*(∑ s : D.filling.ResidueGL,β s)+
        D.jointVarianceMarginal w₀ w₁ l+D.jointVarianceMixed w₀ w₁ l)))=
      (∑ l : Fin D.shape.n,D.cumulativeJointKernelFactor l*D.jointVarianceUniformCoefficient w₀ w₁ l)*
        (∑ s : D.filling.ResidueGL,β s)+D.jointVarianceMeasuredPrice w₀ w₁ := by
    simp only [New.Data.jointVarianceMeasuredPrice,mul_add,sum_add_distrib,sum_mul,mul_assoc]
    ring
  rw [he] at h
  dsimp only [New.Data.jointVarianceCoefficient,witnessed]
  simp only [mul_add,mul_one,sum_add_distrib]
  nlinarith only [h]

end TrackA38.Arithmetic
