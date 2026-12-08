-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.Determinants.JointHistogram
import OrbitalMasses.Determinants.NonzeroRawConsumer
noncomputable section
open scoped Classical
namespace New.Data
open Matrix Complex Finset Fintype Filling NumberField Real
open A32.JointKernel A32.NonzeroConsumer Portfolio.GroupSparsityAndPositivity
attribute [local instance low] Fintype.ofFinite
attribute [local instance 2000] TrackA35.Cumulative.Rebuilt.TrackA34.Repriced.New.Data.instIsAdmissibleEFilling
set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 800000
variable {P : Parameters} (D : Data P)
local notation "β" => TrackA35.Cumulative.Rebuilt.TrackA34.Repriced.New.Data.residueWeight D
local notation "L" => TrackA35.Cumulative.Rebuilt.TrackA34.Repriced.New.Data.scaledPoincare D

def cumulativeJointSiteRep (i : Fin 2) (w : D.filling.chosenPlaces i) :
    D.filling.ResidueGL →* GL D.shape.BesselIndex (ResField w.val) :=
  MonoidHom.mk' (fun s => s i w) (by simp)

theorem cumulative_site_frame_det (i : Fin 2) (w : D.filling.chosenPlaces i)
    (l : Fin D.shape.n) (s : D.filling.ResidueGL) :
    (((D.filling.latticeMiddle (ResField w.val)).splitGram*D.cumulativePairIncidenceFrame i w l)ᵀ*
      (D.cumulativeJointSiteRep i w s).val*D.cumulativePairIncidenceFrame i w l).det =
    leadingMinor ((D.filling.latticeMiddle (ResField w.val)).frameGram (s i w).val) l.castSucc := by
  dsimp only [cumulativePairIncidenceFrame]
  let ι : Fin l.castSucc → D.shape.BesselIndex := D.shape.besselFrame ∘ Fin.castLE l.castSucc.is_le
  rw [show frameImage 1 * inclMatrix (ResField w.val) (Fin.castLE l.castSucc.is_le) =
    inclMatrix (ResField w.val) ι from mul_inclMatrix _ _,mul_inclMatrix,
    mul_inclMatrix,transpose_submatrix,transpose_splitGram]
  rfl

theorem cumulative_site_singleCost_eq (i : Fin 2) (w : D.filling.chosenPlaces i) (l : Fin D.shape.n) :
    singleCost (D.cumulativeJointSiteRep i w) (D.cumulativePairIncidenceFrame i w l)
      ((D.filling.latticeMiddle (ResField w.val)).splitGram*D.cumulativePairIncidenceFrame i w l) β =
    D.cumulativePairIncidenceCost i w l := by
  let A := D.cumulativePairIncidenceFrame i w l
  let B := (D.filling.latticeMiddle (ResField w.val)).splitGram*A
  let siteRep := D.cumulativeJointSiteRep i w
  have hL : (fun (s : D.filling.ResidueGL) (v : Fin l.castSucc → ResField w.val) =>
      (siteRep s).val *ᵥ (A *ᵥ v)=A *ᵥ v) =
      (fun s v => A *ᵥ v=s i w • (A *ᵥ v)) := by
    funext s v
    apply propext
    change (s i w).val *ᵥ (A *ᵥ v)=A *ᵥ v ↔ A *ᵥ v=(s i w).val *ᵥ (A *ᵥ v)
    exact eq_comm
  have hR : (fun (s : D.filling.ResidueGL) (y : Fin l.castSucc → ResField w.val) =>
      ((invTransposeAut.comp siteRep) s).val *ᵥ (B *ᵥ y)=B *ᵥ y) =
      (fun s y => B *ᵥ y=invTransposeGL (s i w) • (B *ᵥ y)) := by
    funext s y
    apply propext
    change (s i w).invᵀ *ᵥ (B *ᵥ y)=B *ᵥ y ↔ B *ᵥ y=(s i w).invᵀ *ᵥ (B *ᵥ y)
    exact eq_comm
  rw [singleCost_eq_histogram,hL,hR]
  dsimp only [cumulativePairIncidenceCost]
  simp only [add_mul,sum_add_distrib]
  dsimp only [A,B]
  ring

/-- Exact simultaneous fixer cost for the two selected actual prime sites,
using the same cumulative scaled-Poincare weight. -/
def cumulativeJointFixerCost (w₀ : D.filling.chosenPlaces 0) (w₁ : D.filling.chosenPlaces 1)
    (l : Fin D.shape.n) : ℝ :=
  jointCost (D.cumulativeJointSiteRep 0 w₀) (D.cumulativeJointSiteRep 1 w₁)
    (D.cumulativePairIncidenceFrame 0 w₀ l)
    ((D.filling.latticeMiddle (ResField w₀.val)).splitGram*D.cumulativePairIncidenceFrame 0 w₀ l)
    (D.cumulativePairIncidenceFrame 1 w₁ l)
    ((D.filling.latticeMiddle (ResField w₁.val)).splitGram*D.cumulativePairIncidenceFrame 1 w₁ l) β

/-- Literal cumulative two-prime determinant inequality. No product factorization
of the weight or marginal fixer masses enters the proof. -/
theorem cumulative_joint_site_incidence (w₀ : D.filling.chosenPlaces 0) (w₁ : D.filling.chosenPlaces 1)
    (l : Fin D.shape.n) :
    ((D.levelPrime 0 : ℝ)-1)*((D.levelPrime 1 : ℝ)-1)*
      (∑ s : D.filling.ResidueGL with
        leadingMinor ((D.filling.latticeMiddle (ResField w₀.val)).frameGram (s 0 w₀).val) l.castSucc=0 ∧
        leadingMinor ((D.filling.latticeMiddle (ResField w₁.val)).frameGram (s 1 w₁).val) l.castSucc=0,β s) ≤
    factor (D.levelPrime 0 : ℝ) l.val*factor (D.levelPrime 1 : ℝ) l.val*
      ((∑ s : D.filling.ResidueGL,β s)+D.cumulativePairIncidenceCost 0 w₀ l+
        D.cumulativePairIncidenceCost 1 w₁ l+D.cumulativeJointFixerCost w₀ w₁ l) := by
  have hgram (s t : D.filling.ResidueGL) :
      inner ℂ (hilbertSchmidtVector ((D.levelRepresentation s ∘ₗ L) ∘ₗ
                (D.levelRepresentation s ∘ₗ L).adjoint))
              (hilbertSchmidtVector ((D.levelRepresentation t ∘ₗ L) ∘ₗ
                (D.levelRepresentation t ∘ₗ L).adjoint)) = (β (s⁻¹*t) : ℂ) := by
    rw [inner_hilbertSchmidtVector_translate D.inner_levelRepresentation]
    rfl
  have h := joint_determinant_incidence (D.cumulativeJointSiteRep 0 w₀) (D.cumulativeJointSiteRep 1 w₁)
    (D.cumulativePairIncidenceFrame 0 w₀ l)
    ((D.filling.latticeMiddle (ResField w₀.val)).splitGram*D.cumulativePairIncidenceFrame 0 w₀ l)
    (D.cumulativePairIncidenceFrame 1 w₁ l)
    ((D.filling.latticeMiddle (ResField w₁.val)).splitGram*D.cumulativePairIncidenceFrame 1 w₁ l)
    (Θ:=β) (fun s => sq_nonneg _) hgram
  simp_rw [D.cumulative_site_frame_det,D.cumulative_site_singleCost_eq] at h
  have hq₀ : card (ResField w₀.val)=D.levelPrime 0 :=
    card_eq_nat_card.trans (card_resField_eq_levelPrime _ 0 w₀)
  have hq₁ : card (ResField w₁.val)=D.levelPrime 1 :=
    card_eq_nat_card.trans (card_resField_eq_levelPrime _ 1 w₁)
  simpa only [hq₀,hq₁,Fintype.card_fin,Fin.val_castSucc,factor,cumulativeJointFixerCost] using h

end New.Data
