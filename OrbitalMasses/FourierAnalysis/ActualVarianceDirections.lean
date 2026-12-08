-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.Arithmetic.CardinalRectangle
import OrbitalMasses.Determinants.ActualJointConsumer
noncomputable section
open scoped Classical
namespace New.Data
open Matrix Finset NumberField
open TrackA36.Histogram A32.JointVariance
attribute [local instance low] Fintype.ofFinite
attribute [local instance 2000] TrackA35.Cumulative.Rebuilt.TrackA34.Repriced.New.Data.instIsAdmissibleEFilling
set_option synthInstance.maxHeartbeats 800000
variable {P : Parameters} (D : Data P)
local notation "β" => TrackA35.Cumulative.Rebuilt.TrackA34.Repriced.New.Data.residueWeight D

/-- Literal nonzero coordinates of the existing leading-minor frame. -/
abbrev JointDirectionIndex (i : Fin 2) (w : D.filling.chosenPlaces i) (l : Fin D.shape.n) :=
  {v : Fin l.castSucc → ResField w.val // v≠0}

def jointDirectionImage (i : Fin 2) (w : D.filling.chosenPlaces i) (l : Fin D.shape.n)
    (dual : Bool) (v : D.JointDirectionIndex i w l) : D.shape.BesselIndex → ResField w.val :=
  (if dual then (D.filling.latticeMiddle (ResField w.val)).splitGram*D.cumulativePairIncidenceFrame i w l
    else D.cumulativePairIncidenceFrame i w l) *ᵥ v.val

/-- A stabilizer in the entire prime coordinate, retaining all other places. -/
def jointPrimeDirection (i : Fin 2) (w : D.filling.chosenPlaces i) (l : Fin D.shape.n)
    (dual : Bool) (v : D.JointDirectionIndex i w l) : Subgroup (PrimeGroup D i) :=
  let siteRep : PrimeGroup D i →* GL D.shape.BesselIndex (ResField w.val) :=
    MonoidHom.mk' (fun s ↦ s w) (by simp)
  (MulAction.stabilizer (GL D.shape.BesselIndex (ResField w.val))
      (D.jointDirectionImage i w l dual v)).comap
    (if dual then invTransposeGL.toMonoidHom.comp siteRep else siteRep)

theorem mem_jointPrimeDirection (i : Fin 2) (w : D.filling.chosenPlaces i) (l : Fin D.shape.n)
    (dual : Bool) (v : D.JointDirectionIndex i w l) (s : PrimeGroup D i) :
    s∈D.jointPrimeDirection i w l dual v ↔
    D.jointDirectionImage i w l dual v=
      (if dual then invTransposeGL (s w) else s w) • D.jointDirectionImage i w l dual v := by
  cases dual <;> simp [jointPrimeDirection,MulAction.mem_stabilizer_iff,eq_comm]

/-- Exact agreement with A36's full-residue stabilizer inventory. -/
theorem jointPrimeDirection_mem_full (i : Fin 2) (w : D.filling.chosenPlaces i) (l : Fin D.shape.n)
    (dual : Bool) (v : D.JointDirectionIndex i w l) (s : D.filling.ResidueGL) :
    s i∈D.jointPrimeDirection i w l dual v ↔
      s∈direction D i w dual (D.jointDirectionImage i w l dual v) := by
  rw [D.mem_jointPrimeDirection,mem_direction]

/-- Same-orientation pair histogram in prime coordinates. -/
def jointOrientationHistogram (w₀ : D.filling.chosenPlaces 0) (w₁ : D.filling.chosenPlaces 1)
    (l : Fin D.shape.n) (dual : Bool) : ℝ :=
  ∑ x : PrimeGroup D 0,∑ y : PrimeGroup D 1,
    count (D.jointPrimeDirection 0 w₀ l dual) x*
    count (D.jointPrimeDirection 1 w₁ l dual) y*pairWeight D x y

/-- Full-residue version used to connect both existing formal assemblies. -/
theorem jointOrientationHistogram_eq_full (w₀ : D.filling.chosenPlaces 0) (w₁ : D.filling.chosenPlaces 1)
    (l : Fin D.shape.n) (dual : Bool) :
    D.jointOrientationHistogram w₀ w₁ l dual=
      ∑ s : D.filling.ResidueGL,
        count (fun v ↦ direction D 0 w₀ dual (D.jointDirectionImage 0 w₀ l dual v)) s*
        count (fun v ↦ direction D 1 w₁ dual (D.jointDirectionImage 1 w₁ l dual v)) s*β s := by
  unfold jointOrientationHistogram
  rw [←Fintype.sum_prod_type (f:=fun z : PrimeGroup D 0 × PrimeGroup D 1 ↦
    count (D.jointPrimeDirection 0 w₀ l dual) z.1*count (D.jointPrimeDirection 1 w₁ l dual) z.2*pairWeight D z.1 z.2)]
  rw [←(split D).toEquiv.sum_comp]
  apply sum_congr rfl
  intro s _
  have hc (i : Fin 2) (w : D.filling.chosenPlaces i) :
      count (D.jointPrimeDirection i w l dual) (s i)=
      count (fun v ↦ direction D i w dual (D.jointDirectionImage i w l dual v)) s := by
    unfold count
    apply sum_congr rfl
    intro v _
    rw [D.jointPrimeDirection_mem_full]
  change count (D.jointPrimeDirection 0 w₀ l dual) (s 0)*
    count (D.jointPrimeDirection 1 w₁ l dual) (s 1)*β ((split D).symm ((split D) s))=_
  rw [MulEquiv.symm_apply_apply,hc,hc]

/-- Nonzero-direction cardinal counts agree with the frozen J normalization. -/
theorem joint_direction_count_eq (i : Fin 2) (w : D.filling.chosenPlaces i) (l : Fin D.shape.n)
    (dual : Bool) (s : D.filling.ResidueGL) :
    count (fun v ↦ direction D i w dual (D.jointDirectionImage i w l dual v)) s=
    (TrackA32.fixedDirections (fun (t : D.filling.ResidueGL) (v : Fin l.castSucc → ResField w.val) ↦
      (if dual then (D.filling.latticeMiddle (ResField w.val)).splitGram*D.cumulativePairIncidenceFrame i w l
        else D.cumulativePairIncidenceFrame i w l) *ᵥ v=
      (if dual then invTransposeGL (t i w) else t i w) •
        ((if dual then (D.filling.latticeMiddle (ResField w.val)).splitGram*D.cumulativePairIncidenceFrame i w l
          else D.cumulativePairIncidenceFrame i w l) *ᵥ v)) s : ℝ) := by
  unfold count TrackA32.fixedDirections
  rw [natCast_card_filter]
  simp only [mem_direction,jointDirectionImage]
  rw [←sum_subtype (univ.filter (fun v : Fin l.castSucc → ResField w.val ↦ v≠0))
    (by simp) (fun v ↦ if (if dual then (D.filling.latticeMiddle (ResField w.val)).splitGram*
        D.cumulativePairIncidenceFrame i w l else D.cumulativePairIncidenceFrame i w l) *ᵥ v=
      (if dual then invTransposeGL (s i w) else s i w) •
        ((if dual then (D.filling.latticeMiddle (ResField w.val)).splitGram*
          D.cumulativePairIncidenceFrame i w l else D.cumulativePairIncidenceFrame i w l) *ᵥ v)
        then (1 : ℝ) else 0)]
  simp only [sum_filter]
  apply sum_congr rfl
  intro v _
  simp only [ite_and]
  by_cases hv : v=0
  · simp only [hv,ne_eq,not_true_eq_false,ite_false]
  · simp only [hv,ne_eq,not_false_eq_true,ite_true]
    by_cases h : (if dual then (D.filling.latticeMiddle (ResField w.val)).splitGram*
      D.cumulativePairIncidenceFrame i w l else D.cumulativePairIncidenceFrame i w l) *ᵥ v=
      (if dual then invTransposeGL (s i w) else s i w) •
        ((if dual then (D.filling.latticeMiddle (ResField w.val)).splitGram*
          D.cumulativePairIncidenceFrame i w l else D.cumulativePairIncidenceFrame i w l) *ᵥ v)
    · simp only [ite_eq_left h]
    · simp only [ite_eq_right h]

/-- The exact scalar used by the frozen product-field Fourier theorem. -/
def jointHistogramScale (w₀ : D.filling.chosenPlaces 0) (w₁ : D.filling.chosenPlaces 1) : ℝ :=
  Real.sqrt (((Fintype.card (ResField w₀.val) : ℝ)*Fintype.card (ResField w₁.val))^
    Fintype.card D.shape.BesselIndex)/2

/-- The actual J cost is exactly the sum of same-orientation A36 histograms. -/
theorem cumulativeJointFixerCost_eq_histograms (w₀ : D.filling.chosenPlaces 0)
    (w₁ : D.filling.chosenPlaces 1) (l : Fin D.shape.n) :
    D.cumulativeJointFixerCost w₀ w₁ l=D.jointHistogramScale w₀ w₁*
      (D.jointOrientationHistogram w₀ w₁ l false+D.jointOrientationHistogram w₀ w₁ l true) := by
  rw [cumulativeJointFixerCost,A32.JointKernel.jointCost_eq_histogram]
  simp_rw [D.jointOrientationHistogram_eq_full,D.joint_direction_count_eq]
  dsimp only [jointHistogramScale]
  simp only [Bool.false_eq_true,ite_false,ite_true]
  rw [←sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro s _
  have he (i : Fin 2) (w : D.filling.chosenPlaces i) (dual : Bool) :
      (fun (t : D.filling.ResidueGL) (v : Fin l.castSucc → ResField w.val) ↦
        (if dual then (Portfolio.GroupSparsityAndPositivity.invTransposeAut.comp
          (D.cumulativeJointSiteRep i w)) t else D.cumulativeJointSiteRep i w t).val *ᵥ
          ((if dual then (D.filling.latticeMiddle (ResField w.val)).splitGram*
            D.cumulativePairIncidenceFrame i w l else D.cumulativePairIncidenceFrame i w l) *ᵥ v)=
          (if dual then (D.filling.latticeMiddle (ResField w.val)).splitGram*
            D.cumulativePairIncidenceFrame i w l else D.cumulativePairIncidenceFrame i w l) *ᵥ v)=
      (fun t v ↦ (if dual then (D.filling.latticeMiddle (ResField w.val)).splitGram*
            D.cumulativePairIncidenceFrame i w l else D.cumulativePairIncidenceFrame i w l) *ᵥ v=
        (if dual then invTransposeGL (t i w) else t i w) •
          ((if dual then (D.filling.latticeMiddle (ResField w.val)).splitGram*
            D.cumulativePairIncidenceFrame i w l else D.cumulativePairIncidenceFrame i w l) *ᵥ v)) := by
    funext t v
    apply propext
    cases dual <;> exact eq_comm
  have h₀:=he 0 w₀ false
  have h₁:=he 1 w₁ false
  have h₂:=he 0 w₀ true
  have h₃:=he 1 w₁ true
  simp only [Bool.false_eq_true,ite_false,ite_true] at h₀ h₁ h₂ h₃
  rw [h₀,h₁,h₂,h₃]
  ring

end New.Data
