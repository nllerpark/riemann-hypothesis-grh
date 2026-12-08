-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.Determinants.WeightedPairCosts
import OrbitalMasses.OrbitalGeometry.CumulativeMass
noncomputable section
namespace New.Data
open Matrix Complex Finset Fintype Filling NumberField
open scoped Classical InnerProductSpace
attribute [local instance low] Fintype.ofFinite
attribute [local instance 2000] TrackA35.Cumulative.Rebuilt.TrackA34.Repriced.New.Data.instIsAdmissibleEFilling
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
variable {P : Parameters} (D : Data P)

/-- The actual frame at either prime; no change to the filling or source weight. -/
def cumulativePairIncidenceFrame (i : Fin 2) (w : D.filling.chosenPlaces i) (l : Fin D.shape.n) :
    Matrix D.shape.BesselIndex (Fin l.castSucc) (ResField w.val) :=
  frameImage 1 * inclMatrix (ResField w.val) (Fin.castLE l.castSucc.is_le)

/-- The cumulative same-orientation histogram cost at an arbitrary chosen site. -/
def cumulativePairIncidenceCost (i : Fin 2) (w : D.filling.chosenPlaces i) (l : Fin D.shape.n) : ℝ :=
  let A := D.cumulativePairIncidenceFrame i w l
  let B := (D.filling.latticeMiddle (ResField w.val)).splitGram * A
  let L := fun (s : D.filling.ResidueGL) (v : Fin l.castSucc → ResField w.val) =>
    A *ᵥ v = s i w • (A *ᵥ v)
  let R := fun (s : D.filling.ResidueGL) (v : Fin l.castSucc → ResField w.val) =>
    B *ᵥ v = invTransposeGL (s i w) • (B *ᵥ v)
  Real.sqrt ((card (ResField w.val) : ℝ)^card D.shape.BesselIndex) *
    ((∑ s,(TrackA32.fixedDirections L s : ℝ)*(TrackA35.Cumulative.Rebuilt.TrackA34.Repriced.New.Data.residueWeight D) s)+
      (∑ s,(TrackA32.fixedDirections R s : ℝ)*(TrackA35.Cumulative.Rebuilt.TrackA34.Repriced.New.Data.residueWeight D) s))/2


set_option synthInstance.maxHeartbeats 800000 in
/-- Cumulative scaled-Poincare incidence, at either prime, with the exact finite minor-order factor. -/
theorem cumulative_site_nonzero_kernel_incidence (i : Fin 2) (w : D.filling.chosenPlaces i) (l : Fin D.shape.n) :
    ((D.levelPrime i : ℝ)-1) * (∑ s : D.filling.ResidueGL with
      leadingMinor ((D.filling.latticeMiddle (ResField w.val)).frameGram (s i w).val) l.castSucc=0,
      (TrackA35.Cumulative.Rebuilt.TrackA34.Repriced.New.Data.residueWeight D) s) ≤
    (((D.levelPrime i : ℝ)^l.val-1)/(D.levelPrime i : ℝ)^l.val) *
      ((∑ s,(TrackA35.Cumulative.Rebuilt.TrackA34.Repriced.New.Data.residueWeight D) s)+D.cumulativePairIncidenceCost i w l) := by
  let π : D.filling.ResidueGL →* GL D.shape.BesselIndex (ResField w.val) :=
    MonoidHom.mk' (fun s => s i w) (by simp)
  let A := D.cumulativePairIncidenceFrame i w l
  let J := (D.filling.latticeMiddle (ResField w.val)).splitGram
  have hgram (s t : D.filling.ResidueGL) :
      inner ℂ (hilbertSchmidtVector ((D.levelRepresentation s ∘ₗ (TrackA35.Cumulative.Rebuilt.TrackA34.Repriced.New.Data.scaledPoincare D)) ∘ₗ
                (D.levelRepresentation s ∘ₗ (TrackA35.Cumulative.Rebuilt.TrackA34.Repriced.New.Data.scaledPoincare D)).adjoint))
              (hilbertSchmidtVector ((D.levelRepresentation t ∘ₗ (TrackA35.Cumulative.Rebuilt.TrackA34.Repriced.New.Data.scaledPoincare D)) ∘ₗ
                (D.levelRepresentation t ∘ₗ (TrackA35.Cumulative.Rebuilt.TrackA34.Repriced.New.Data.scaledPoincare D)).adjoint)) =
      ((TrackA35.Cumulative.Rebuilt.TrackA34.Repriced.New.Data.residueWeight D) (s⁻¹*t) : ℂ) := by
    rw [inner_hilbertSchmidtVector_translate D.inner_levelRepresentation]
    rfl
  have hdet (s : D.filling.ResidueGL) :
      ((J*A)ᵀ*(π s).val*A).det =
        leadingMinor ((D.filling.latticeMiddle (ResField w.val)).frameGram (s i w).val) l.castSucc := by
    dsimp only [A,cumulativePairIncidenceFrame,J]
    let ι : Fin l.castSucc → D.shape.BesselIndex := D.shape.besselFrame ∘ Fin.castLE l.castSucc.is_le
    rw [show frameImage 1 * inclMatrix (ResField w.val) (Fin.castLE l.castSucc.is_le) =
      inclMatrix (ResField w.val) ι from mul_inclMatrix _ _,mul_inclMatrix,
      mul_inclMatrix,transpose_submatrix,transpose_splitGram]
    rfl
  have h := A32.ProductFieldFourier.determinant_of_nonzero_fixed_directions π A (J*A)
    (TrackA35.Cumulative.Rebuilt.TrackA34.Repriced.New.Data.residueWeight D) (fun s => sq_nonneg _) _ hgram
  dsimp only at h
  simp_rw [hdet] at h
  rw [← show card (ResField w.val)=D.levelPrime i from
    card_eq_nat_card.trans (card_resField_eq_levelPrime _ i w)]
  simp only [Fintype.card_fin,Fin.val_castSucc] at h
  convert h using 1
  dsimp [cumulativePairIncidenceCost,A,J,π,MonoidHom.mk']
  ring

end New.Data
