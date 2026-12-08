import OrbitalMasses.OrbitalGeometry.WeightedFixer
import New.A30.FlagSupply

noncomputable section
namespace New.Data
open Matrix Complex Finset Fintype Filling NumberField
open scoped Classical InnerProductSpace
attribute [local instance low] Fintype.ofFinite
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
variable {P : Parameters} (D : Data P)

private def rootFrame (w : D.filling.chosenPlaces 0) (l : Fin D.shape.n) :
    Matrix D.shape.BesselIndex (Fin l.castSucc) (ResField w.val) :=
  frameImage 1 * inclMatrix (ResField w.val) (Fin.castLE l.castSucc.is_le)

/-- The two fixed-direction costs with the original scaled Poincaré Hilbert–Schmidt weight. -/
def rootDirectionCost (w : D.filling.chosenPlaces 0) (l : Fin D.shape.n) : ℝ :=
  let A := D.rootFrame w l
  let B := (D.filling.latticeMiddle (ResField w.val)).splitGram * A
  let L := fun (s : D.filling.ResidueGL) (v : Fin l.castSucc → ResField w.val) ↦
    A *ᵥ v = s 0 w • (A *ᵥ v)
  let R := fun (s : D.filling.ResidueGL) (v : Fin l.castSucc → ResField w.val) ↦
    B *ᵥ v = invTransposeGL (s 0 w) • (B *ᵥ v)
  Real.sqrt ((card (ResField w.val):ℝ)^card D.shape.BesselIndex) *
    ((∑ s, (TrackA32.fixedDirections L s:ℝ)*D.residueWeight s) +
      (∑ s, (TrackA32.fixedDirections R s:ℝ)*D.residueWeight s))/2

set_option synthInstance.maxHeartbeats 800000 in
private theorem site_minor_weight (w : D.filling.chosenPlaces 0) (l : Fin D.shape.n) :
    (D.levelPrime 0:ℝ) * (∑ s : D.filling.ResidueGL with
      leadingMinor ((D.filling.latticeMiddle (ResField w.val)).frameGram (s 0 w).val) l.castSucc = 0,
      D.residueWeight s) ≤ 2 * ∑ s, D.residueWeight s + D.rootDirectionCost w l := by
  let π : D.filling.ResidueGL →* GL D.shape.BesselIndex (ResField w.val) :=
    MonoidHom.mk' (fun s ↦ s 0 w) (by simp)
  let A := D.rootFrame w l
  let J := (D.filling.latticeMiddle (ResField w.val)).splitGram
  have hgram (s t : D.filling.ResidueGL) :
      inner ℂ (hilbertSchmidtVector ((D.levelRepresentation s ∘ₗ D.scaledPoincare) ∘ₗ
                (D.levelRepresentation s ∘ₗ D.scaledPoincare).adjoint))
              (hilbertSchmidtVector ((D.levelRepresentation t ∘ₗ D.scaledPoincare) ∘ₗ
                (D.levelRepresentation t ∘ₗ D.scaledPoincare).adjoint)) =
      (D.residueWeight (s⁻¹*t):ℂ) := by
    rw [inner_hilbertSchmidtVector_translate D.inner_levelRepresentation]
    rfl
  have hdet (s : D.filling.ResidueGL) :
      ((J*A)ᵀ * (π s).val * A).det =
        leadingMinor ((D.filling.latticeMiddle (ResField w.val)).frameGram (s 0 w).val) l.castSucc := by
    dsimp only [A,rootFrame,J]
    let ι : Fin l.castSucc → D.shape.BesselIndex := D.shape.besselFrame ∘ Fin.castLE l.castSucc.is_le
    rw [show frameImage 1 * inclMatrix (ResField w.val) (Fin.castLE l.castSucc.is_le) =
      inclMatrix (ResField w.val) ι from mul_inclMatrix _ _, mul_inclMatrix,
      mul_inclMatrix, transpose_submatrix, transpose_splitGram]
    rfl
  have h := TrackA32.determinant_of_fixed_directions π A (J*A) D.residueWeight
    (fun s ↦ sq_nonneg _) _ hgram
  dsimp only at h
  simp_rw [hdet] at h
  rw [← show card (ResField w.val) = D.levelPrime 0 from
    card_eq_nat_card.trans (card_resField_eq_levelPrime _ 0 w)]
  exact h

/-- Root mass splits into the witnessed arithmetic mass and a single-site
weighted nullity histogram. This proof does not descend through any deep fixer. -/
theorem root_mass_from_directions (w : D.filling.chosenPlaces 0) :
    ((D.levelPrime 0:ℝ)-2*D.shape.n)*(∑ s, D.residueWeight s) ≤
      (D.levelPrime 0:ℝ)*(∑ s : D.filling.ResidueGL with D.filling.JointMinorWitness s,
        D.residueWeight s) + ∑ l, D.rootDirectionCost w l := by
  let δ (l : Fin D.shape.n) (s : D.filling.ResidueGL) :=
    leadingMinor ((D.filling.latticeMiddle (ResField w.val)).frameGram (s 0 w).val) l.castSucc
  have hu : (∑ s : D.filling.ResidueGL with ¬D.filling.JointMinorWitness s, D.residueWeight s) ≤
      ∑ l : Fin D.shape.n, ∑ s with δ l s = 0, D.residueWeight s := by
    simp only [sum_filter]; rw [sum_comm]
    apply sum_le_sum
    intro s _
    by_cases h : D.filling.JointMinorWitness s
    · simp only [h,not_true_eq_false,ite_false]
      exact sum_nonneg fun l _ ↦ ite_nonneg (sq_nonneg _) le_rfl
    · obtain ⟨l,hl⟩ : ∃ l : Fin D.shape.n, δ l s = 0 := by
        by_contra! hall
        exact h (fun l ↦ ⟨0,w,hall l⟩)
      simp only [h,not_false_eq_true,ite_true]
      simpa [hl] using single_le_sum (f:=fun j ↦ if δ j s = 0 then D.residueWeight s else 0)
        (fun j _ ↦ ite_nonneg (sq_nonneg _) le_rfl) (mem_univ l)
  have hm := mul_le_mul_of_nonneg_left hu (show (0:ℝ) ≤ D.levelPrime 0 by positivity)
  rw [mul_sum (s:=univ) (f:=fun l : Fin D.shape.n ↦ ∑ s with δ l s = 0, D.residueWeight s)] at hm
  have hc := hm.trans (sum_le_sum (fun l _ ↦ D.site_minor_weight w l))
  rw [sum_add_distrib] at hc
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hc
  have hsplit := sum_filter_add_sum_filter_not univ D.filling.JointMinorWitness D.residueWeight
  linear_combination hc + (D.levelPrime 0:ℝ)*hsplit.symm

/-- A witnessed mass plus one weighted histogram budget supplies the unprojected
half of RawSupply on the actual datum at any chosen common price. -/
theorem mixed_of_root_direction_budget [Fintype D.chosenGL] (w : D.filling.chosenPlaces 0) (e : ℝ)
    (budget : (D.levelPrime 0:ℝ)*(∑ s : D.filling.ResidueGL with D.filling.JointMinorWitness s,
        D.residueWeight s) + ∑ l, D.rootDirectionCost w l ≤
        ((D.levelPrime 0:ℝ)-2*D.shape.n)*((1+e)*D.filling.mainSecondMoment)) :
    D.targetDim * ∑ g : D.chosenGL, hilbertSchmidtNorm (D.scaledPoincare.adjoint ∘ₗ
        D.principalRep (D.spaceY 0) g ∘ₗ D.scaledPoincare)^2 ≤
      card D.chosenGL * ((1+e)*D.filling.sourceDim^2) := by
  have hn : (D.shape.n:ℝ) ≤ D.b := D.filling.succ_le_b
  have hp : 2*D.b < (D.levelPrime 0:ℝ) := D.lt_of_hasLogBound
  have hmass := le_of_mul_le_mul_left ((D.root_mass_from_directions w).trans budget)
    (by linarith : 0 < (D.levelPrime 0:ℝ)-2*D.shape.n)
  have hraw : ∑ g : D.chosenGL, hilbertSchmidtNorm (D.scaledPoincare.adjoint ∘ₗ
      D.principalRep (D.spaceY 0) g ∘ₗ D.scaledPoincare)^2 ≤ (1+e)*D.filling.mainSecondMoment := by
    refine le_of_eq_of_le (Eq.symm ?_) hmass
    refine Finset.sum_equiv (κ := D.chosenGL) (Equiv.piCurry _).symm (by simp) fun s _ ↦ ?_
    rw [residueWeight,levelRepresentation_apply]; congr 4
  have hdeg := D.filling.besselDegree_pos
  have hm := mass_pos D.E D.r
  calc _ ≤ (Nat.card D.chosenGL * D.filling.besselDegree * mass D.E D.r) *
        ((1+e)*D.filling.mainSecondMoment) :=
      mul_le_mul D.targetDim_le_card_mul_besselDegree_mul_mass hraw (by positivity) (by positivity)
       _ = _ := by rw [mainSecondMoment,Shape.r,card_rowIndex,Nat.card_eq_fintype_card]; field

end New.Data
