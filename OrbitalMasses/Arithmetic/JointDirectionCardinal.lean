-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.FourierAnalysis.JointVarianceConsumer
noncomputable section
open scoped Classical
namespace New.Data
open Matrix Finset NumberField
open TrackA36.Histogram A32.JointVariance
attribute [local instance low] Fintype.ofFinite
attribute [local instance 2000] TrackA35.Cumulative.Rebuilt.TrackA34.Repriced.New.Data.instIsAdmissibleEFilling
set_option synthInstance.maxHeartbeats 800000
variable {P : Parameters} (D : Data P)

/-- The actual leading-minor frame is an inclusion of independent basis vectors. -/
theorem cumulativePairIncidenceFrame_injective (i : Fin 2) (w : D.filling.chosenPlaces i)
    (l : Fin D.shape.n) : Function.Injective (D.cumulativePairIncidenceFrame i w l).mulVec := by
  let ι : Fin l.castSucc ↪ D.shape.BesselIndex :=
    ⟨D.shape.besselFrame ∘ Fin.castLE l.castSucc.is_le,
      besselFrame_injective.comp (Fin.castLE_injective _)⟩
  have he : D.cumulativePairIncidenceFrame i w l = inclMatrix (ResField w.val) ι :=
    mul_inclMatrix _ _
  rw [he]
  exact inclMatrix_mulVecLin_injective ι (ResField w.val)

/-- Both primal and splitGram-dual actual directions are nonzero. -/
theorem jointDirectionImage_ne_zero (i : Fin 2) (w : D.filling.chosenPlaces i)
    (l : Fin D.shape.n) (dual : Bool) (v : D.JointDirectionIndex i w l) :
    D.jointDirectionImage i w l dual v ≠ 0 := by
  have hv : D.cumulativePairIncidenceFrame i w l *ᵥ v.val ≠ 0 := by
    intro he
    apply v.property
    apply D.cumulativePairIncidenceFrame_injective i w l
    simpa using he
  cases dual
  · exact hv
  · change ((D.filling.latticeMiddle (ResField w.val)).splitGram *
        D.cumulativePairIncidenceFrame i w l) *ᵥ v.val ≠ 0
    rw [← Matrix.mulVec_mulVec]
    let : StarRing (ResField w.val) := starRingOfComm
    have hunit : IsUnit (D.filling.latticeMiddle (ResField w.val)).splitGram := by
      obtain ⟨_, u, _, he⟩ :=
        (D.filling.isUnimodular_latticeMiddle (F := ResField w.val) (R := ⊤)).splitGram
      exact ⟨u, he⟩
    have hi := Matrix.mulVec_injective_iff_isUnit.mpr hunit
    intro he
    apply hv
    apply hi
    simpa using he

/-- Other places are unrestricted: the coordinate projection and its inverse-transpose twist are onto. -/
theorem jointPrimeDirection_index (i : Fin 2) (w : D.filling.chosenPlaces i)
    (l : Fin D.shape.n) (dual : Bool) (v : D.JointDirectionIndex i w l) :
    (D.jointPrimeDirection i w l dual v).index =
      Fintype.card (ResField w.val) ^ Fintype.card D.shape.BesselIndex - 1 := by
  let siteRep : PrimeGroup D i →* GL D.shape.BesselIndex (ResField w.val) :=
    MonoidHom.mk' (fun s ↦ s w) (by simp)
  have hs : Function.Surjective siteRep := by
    intro g
    refine ⟨Function.update 1 w g, ?_⟩
    simp [siteRep]
  have ht : Function.Surjective (invTransposeGL.toMonoidHom.comp siteRep) :=
    invTransposeGL.surjective.comp hs
  have hv := D.jointDirectionImage_ne_zero i w l dual v
  have he := New.index_stabilizer_GL_vector hv
  rw [Nat.card_eq_fintype_card] at he
  unfold jointPrimeDirection
  cases dual
  · exact (Subgroup.index_comap_of_surjective _ hs).trans he
  · exact (Subgroup.index_comap_of_surjective _ ht).trans he

/-- Exact cardinal ratio retaining the full chosen-prime product group. -/
theorem jointPrimeDirection_card_mul (i : Fin 2) (w : D.filling.chosenPlaces i)
    (l : Fin D.shape.n) (dual : Bool) (v : D.JointDirectionIndex i w l) :
    Fintype.card (D.jointPrimeDirection i w l dual v) *
      (Fintype.card (ResField w.val) ^ Fintype.card D.shape.BesselIndex - 1) =
      Fintype.card (PrimeGroup D i) := by
  have he := (D.jointPrimeDirection i w l dual v).card_mul_index
  rw [D.jointPrimeDirection_index] at he
  simpa only [Nat.card_eq_fintype_card] using he


/-- The actual rank is at least twice every selected minor order. -/
theorem joint_cardinal_rank_bounds (l : Fin D.shape.n) :
    2 * l.val ≤ Fintype.card D.shape.BesselIndex ∧ Fintype.card D.shape.BesselIndex ≠ 0 := by
  have hr : Fintype.card D.shape.BesselIndex = D.shape.ϱ + (D.shape.k + 1) + D.shape.ϱ := by
    simp [Shape.BesselIndex, SplitIndex, Shape.MiddleIndex, Shape.k, Nat.add_assoc]
  have hl := l.isLt
  change l.val < D.shape.ϱ + 1 at hl
  omega

/-- Every nonzero coordinate vector is counted once; l=0 consequently has an empty inventory. -/
theorem jointDirectionIndex_card (i : Fin 2) (w : D.filling.chosenPlaces i) (l : Fin D.shape.n) :
    Fintype.card (D.JointDirectionIndex i w l) = Fintype.card (ResField w.val) ^ l.val - 1 := by
  unfold JointDirectionIndex
  rw [Fintype.card_subtype_compl]
  simp

@[simp]
theorem jointDirectionIndex_zero_card (i : Fin 2) (w : D.filling.chosenPlaces i) :
    Fintype.card (D.JointDirectionIndex i w 0) = 0 := by
  rw [D.jointDirectionIndex_card]
  simp

/-- Real cardinal formula with the natural subtraction converted only after its positivity check. -/
theorem jointPrimeDirection_card_eq (i : Fin 2) (w : D.filling.chosenPlaces i)
    (l : Fin D.shape.n) (dual : Bool) (v : D.JointDirectionIndex i w l) :
    (Fintype.card (D.jointPrimeDirection i w l dual v) : ℝ) =
      (Fintype.card (PrimeGroup D i) : ℝ) /
        ((Fintype.card (ResField w.val) : ℝ) ^ Fintype.card D.shape.BesselIndex - 1) := by
  have hq : 1 < (Fintype.card (ResField w.val) : ℝ) := by exact_mod_cast (Fintype.one_lt_card (α := ResField w.val))
  have hpow : 1 < (Fintype.card (ResField w.val) : ℝ) ^ Fintype.card D.shape.BesselIndex :=
    one_lt_pow₀ hq (D.joint_cardinal_rank_bounds l).2
  have hnat : 1 ≤ Fintype.card (ResField w.val) ^ Fintype.card D.shape.BesselIndex :=
    one_le_pow₀ (by exact Nat.le_of_lt (Fintype.one_lt_card (α := ResField w.val)))
  have he := congrArg (fun n : ℕ => (n : ℝ)) (D.jointPrimeDirection_card_mul i w l dual v)
  simp only [Nat.cast_mul, Nat.cast_sub hnat, Nat.cast_pow, Nat.cast_one] at he
  exact (eq_div_iff (by linarith : (Fintype.card (ResField w.val) : ℝ) ^ Fintype.card D.shape.BesselIndex - 1 ≠ 0)).mpr he

end New.Data
