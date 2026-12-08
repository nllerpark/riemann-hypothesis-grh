-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.OrbitalGeometry.WeightedScalarFrame

noncomputable section
open scoped BigOperators Classical
namespace New.Filling
open Matrix NumberField Finset Floors IsHermitianUnit
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : Filling E 𝔰}

/-- Inverse adjoint inverts a scalar multiplier; the Gram normalization is exact. -/
theorem a32_invAdjoint_scalar {F : Type} [Field F]
    (s t : GL 𝔰.BesselIndex F) {z : F} (hz : z ≠ 0) (hst : s.val = z • t.val) :
    (S.invAdjoint s).val = z⁻¹ • (S.invAdjoint t).val := by
  let : Invertible z := invertibleOfNonzero hz
  have hinv : s⁻¹.val = z⁻¹ • t⁻¹.val := by
    rw [GeneralLinearGroup.coe_inv, GeneralLinearGroup.coe_inv, hst,
      Matrix.inv_smul t.val z (Matrix.isUnit_iff_isUnit_det t.val |>.mp t.isUnit), invOf_eq_inv]
  simp only [invAdjoint, MulAut.mul_apply, MulAut.conj_apply, Units.val_mul,
    invTransposeGL_apply, transposeGL, hinv, transpose_smul, mul_smul_comm, smul_mul_assoc]

/-- The actual action at either split orientation is upper-unitriangular on
all frame coordinates. The true orientation uses reduceAboveM, not an informal transpose. -/
theorem a32_reduced_bessel_action_frame_upper {t : S.ResidueGL}
    (ht : t ∈ S.reducedImage besselS) (i : Fin 2) (w : S.chosenPlaces i) (epsilon : Bool)
    (a b : Fin (𝔰.ϱ+1)) (hab : b ≤ a) :
    (S.actionAt t (⟨i,w⟩,epsilon)) (𝔰.besselFrame a) (𝔰.besselFrame b) =
      (1 : Matrix (Fin (𝔰.ϱ+1)) (Fin (𝔰.ϱ+1)) (ResField w.1)) a b := by
  obtain ⟨k,hk,rfl⟩ := ht
  have he := (mem_besselS_iff_frameImage.mp hk) (𝔰.besselFrame a) b
    (by rw [level_besselFrame]; exact hab)
  have hentry : (k : S.GFin).val (𝔰.besselFrame a) (𝔰.besselFrame b) =
      if a = b then 1 else 0 := by
    simpa [frameImage, one_apply, besselFrame_injective.eq_iff] using he
  have hint : intGL.toMatrix ⟨k.val.val,k.property⟩
      (𝔰.besselFrame a) (𝔰.besselFrame b) = (if a=b then 1 else 0 : Ô E) := by
    apply Subtype.ext
    split_ifs with hab'
    · change (k : S.GFin).val (𝔰.besselFrame a) (𝔰.besselFrame b) = 1
      simpa [hab'] using hentry
    · change (k : S.GFin).val (𝔰.besselFrame a) (𝔰.besselFrame b) = 0
      simpa [hab'] using hentry
  rw [actionAt_reduction]
  change S.reduceAboveM (⟨i,w⟩,epsilon)
    (intGL.toMatrix ⟨k.val.val,k.property⟩ (𝔰.besselFrame a) (𝔰.besselFrame b)) = _
  rw [hint]
  by_cases hab' : a = b <;> simp [hab',one_apply]

/-- The actual inverse-adjoint frame-vector fixer at a single site avoids
all nontrivial integral norm-one scalar Bessel cosets. -/
theorem a32_single_dual_frame_vector_avoidsScalarCosets (i : Fin 2) (w : S.chosenPlaces i)
    (d : Fin (𝔰.ϱ+1) → ResField w.1) (hd : d ≠ 0) :
    S.AvoidsScalarCosets (S.vectorFixer w (true, ⟨d,hd⟩) : Set S.ResidueGL) := by
  rintro ζ h_int hζ hne s hs ⟨t,ht,hcoset⟩
  let z : ResField w.1 := New.reduceAt w.1 ⟨ζ,h_int⟩
  have hz : z ≠ 0 := by
    intro hzero
    have he : (s i w).val = 0 := by simpa [z,hzero] using hcoset i w
    exact (s i w).ne_zero he
  have haction : S.actionAt s (⟨i,w⟩,true) = z⁻¹ • S.actionAt t (⟨i,w⟩,true) :=
    S.a32_invAdjoint_scalar (s i w) (t i w) hz (hcoset i w)
  have hfix := mem_vectorFixer.mp hs
  rw [mulVec_frameImage_one_mulVec] at hfix
  let U : Matrix (Fin (𝔰.ϱ+1)) (Fin (𝔰.ϱ+1)) (ResField w.1) :=
    (S.actionAt t (⟨i,w⟩,true)).submatrix 𝔰.besselFrame 𝔰.besselFrame
  have hz_inv : z⁻¹ = 1 := by
    apply A32.WeightedScalarFrame.scalar_eq_one_of_upper_fixed U
      (fun a b hab => S.a32_reduced_bessel_action_frame_upper ht i w true a b hab) hd
    ext a
    have he := congrFun hfix (𝔰.besselFrame a)
    simpa [U,frameImage,Matrix.mulVec,dotProduct,haction,Matrix.smul_apply,smul_eq_mul,
      one_apply,besselFrame_injective.eq_iff,Finset.mul_sum] using he
  apply hne
  apply S.a32_eq_one_of_single_reduceAt_scalar_eq_one hζ h_int i w
  exact inv_eq_one.mp hz_inv

/-- Both actual split orientations, every nonzero frame vector, and a single
selected residue site satisfy the scalar-coset avoidance hypothesis. -/
theorem a32_vectorFixer_avoidsScalarCosets {i : Fin 2} (w : S.chosenPlaces i)
    (d : S.FrameVector w) : S.AvoidsScalarCosets (S.vectorFixer w d : Set S.ResidueGL) := by
  rcases d with ⟨epsilon, d, hd⟩
  cases epsilon
  · exact S.a32_single_frame_vector_avoidsScalarCosets i w d hd
  · exact S.a32_single_dual_frame_vector_avoidsScalarCosets i w d hd

/-- Exact amplitude reduction on every actual shallow fixer. This holds for
both full and cut functions and does not invoke a second-moment bound. -/
theorem a32_vectorFixer_amplitude_eq [HasPrimitiveRoot5040 E] [S.IsAdmissible]
    {i : Fin 2} (w : S.chosenPlaces i) (d : S.FrameVector w) {s : S.ResidueGL}
    (hs : s ∈ S.vectorFixer w d) (side : FullOrCut) (c c' : S.Classes) :
    S.amplitudeSum side (S.ratMiddle E).besselSᶜ c s c' =
      S.amplitudeSum side S.remainingTerms c s c' :=
  (S.a32_vectorFixer_avoidsScalarCosets w d).amplitudeSum_compl_besselS_eq hs c c'

end New.Filling
