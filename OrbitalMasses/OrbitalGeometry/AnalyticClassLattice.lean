-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import New.Spanning.RemainingTerms.LatticesOfCorank

/-! The actual class lattice has discriminant N^f, not one. The chosen class
representative is an adelic unitary matrix; the distinguished coordinate is
multiplied by piN. This is an exact basis computation, not an averaged bound. -/
noncomputable section
namespace New.Filling
open NumberField Matrix Module
open scoped Classical
variable {E : Type} [Field E] [CMType E] [HasPrimitiveRoot5040 E]
variable {𝔰 : Shape} (S : Filling E 𝔰)

/-- Actual integral distinguished-coordinate scaling, with its exact inverse. -/
def a32PiScale : GL 𝔰.κ (𝔸f E) where
  val := scaleAt S.piN.val 𝔰.k₀
  inv := scaleAt S.piN⁻¹.val 𝔰.k₀
  val_inv := by
    change diagonal _ * diagonal _ = _
    rw [Matrix.diagonal_mul_diagonal]
    apply Matrix.ext
    intro i j
    by_cases hi : i=𝔰.k₀ <;> simp [Matrix.diagonal_apply,Matrix.one_apply,hi]
  inv_val := by
    change diagonal _ * diagonal _ = _
    rw [Matrix.diagonal_mul_diagonal]
    apply Matrix.ext
    intro i j
    by_cases hi : i=𝔰.k₀ <;> simp [Matrix.diagonal_apply,Matrix.one_apply,hi]

def a32ClassLatticeBasis (c : S.Classes) : GL 𝔰.κ (𝔸f E) := c.out.val*S.a32PiScale

omit [HasPrimitiveRoot5040 E] in
/-- Exact equivalence of the rectangular lattice-coordinate integrality test
and the square inverse basis; no denominator is discarded. -/
theorem a32_middle_integrality_iff {m : Type*} (l : Matrix 𝔰.κ m (𝔸f E)) :
    IsIntMatrix (Ô E) (middleInclusionMatrix 𝔰 S.piN*l) ↔
    IsIntMatrix (Ô E) (S.a32PiScale⁻¹.val*l) := by
  constructor
  · intro hl
    obtain ⟨ha,hr⟩ := S.isIntMatrix_middleInclusionMatrix_mul_iff.mp hl
    apply isIntMatrix_scaleAt_mul_iff.mpr
    exact ⟨fun j => mem_span_unit_iff.mp (hr j),fun i _ j => ha i j⟩
  · exact S.isIntMatrix_middleInclusionMatrix_mul_of_scaleAt

omit [HasPrimitiveRoot5040 E] in
/-- The class lattice is literally the integral span of this adelic basis. -/
theorem a32_classLattice_eq_col (c : S.Classes) :
    S.classLatticeX₀ c = colLattice (Ô E) (S.a32ClassLatticeBasis c).val := by
  let B := S.a32ClassLatticeBasis c
  have hc (v : 𝔰.κ → 𝔸f E) :
      v ∈ S.classLatticeX₀ c ↔ B⁻¹.val *ᵥ v ∈ intVectors (Ô E) 𝔰.κ := by
    have he := S.a32_middle_integrality_iff (c.out⁻¹.val.val*replicateCol Unit v)
    have hB : B⁻¹.val = S.a32PiScale⁻¹.val*c.out⁻¹.val.val := by
      simp [B,a32ClassLatticeBasis]
    rw [hB]
    change (∀ i, (S.classCoordX₀ c*ᵥv) i ∈ Ô E) ↔
      ∀ i, ((S.a32PiScale⁻¹.val*c.out⁻¹.val.val)*ᵥv) i ∈ Ô E
    simpa only [classCoordX₀,← Matrix.mul_assoc,← Matrix.replicateCol_mulVec,
      IsIntMatrix,Matrix.replicateCol_apply,forall_const,Matrix.mulVec_mulVec] using he
  ext v
  rw [hc]
  constructor
  · intro hv
    exact ⟨B⁻¹.val*ᵥv,hv,by simp [B,Matrix.mulVec_mulVec]⟩
  · rintro ⟨w,hw,rfl⟩
    simpa [B,Matrix.mulVec_mulVec] using hw

omit [HasPrimitiveRoot5040 E] in
/-- The exact Gram determinant of the class basis is N, as a finite adele. -/
theorem a32_classBasis_gram_det (c : S.Classes) :
    (((S.a32ClassLatticeBasis c).val)ᴴ*(S.a32ClassLatticeBasis c).val).det =
      (S.N : 𝔸f E) := by
  have hu : c.out.val.valᴴ*c.out.val.val=1 := by
    have h := c.out.property
    change c.out.val.valᴴ*1*c.out.val.val=1 at h
    simpa only [Matrix.mul_one] using h
  have hg : ((S.a32ClassLatticeBasis c).val)ᴴ*(S.a32ClassLatticeBasis c).val =
      S.a32PiScale.valᴴ*S.a32PiScale.val := by
    simp only [a32ClassLatticeBasis,Units.val_mul,Matrix.conjTranspose_mul]
    calc _ = S.a32PiScale.valᴴ*(c.out.val.valᴴ*c.out.val.val)*S.a32PiScale.val := by
              simp only [Matrix.mul_assoc]
         _ = _ := by rw [hu,Matrix.mul_one]
  rw [hg]
  have hd : (S.a32PiScale.valᴴ*S.a32PiScale.val) = scaleAt (S.N : 𝔸f E) 𝔰.k₀ := by
    change (diagonal _)ᴴ * diagonal _ = diagonal _
    rw [Matrix.diagonal_conjTranspose,Matrix.diagonal_mul_diagonal]
    apply congrArg Matrix.diagonal
    funext i
    by_cases hi : i=𝔰.k₀ <;> simp [hi,mul_comm,← S.piN_mul_star]
  rw [hd,Matrix.det_diagonal]
  simp


end New.Filling
