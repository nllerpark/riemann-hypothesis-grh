-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.Determinants.StructuralCorrectionDenominator
import OrbitalMasses.FourierAnalysis.WeightedActualPhaseCount

/-! Actual common corank-one containment forces the canonical residuals onto
one norm-one phase orbit at fixed Gram. This is separate from lifting the
remaining rational row correction into the class-level unipotent group. -/
noncomputable section
namespace New.Filling
open NumberField Matrix Module
open scoped Classical
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰)

/-- The cofactor vector is killed by the actual isotropic Gram rows. -/
theorem a32_isotropicRows_cofactor_zero (γ : S.G E) :
    isotropicRows (S.frameProducts γ) *ᵥ S.a32CofactorVector γ=0 := by
  ext i
  have h := congrFun (S.a32_cofactor_mul γ) i.castSucc
  simpa [isotropicRows,Matrix.mulVec,dotProduct,Pi.single_apply,Shape.top] using h

/-- The actual integral lift equation places the canonical residual in the
orthogonal complement of the rational common-lattice span. -/
theorem IsLift.a32_cofactor_residual_mem {γ : S.G E} {r : ℕ}
    {y : Matrix 𝔰.κ (Fin r) E} {a : GL (Fin r) (𝔸f E)}
    {w : Matrix (Fin 𝔰.ϱ) (Fin r) E} (hw : IsLift γ y a w) :
    S.a32CofactorResidual γ ∈ yᴴ.mulVecLin.ker := by
  have he := congrArg (fun X : Matrix (Fin 𝔰.n) (Fin r) E =>
    Xᴴ *ᵥ S.a32CofactorVector γ) hw.orthogonal
  simp only [Matrix.conjTranspose_add,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_smul,star_natCast,Matrix.conjTranspose_conjTranspose,
    Matrix.add_mulVec,Matrix.smul_mulVec,← Matrix.mulVec_mulVec,
    S.a32_isotropicRows_cofactor_zero,Matrix.mulVec_zero,smul_zero,add_zero,
    Matrix.conjTranspose_zero,Matrix.zero_mulVec] at he
  exact he

/-- The exact discriminant scales by the norm of the cofactor-residual phase. -/
theorem a32_termDisc_eq_phase_norm_mul {γ γ' : S.G E} {ζ : E}
    (hp : S.a32CofactorResidual γ'=ζ • S.a32CofactorResidual γ) :
    S.termDisc γ'=(ζ*star ζ)*S.termDisc γ := by
  rw [← S.a32_cofactor_residual_norm_identity γ',hp,
    ← S.a32_cofactor_residual_norm_identity γ]
  simp only [star_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul]
  ring

/-- A common maximal-rank nonsingular lattice supplies a single exact
norm-one residual phase. Endpoint classes may differ. -/
theorem a32_common_corank_one_residual_phase
    {c c' c'' : S.Classes} {γ γ' : S.G E} {r : ℕ}
    {y : Matrix 𝔰.κ (Fin r) E} {a : GL (Fin r) (𝔸f E)}
    (hy : HasLeftInv y) (hr : r+1=𝔰.k)
    (hL : colLattice (Ô E) (finAdeleMatrix y*a.val) ≤ S.termLattice c c' γ)
    (hL' : colLattice (Ô E) (finAdeleMatrix y*a.val) ≤ S.termLattice c c'' γ')
    (hZ : S.frameProducts γ'=S.frameProducts γ) (hd : S.termDisc γ ≠ 0) :
    ∃ ζ : E, ζ*star ζ=1 ∧ S.a32CofactorResidual γ'=ζ • S.a32CofactorResidual γ := by
  obtain ⟨w,hw⟩ := exists_isLift hL
  obtain ⟨w',hw'⟩ := exists_isLift hL'
  let v : yᴴ.mulVecLin.ker := ⟨S.a32CofactorResidual γ,hw.a32_cofactor_residual_mem S⟩
  have hv : v ≠ 0 := by
    intro hz
    exact S.a32_cofactor_residual_ne_zero hd (congrArg Subtype.val hz)
  have hdim : finrank E yᴴ.mulVecLin.ker=1 := a32_corank_one_correction_dimension hy hr
  obtain ⟨ζ,hζ⟩ := (finrank_eq_one_iff_of_nonzero' v hv).mp hdim
    ⟨S.a32CofactorResidual γ',hw'.a32_cofactor_residual_mem S⟩
  have hp : S.a32CofactorResidual γ'=ζ • S.a32CofactorResidual γ :=
    (congrArg Subtype.val hζ).symm
  refine ⟨ζ,?_,hp⟩
  have hδ : S.termDisc γ'=S.termDisc γ := by simp only [termDisc,hZ]
  have he := S.a32_termDisc_eq_phase_norm_mul hp
  rw [hδ] at he
  exact (mul_right_cancel₀ hd) (he.symm.trans (one_mul _).symm)

/-- Every actual source term in a common-corank-one fixed-Gram family lies
in the previously independently priced actual phase set. -/
theorem a32_common_corank_one_mem_residualPhases
    {c c' c'' : S.Classes} {s' : S.ResidueGL} {γ γ' : S.G E} {r : ℕ}
    {y : Matrix 𝔰.κ (Fin r) E} {a : GL (Fin r) (𝔸f E)}
    (hy : HasLeftInv y) (hr : r+1=𝔰.k)
    (hL : colLattice (Ô E) (finAdeleMatrix y*a.val) ≤ S.termLattice c c' γ)
    (hL' : colLattice (Ô E) (finAdeleMatrix y*a.val) ≤ S.termLattice c c'' γ')
    (hγ' : γ' ∈ S.termsOver c s' c'')
    (hZ : S.frameProducts γ'=S.frameProducts γ) (hd : S.termDisc γ ≠ 0) :
    ∃ ζ ∈ S.a32ResidualPhases c γ, S.a32CofactorResidual γ'=ζ • S.a32CofactorResidual γ := by
  obtain ⟨ζ,hζ,hp⟩ := S.a32_common_corank_one_residual_phase hy hr hL hL' hZ hd
  exact ⟨ζ,⟨hζ,c'',s',γ',hγ',hp⟩,hp⟩

end New.Filling
