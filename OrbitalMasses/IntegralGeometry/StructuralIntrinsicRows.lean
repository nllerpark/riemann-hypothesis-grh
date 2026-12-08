-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.OrbitalGeometry.StructuralSingularCellFactor
import OrbitalMasses.Determinants.WeightedClassCorrection

/-! Actual source rows for intrinsic singular-cell correction modules.
The finite row module is not assumed to equal a scalar residue ring. -/
noncomputable section
namespace New.Filling
open NumberField Matrix Module
open scoped Classical
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰)

def a32NormalizedMiddleDifference (γ γ' : S.G E) : Matrix 𝔰.κ (Fin 𝔰.n) E :=
  (S.M:E)⁻¹ • (framePartX₀ γ'-framePartX₀ γ)

def a32IntrinsicRowLattice (γ : S.G E) : Submodule (Ô E) (Fin 𝔰.n→𝔸f E) :=
  colLattice (Ô E) (finAdeleMatrix (isotropicRows (S.frameProducts γ)))ᵀ

def a32IntrinsicRowSaturation (γ : S.G E) : Submodule (Ô E) (Fin 𝔰.n→𝔸f E) :=
  intVectors (Ô E) (Fin 𝔰.n) ⊓
    (colSpan (finAdeleMatrix (isotropicRows (S.frameProducts γ)))ᵀ).restrictScalars (Ô E)

theorem IsLift.a32_intrinsic_pairing {γ γ' : S.G E} {r : ℕ}
    {y : Matrix 𝔰.κ (Fin r) E} {a : GL (Fin r) (𝔸f E)}
    {w w' : Matrix (Fin 𝔰.ϱ) (Fin r) E}
    (hw : IsLift γ y a w) (hw' : IsLift γ' y a w')
    (hZ : S.frameProducts γ'=S.frameProducts γ) :
    yᴴ*S.a32NormalizedMiddleDifference γ γ'=(w-w')ᴴ*isotropicRows (S.frameProducts γ) := by
  have hM : (S.M:E)≠0 := by exact_mod_cast (zero_lt_two.trans_le S.two_le_M).ne'
  have hdiff : (framePartX₀ γ'-framePartX₀ γ)ᴴ*y=
      (S.M:E) • ((isotropicRows (S.frameProducts γ))ᴴ*(w-w')) := by
    have he := hw'.orthogonal
    rw [hZ] at he
    rw [Matrix.conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub,smul_sub]
    have h1 := eq_neg_of_add_eq_zero_left hw.orthogonal
    have h2 := eq_neg_of_add_eq_zero_left he
    rw [h1,h2]
    abel
  have hn : (S.a32NormalizedMiddleDifference γ γ')ᴴ*y=
      (isotropicRows (S.frameProducts γ))ᴴ*(w-w') := by
    rw [a32NormalizedMiddleDifference,Matrix.conjTranspose_smul,Matrix.smul_mul,
      star_inv₀,star_natCast,hdiff,smul_smul,inv_mul_cancel₀ hM,one_smul]
  have hh := congrArg Matrix.conjTranspose hn
  simpa only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose] using hh

theorem IsLift.a32_intrinsic_pairing_rows {γ γ' : S.G E} {r : ℕ}
    {y : Matrix 𝔰.κ (Fin r) E} {a : GL (Fin r) (𝔸f E)}
    {w w' : Matrix (Fin 𝔰.ϱ) (Fin r) E}
    (hw : IsLift γ y a w) (hw' : IsLift γ' y a w')
    (hZ : S.frameProducts γ'=S.frameProducts γ) (i : Fin r) :
    ((finAdeleMatrix y*a.val)ᴴ*finAdeleMatrix (S.a32NormalizedMiddleDifference γ γ')) i ∈
      S.a32IntrinsicRowLattice γ := by
  let C := (finAdeleMatrix (w-w')*a.val)ᴴ
  have hC : IsIntMatrix (Ô E) C := by
    have he : finAdeleMatrix (w-w')=finAdeleMatrix w-finAdeleMatrix w' := by
      ext i j;simp [finAdeleMatrix]
    dsimp only [C]
    rw [he,Matrix.sub_mul]
    exact (hw.isIntMatrix.sub hw'.isIntMatrix).conjTranspose
  have he : (finAdeleMatrix y*a.val)ᴴ*finAdeleMatrix (S.a32NormalizedMiddleDifference γ γ')=
      C*finAdeleMatrix (isotropicRows (S.frameProducts γ)) := by
    rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,← finAdeleMatrix_conjTranspose,
      ← finAdeleMatrix_mul,hw.a32_intrinsic_pairing S hw' hZ,finAdeleMatrix_mul]
    simp only [C,Matrix.conjTranspose_mul,finAdeleMatrix_conjTranspose,Matrix.mul_assoc]
  rw [he]
  refine ⟨C i,hC i,?_⟩
  apply funext
  intro b
  change (∑ a : Fin 𝔰.ϱ,finAdeleMatrix (isotropicRows (S.frameProducts γ)) a b*C i a)=
    ∑ a : Fin 𝔰.ϱ,C i a*finAdeleMatrix (isotropicRows (S.frameProducts γ)) a b
  exact Finset.sum_congr rfl (fun _ _=>mul_comm _ _)

theorem a32_proper_middle_difference_factor {j : Fin (𝔰.ϱ+2)} {γ γ' : S.G E}
    (hcell : S.HasCellRank j γ) (hcell' : S.HasCellRank j γ')
    (hj : j.val≤𝔰.ϱ) (hZ : S.frameProducts γ'=S.frameProducts γ) :
    ∃ η : Matrix 𝔰.κ (Fin 𝔰.ϱ) E,
      S.a32NormalizedMiddleDifference γ γ'=η*isotropicRows (S.frameProducts γ) := by
  refine ⟨(S.M:E)⁻¹ •
    ((framePartX₀ γ'*(paddedLeading j (S.frameProducts γ'))⁻¹).submatrix id Fin.castSucc-
     (framePartX₀ γ*(paddedLeading j (S.frameProducts γ))⁻¹).submatrix id Fin.castSucc),?_⟩
  rw [Matrix.smul_mul,Matrix.sub_mul,← hZ]
  rw [← hcell'.a32_middle_isotropic_factor S hj]
  rw [hZ,← hcell.a32_middle_isotropic_factor S hj]
  rfl

end New.Filling
