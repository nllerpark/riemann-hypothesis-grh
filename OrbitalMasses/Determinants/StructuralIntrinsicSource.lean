-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.IntegralGeometry.StructuralIntrinsicRows
import OrbitalMasses.OrbitalGeometry.WeightedActualCorrectionQuotient

/-! Literal class-coordinate correction rows lie in M^-1 times the saturated
actual isotropic row lattice, and their actual pairing rows lie in that row
lattice itself. These are source facts, not hypotheses on an abstract weight. -/
noncomputable section
namespace New.Filling
open NumberField Matrix Module
open scoped Classical
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰)

def a32IntrinsicSourceCorrection (c : S.Classes) (γ γ' : S.G E) :
    Matrix (Fin 𝔰.k) (Fin 𝔰.n) (𝔸f E) :=
  S.a32ClassBasisCoordinates c*finAdeleMatrix (S.a32NormalizedMiddleDifference γ γ')

theorem a32_intrinsic_source_scaled (c : S.Classes) (γ γ' : S.G E) :
    (S.M:𝔸f E) • S.a32IntrinsicSourceCorrection c γ γ'=
      S.a32ClassBasisCoordinates c*finAdeleMatrix (framePartX₀ γ'-framePartX₀ γ) := by
  have hM : (S.M:E)≠0 := by exact_mod_cast (zero_lt_two.trans_le S.two_le_M).ne'
  have he : (S.M:E) • S.a32NormalizedMiddleDifference γ γ'=framePartX₀ γ'-framePartX₀ γ := by
    rw [a32NormalizedMiddleDifference,smul_smul,mul_inv_cancel₀ hM,one_smul]
  have hf := congrArg (fun A : Matrix 𝔰.κ (Fin 𝔰.n) E=>
    S.a32ClassBasisCoordinates c*finAdeleMatrix A) he
  simpa only [finAdeleMatrix_smul,Matrix.mul_smul,map_natCast,a32IntrinsicSourceCorrection] using hf

theorem a32_intrinsic_source_rows [S.IsAdmissible]
    {c c' c'' : S.Classes} {s s' : S.ResidueGL} {γ γ' : S.G E}
    (hγ : γ∈S.termsOver c s c') (hγ' : γ'∈S.termsOver c s' c'')
    {j : Fin (𝔰.ϱ+2)} (hcell : S.HasCellRank j γ) (hcell' : S.HasCellRank j γ')
    (hj : j.val≤𝔰.ϱ) (hZ : S.frameProducts γ'=S.frameProducts γ) (i : Fin 𝔰.k) :
    (S.M:𝔸f E) • (S.a32IntrinsicSourceCorrection c γ γ') i ∈
      S.a32IntrinsicRowSaturation γ := by
  have hi : IsIntMatrix (Ô E) ((S.M:𝔸f E) • S.a32IntrinsicSourceCorrection c γ γ') := by
    rw [S.a32_intrinsic_source_scaled,S.a32_classBasis_coordinates_integral_iff]
    intro a b
    exact col_framePartX₀_sub_mem hγ hγ' hZ b a
  obtain ⟨η,hη⟩ := S.a32_proper_middle_difference_factor hcell hcell' hj hZ
  have he : S.a32IntrinsicSourceCorrection c γ γ'=
      (S.a32ClassBasisCoordinates c*finAdeleMatrix η)*
        finAdeleMatrix (isotropicRows (S.frameProducts γ)) := by
    rw [a32IntrinsicSourceCorrection,hη,finAdeleMatrix_mul,Matrix.mul_assoc]
  refine ⟨hi i,?_⟩
  change (S.M:𝔸f E) • (S.a32IntrinsicSourceCorrection c γ γ') i ∈
    colSpan (finAdeleMatrix (isotropicRows (S.frameProducts γ)))ᵀ
  rw [he]
  refine ⟨(S.M:𝔸f E) • (S.a32ClassBasisCoordinates c*finAdeleMatrix η) i,?_⟩
  apply funext
  intro b
  change (∑ a : Fin 𝔰.ϱ,finAdeleMatrix (isotropicRows (S.frameProducts γ)) a b*
      ((S.M:𝔸f E)*(S.a32ClassBasisCoordinates c*finAdeleMatrix η) i a))=
    (S.M:𝔸f E)*∑ a : Fin 𝔰.ϱ,(S.a32ClassBasisCoordinates c*finAdeleMatrix η) i a*
      finAdeleMatrix (isotropicRows (S.frameProducts γ)) a b
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _=>by ring)

theorem a32_intrinsic_source_pairing_rows
    {c c' c'' : S.Classes} {γ γ' : S.G E} {r : ℕ}
    {y : Matrix 𝔰.κ (Fin r) E} {a : GL (Fin r) (𝔸f E)}
    (hL : colLattice (Ô E) (finAdeleMatrix y*a.val) ≤ S.termLattice c c' γ)
    (hL' : colLattice (Ô E) (finAdeleMatrix y*a.val) ≤ S.termLattice c c'' γ')
    (hZ : S.frameProducts γ'=S.frameProducts γ) (i : Fin r) :
    (((S.a32CorrectionPairing c (finAdeleMatrix y*a.val) (hL.trans inf_le_left)).map (Ô E).subtype)*
      S.a32IntrinsicSourceCorrection c γ γ') i ∈ S.a32IntrinsicRowLattice γ := by
  obtain ⟨w,hw⟩ := exists_isLift hL
  obtain ⟨w',hw'⟩ := exists_isLift hL'
  have he : ((S.a32CorrectionPairing c (finAdeleMatrix y*a.val) (hL.trans inf_le_left)).map (Ô E).subtype)*
      S.a32IntrinsicSourceCorrection c γ γ'=
      (finAdeleMatrix y*a.val)ᴴ*finAdeleMatrix (S.a32NormalizedMiddleDifference γ γ') := by
    change (((finAdeleMatrix y*a.val)ᴴ*S.a32ClassBasisColumns c)*
      (S.a32ClassBasisCoordinates c*finAdeleMatrix (S.a32NormalizedMiddleDifference γ γ')))=_
    rw [← Matrix.mul_assoc,Matrix.mul_assoc _ (S.a32ClassBasisColumns c),
      S.a32_classBasis_columns_coordinates,Matrix.mul_one]
  rw [he]
  exact hw.a32_intrinsic_pairing_rows S hw' hZ i

end New.Filling
