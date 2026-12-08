-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.Determinants.StructuralIntrinsicSource
import OrbitalMasses.OrbitalGeometry.StructuralAdelicModuleKernel

/-! Literal quotient of the actual singular-cell row denominator module.
No assertion of finiteness or rank-j generation is made before it is supplied
by the row-lattice geometry. -/
noncomputable section
namespace New.Filling
open NumberField Matrix Module A32.StructuralModuleKernel
open scoped Classical
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰)

def a32IntrinsicDenominator (γ : S.G E) : Submodule (Ô E) (Fin 𝔰.n→𝔸f E) :=
  (S.a32IntrinsicRowSaturation γ).comap ((S.M : Ô E) • LinearMap.id)

abbrev a32IntrinsicQuotient (γ : S.G E) :=
  (S.a32IntrinsicDenominator γ) ⧸
    (S.a32IntrinsicRowLattice γ).comap (S.a32IntrinsicDenominator γ).subtype

/-- The genuine integral class-coordinate rows, reduced by the full original
isotropic row lattice. No selected minor or saturated-row replacement occurs. -/
def a32IntrinsicSourceColor [S.IsAdmissible]
    {c c' c'' : S.Classes} {s s' : S.ResidueGL} {γ γ' : S.G E}
    (hγ : γ∈S.termsOver c s c') (hγ' : γ'∈S.termsOver c s' c'')
    {j : Fin (𝔰.ϱ+2)} (hcell : S.HasCellRank j γ) (hcell' : S.HasCellRank j γ')
    (hj : j.val≤𝔰.ϱ) (hZ : S.frameProducts γ'=S.frameProducts γ) :
    Fin 𝔰.k→S.a32IntrinsicQuotient γ :=
  fun i=>(Submodule.mkQ _)
    ⟨(S.a32IntrinsicSourceCorrection c γ γ') i,
      S.a32_intrinsic_source_rows hγ hγ' hcell hcell' hj hZ i⟩


theorem a32_intrinsic_source_color_kernel [S.IsAdmissible]
    {c c' c'' : S.Classes} {s s' : S.ResidueGL} {γ γ' : S.G E}
    (hγ : γ∈S.termsOver c s c') (hγ' : γ'∈S.termsOver c s' c'')
    {j : Fin (𝔰.ϱ+2)} (hcell : S.HasCellRank j γ) (hcell' : S.HasCellRank j γ')
    (hj : j.val≤𝔰.ϱ) (hZ : S.frameProducts γ'=S.frameProducts γ)
    {r : ℕ} {y : Matrix 𝔰.κ (Fin r) E} {a : GL (Fin r) (𝔸f E)}
    (hL : colLattice (Ô E) (finAdeleMatrix y*a.val) ≤ S.termLattice c c' γ)
    (hL' : colLattice (Ô E) (finAdeleMatrix y*a.val) ≤ S.termLattice c c'' γ') :
    S.a32IntrinsicSourceColor hγ hγ' hcell hcell' hj hZ ∈
      (matrixAction (S.a32CorrectionPairing c (finAdeleMatrix y*a.val)
        (hL.trans inf_le_left))).ker := by
  let W := S.a32IntrinsicDenominator γ
  let T := (S.a32IntrinsicRowLattice γ).comap W.subtype
  let B := S.a32CorrectionPairing c (finAdeleMatrix y*a.val) (hL.trans inf_le_left)
  let x : Fin 𝔰.k→W := fun i=>⟨(S.a32IntrinsicSourceCorrection c γ γ') i,
    S.a32_intrinsic_source_rows hγ hγ' hcell hcell' hj hZ i⟩
  change (matrixAction B) (fun i=>T.mkQ (x i))=0
  funext i
  change (∑ a,B i a • T.mkQ (x a))=0
  simp only [← map_smul,← map_sum]
  apply (Submodule.Quotient.mk_eq_zero T).mpr
  change (∑ a,B i a • x a).val∈S.a32IntrinsicRowLattice γ
  have he : (∑ a,B i a • x a).val=
      ((B.map (Ô E).subtype)*S.a32IntrinsicSourceCorrection c γ γ') i := by
    funext b
    simp [Matrix.mul_apply,x,Subring.smul_def]
  rw [he]
  exact S.a32_intrinsic_source_pairing_rows hL hL' hZ i


end New.Filling
