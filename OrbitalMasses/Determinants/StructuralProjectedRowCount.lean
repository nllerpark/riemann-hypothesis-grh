-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.Determinants.StructuralProjectedRows

/-! Finiteness and a sufficient cardinal bound for the literal projected row
quotient. Only the actual integral leading rows are used; no freeness of a
saturated lattice is assumed. -/
noncomputable section
namespace New.Filling
open NumberField Matrix Module
open scoped Classical
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰) [S.IsAdmissible]

def a32IntegralLeadingMatrix {c c' : S.Classes} {s : S.ResidueGL} {γ : S.G E}
    (hγ : γ∈S.termsOver c s c') (j : Fin (𝔰.ϱ+2)) : Matrix (Fin j.val) (Fin j.val) (Ô E) :=
  fun a b=>⟨algebraMap E (𝔸f E) (S.frameProducts γ (Fin.castLE j.is_le a) (Fin.castLE j.is_le b)),
    algebraMap_mem_Ô.mpr (isIntegral_frameProducts hγ _ _)⟩

theorem a32_leading_range_le_projected {c c' : S.Classes} {s : S.ResidueGL} {γ : S.G E}
    (hγ : γ∈S.termsOver c s c') (j : Fin (𝔰.ϱ+2)) (hj : j.val≤𝔰.ϱ) :
    (((S.M:Ô E) • (S.a32IntegralLeadingMatrix hγ j)ᵀ).mulVecLin).range ≤
      S.a32ProjectedRowModulus j γ := by
  let W := S.a32IntrinsicDenominator γ
  let T := (S.a32IntrinsicRowLattice γ).comap W.subtype
  let P := finAdeleMatrix (isotropicRows (S.frameProducts γ))
  have hrow (a : Fin 𝔰.ϱ) : P a∈S.a32IntrinsicRowSaturation γ := by
    constructor
    · intro b
      exact algebraMap_mem_Ô.mpr (isIntegral_frameProducts hγ _ _)
    · exact ⟨Pi.single a 1,by simp [P,Matrix.row]⟩
  let v : Fin j.val→W := fun a=>⟨P (Fin.castLE hj a),
    (S.a32IntrinsicRowSaturation γ).smul_mem (S.M:Ô E) (hrow _)⟩
  have hv (a : Fin j.val) : v a∈T :=
    col_mem_colLattice (R:=Ô E) (M:=Pᵀ) (Fin.castLE hj a)
  rintro _ ⟨x,rfl⟩
  refine ⟨∑ a,x a • v a,T.sum_mem fun a _=>T.smul_mem _ (hv a),?_⟩
  rw [map_sum]
  simp only [map_smul]
  funext b
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  change (∑ a,x a*S.a32ScaledRowPrefix j γ (v a) b)=
    (S.M:Ô E)*∑ a,(S.a32IntegralLeadingMatrix hγ j) a b*x a
  rw [Finset.mul_sum]
  simp only [← mul_assoc]
  apply Finset.sum_congr rfl
  intro a _
  apply Subtype.ext
  change (x a:𝔸f E)*((S.M:𝔸f E)*P (Fin.castLE hj a) (Fin.castLE j.is_le b))=
    ((S.M:𝔸f E)*P (Fin.castLE hj a) (Fin.castLE j.is_le b))*(x a:𝔸f E)
  exact mul_comm _ _

theorem a32_projected_row_finite_card [HasPrimitiveRoot5040 E] {c c' : S.Classes} {s : S.ResidueGL} {γ : S.G E}
    (hγ : γ∈S.termsOver c s c') {j : Fin (𝔰.ϱ+2)}
    (hcell : S.HasCellRank j γ) (hj : j.val≤𝔰.ϱ) :
    Finite (S.a32ProjectedRowQuotient j γ) ∧
    (Nat.card (S.a32ProjectedRowQuotient j γ):ℝ) ≤
      genIndex (algebraMap E (𝔸f E) ((S.M:E)^j.val*leadingMinor (S.frameProducts γ) j)) := by
  let G := (S.M:Ô E) • (S.a32IntegralLeadingMatrix hγ j)ᵀ
  have hG : G.map (Ô E).subtype=finAdeleMatrix
      ((S.M:E) • ((S.frameProducts γ).submatrix (Fin.castLE j.is_le) (Fin.castLE j.is_le))ᵀ) := by
    ext a b
    simp only [G,Matrix.map_apply,Matrix.smul_apply,Matrix.transpose_apply,
      a32IntegralLeadingMatrix,Matrix.submatrix_apply,finAdeleMatrix,smul_eq_mul,map_mul,map_natCast]
    rfl
  have hdet : (G.map (Ô E).subtype).det=
      algebraMap E (𝔸f E) ((S.M:E)^j.val*leadingMinor (S.frameProducts γ) j) := by
    rw [hG]
    change ((algebraMap E (𝔸f E)).mapMatrix _).det=_
    rw [← RingHom.map_det]
    simp only [Matrix.det_smul,Matrix.det_transpose,Fintype.card_fin,leadingMinor]
  have hM : (S.M:E)≠0 := by exact_mod_cast (zero_lt_two.trans_le S.two_le_M).ne'
  let U : GL (Fin j.val) (𝔸f E) := GeneralLinearGroup.mk'' (G.map (Ô E).subtype)
    (by rw [hdet];exact (isUnit_iff_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ hM) hcell.leadingMinor_ne_zero)).map _)
  let : Finite ((Fin j.val→Ô E) ⧸ G.mulVecLin.range) :=
    A32.AnalyticFiniteKernel.integral_cokernel_finite (Ô E) G U rfl
  let f := G.mulVecLin.range.mapQ (S.a32ProjectedRowModulus j γ) LinearMap.id
    (S.a32_leading_range_le_projected hγ j hj)
  have hf : Function.Surjective f := by
    intro z
    obtain ⟨x,rfl⟩ := Submodule.mkQ_surjective (S.a32ProjectedRowModulus j γ) z
    exact ⟨G.mulVecLin.range.mkQ x,rfl⟩
  have hfin : Finite (S.a32ProjectedRowQuotient j γ) := Finite.of_surjective f hf
  refine ⟨hfin,?_⟩
  have hc := Nat.card_le_card_of_surjective f hf
  have hcr : (Nat.card (S.a32ProjectedRowQuotient j γ):ℝ) ≤
      (Nat.card ((Fin j.val→Ô E) ⧸ G.mulVecLin.range):ℝ) := by exact_mod_cast hc
  rw [A32.AnalyticFiniteKernel.integral_cokernel_card_eq_genIndex (Ô E) G U rfl] at hcr
  exact hcr.trans_eq (congrArg genIndex hdet)

end New.Filling
