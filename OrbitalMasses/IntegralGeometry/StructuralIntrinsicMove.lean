-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.OrbitalGeometry.StructuralIntrinsicQuotient

/-! Integral intrinsic row colors reconstruct the actual rational class
unipotent move. Finite-adelic coefficients are first approximated within the
exact rational solution affine space, not asserted to be rational themselves. -/
noncomputable section
namespace New.Filling
open NumberField Matrix Module
open scoped Classical
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰)

theorem a32_intrinsic_rows_rational_correction (c : S.Classes) (γ γ' : S.G E)
    (hrows : ∀ i,(S.a32IntrinsicSourceCorrection c γ γ') i∈S.a32IntrinsicRowLattice γ) :
    ∃ η : Matrix 𝔰.κ (Fin 𝔰.ϱ) E,
      IsIntMatrix (Ô E) (S.classCoordX₀ c*finAdeleMatrix η) ∧
      S.a32NormalizedMiddleDifference γ γ'=η*isotropicRows (S.frameProducts γ) := by
  let P := isotropicRows (S.frameProducts γ)
  obtain ⟨C,hC,hCP⟩ : ∃ C : Matrix (Fin 𝔰.k) (Fin 𝔰.ϱ) (𝔸f E),
      IsIntMatrix (Ô E) C ∧ C*finAdeleMatrix P=S.a32IntrinsicSourceCorrection c γ γ' := by
    choose x hx hxe using hrows
    refine ⟨x,hx,?_⟩
    apply Matrix.ext
    intro i b
    have he := congrFun (hxe i) b
    change (∑ a,finAdeleMatrix P a b*x i a)=_ at he
    change (∑ a,x i a*finAdeleMatrix P a b)=_
    simpa only [mul_comm] using he
  let ηA := S.a32ClassBasisColumns c*C
  have hηA : IsIntMatrix (Ô E) (S.classCoordX₀ c*ηA) := by
    dsimp only [ηA]
    rw [← Matrix.mul_assoc]
    exact (S.a32_classBasis_columns_integral c).mul hC
  have hsol : ηA*finAdeleMatrix P=finAdeleMatrix (S.a32NormalizedMiddleDifference γ γ') := by
    rw [show ηA=S.a32ClassBasisColumns c*C from rfl,Matrix.mul_assoc,hCP,
      a32IntrinsicSourceCorrection,← Matrix.mul_assoc,S.a32_classBasis_columns_coordinates,Matrix.one_mul]
  let U : Set (Matrix (Fin 𝔰.ϱ) 𝔰.κ (𝔸f E)) :=
    {x | IsIntMatrix (Ô E) (S.classCoordX₀ c*xᵀ)}
  have hU : IsOpen U := by
    change IsOpen {x : Matrix (Fin 𝔰.ϱ) 𝔰.κ (𝔸f E) | ∀ i j,(S.classCoordX₀ c*xᵀ) i j∈Ô E}
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i=>isOpen_iInter_of_finite fun j=>
      isOpen_Ô.preimage (by fun_prop)
  have hs : finAdeleMatrix Pᵀ*ηAᵀ=
      finAdeleMatrix (S.a32NormalizedMiddleDifference γ γ')ᵀ := by
    exact (Matrix.transpose_mul _ _).symm.trans (congrArg Matrix.transpose hsol)
  obtain ⟨w,hw,hwe⟩ := exists_mul_eq_of_finAdeleMatrix_mul_eq (M:=Pᵀ)
    (T:=(S.a32NormalizedMiddleDifference γ γ')ᵀ) hU
    (show ηAᵀ∈U by simpa only [U,Set.mem_ofPred_eq,Matrix.transpose_transpose] using hηA) hs
  refine ⟨wᵀ,hw,?_⟩
  simpa only [Matrix.transpose_mul,Matrix.transpose_transpose] using
    (congrArg Matrix.transpose hwe).symm

theorem a32_intrinsic_rows_class_move [HasPrimitiveRoot5040 E]
    (c : S.Classes) (γ γ' : S.G E)
    (hZ : S.frameProducts γ'=S.frameProducts γ)
    (hrows : ∀ i,(S.a32IntrinsicSourceCorrection c γ γ') i∈S.a32IntrinsicRowLattice γ) :
    ∃ u∈S.classUnipotent₀ c,framePartX₀ (u*γ')=framePartX₀ γ := by
  obtain ⟨η,hη,hηeq⟩ := S.a32_intrinsic_rows_rational_correction c γ γ' hrows
  obtain ⟨u,hu,hmove⟩ := exists_framePartX₀_mul_eq_sub_smul c hη
  have hM : (S.M:E)≠0 := by exact_mod_cast (zero_lt_two.trans_le S.two_le_M).ne'
  have he : framePartX₀ γ'-framePartX₀ γ=(S.M:E) • (η*isotropicRows (S.frameProducts γ)) := by
    rw [← hηeq,a32NormalizedMiddleDifference,smul_smul,mul_inv_cancel₀ hM,one_smul]
  exact ⟨u,hu,by rw [hmove,hZ,← he,sub_sub_cancel]⟩


end New.Filling
