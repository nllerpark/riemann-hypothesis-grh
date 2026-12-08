-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.IntegralGeometry.StructuralIntrinsicRows

/-! First-j-coordinate projection is injective on the literal proper-cell
isotropic row span, over the finite adeles as well as over the CM field. -/
noncomputable section
namespace New.Filling
open NumberField Matrix Module Finset
open scoped Classical
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰)

def a32RowPrefix (j : Fin (𝔰.ϱ+2)) :
    (Fin 𝔰.n→𝔸f E)→ₗ[Ô E](Fin j.val→𝔸f E) where
  toFun v a := v ⟨a.val,lt_of_lt_of_le a.isLt j.is_le⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem HasCellRank.a32_isotropic_padded_inv_tail
    {j : Fin (𝔰.ϱ+2)} {γ : S.G E} (h : S.HasCellRank j γ)
    (a : Fin 𝔰.ϱ) (b : Fin 𝔰.n) (hb : j.val≤b.val) :
    (isotropicRows (S.frameProducts γ)*(paddedLeading j (S.frameProducts γ))⁻¹) a b=0 := by
  obtain ⟨w,hw⟩ := h.exists_shared_frame_vector hb
  have he := congrFun (frameProducts_mulVec_of_frameImage_eq hw) a.castSucc
  change (∑ t,S.frameProducts γ a.castSucc t*(paddedLeading j (S.frameProducts γ))⁻¹ t b)=_ at he
  have hne : a.castSucc≠𝔰.top := Fin.ne_of_val_ne (by simp [Shape.top];omega)
  simpa only [Pi.single_apply,hne,ite_false,Matrix.mul_apply,isotropicRows,Matrix.submatrix_apply,id_eq] using he

theorem HasCellRank.a32_padded_inv_bottom
    {j : Fin (𝔰.ϱ+2)} {γ : S.G E} (h : S.HasCellRank j γ)
    (a b : Fin 𝔰.n) (ha : j.val≤a.val) :
    (paddedLeading j (S.frameProducts γ))⁻¹ a b=(1:Matrix (Fin 𝔰.n) (Fin 𝔰.n) E) a b := by
  have he := congrFun₂ h.paddedLeading_mul_inv a b
  simpa [Matrix.mul_apply,paddedLeading,not_lt.mpr ha] using he

theorem HasCellRank.a32_rowspan_prefix_zero
    {j : Fin (𝔰.ϱ+2)} {γ : S.G E} (h : S.HasCellRank j γ)
    {v : Fin 𝔰.n→𝔸f E}
    (hv : v∈colSpan (finAdeleMatrix (isotropicRows (S.frameProducts γ)))ᵀ)
    (hz : a32RowPrefix (E:=E) j v=0) : v=0 := by
  have hzero (a : Fin 𝔰.n) (ha : a.val<j.val) : v a=0 :=
    congrFun hz ⟨a.val,ha⟩
  have htail (b : Fin 𝔰.n) (hb : j.val≤b.val) :
      (v ᵥ* finAdeleMatrix ((paddedLeading j (S.frameProducts γ))⁻¹)) b=0 := by
    obtain ⟨x,hx⟩ := hv
    change (finAdeleMatrix (isotropicRows (S.frameProducts γ)))ᵀ*ᵥx=v at hx
    rw [Matrix.mulVec_transpose] at hx
    rw [← hx,Matrix.vecMul_vecMul,← finAdeleMatrix_mul]
    change (∑ a,x a*algebraMap E (𝔸f E)
      ((isotropicRows (S.frameProducts γ)*(paddedLeading j (S.frameProducts γ))⁻¹) a b))=0
    simp only [h.a32_isotropic_padded_inv_tail S _ _ hb,map_zero,mul_zero,Finset.sum_const_zero]
  funext b
  by_cases hb : b.val<j.val
  · exact hzero b hb
  · have he : (v ᵥ* finAdeleMatrix ((paddedLeading j (S.frameProducts γ))⁻¹)) b=v b := by
      calc
        _ = (v ᵥ* (1:Matrix (Fin 𝔰.n) (Fin 𝔰.n) (𝔸f E))) b := by
          simp only [Matrix.vecMul,dotProduct]
          apply Finset.sum_congr rfl
          intro a _
          by_cases ha : a.val<j.val
          · simp [hzero a ha]
          · change v a*algebraMap E (𝔸f E) ((paddedLeading j (S.frameProducts γ))⁻¹ a b)=_
            rw [h.a32_padded_inv_bottom S _ _ (not_lt.mp ha)]
            simp only [Matrix.one_apply]
            split_ifs <;> simp
        _ = v b := by rw [Matrix.vecMul_one]
    exact he.symm.trans (htail b (not_lt.mp hb))

theorem HasCellRank.a32_rowspan_prefix_injective
    {j : Fin (𝔰.ϱ+2)} {γ : S.G E} (h : S.HasCellRank j γ) :
    Set.InjOn (a32RowPrefix (E:=E) j)
      (colSpan (finAdeleMatrix (isotropicRows (S.frameProducts γ)))ᵀ) := by
  intro v hv w hw he
  apply sub_eq_zero.mp
  exact h.a32_rowspan_prefix_zero S (Submodule.sub_mem _ hv hw)
    (by rw [map_sub,he,sub_self])

end New.Filling
