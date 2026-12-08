-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.Determinants.StructuralResidualBounds

/-! Literal lower-cell X0 tail vanishing. This is geometric information, not
integrality of a compressed row correction: the singular IsLift row map still
has a nontrivial saturation defect. -/
noncomputable section
namespace New.Filling
open NumberField Matrix Finset
open scoped Classical
variable {E : Type} [Field E] [CMType E] [HasPrimitiveRoot5040 E]
  {𝔰 : Shape} (S : Filling E 𝔰)

omit [HasPrimitiveRoot5040 E] in
theorem HasCellRank.a32_middle_padded_inv_tail {j : Fin (𝔰.ϱ+2)} {γ : S.G E}
    (hcell : S.HasCellRank j γ) (i : 𝔰.κ) (k : Fin (𝔰.ϱ+1)) (hk : j.val≤k.val) :
    (framePartX₀ γ*(paddedLeading j (S.frameProducts γ))⁻¹) i k=0 := by
  obtain ⟨w,hw⟩ := hcell.exists_shared_frame_vector hk
  have he := congrFun hw (𝔰.indexX₀ i)
  rw [frameImage_one_mulVec] at he
  exact he.symm


omit [HasPrimitiveRoot5040 E] in
/-- Proper-cell middle frames factor through the h isotropic rows, with a
canonical coefficient supported only in its first j columns. No integrality
of that coefficient is asserted. -/
theorem HasCellRank.a32_middle_isotropic_factor {j : Fin (𝔰.ϱ+2)} {γ : S.G E}
    (hcell : S.HasCellRank j γ) (hj : j.val≤𝔰.ϱ) :
    framePartX₀ γ =
      (framePartX₀ γ*(paddedLeading j (S.frameProducts γ))⁻¹).submatrix id Fin.castSucc *
        isotropicRows (S.frameProducts γ) := by
  have hdet : (paddedLeading j (S.frameProducts γ)).det≠0 := by
    simpa only [det_paddedLeading] using hcell.leadingMinor_ne_zero
  calc
    _ = framePartX₀ γ*(paddedLeading j (S.frameProducts γ))⁻¹*
        paddedLeading j (S.frameProducts γ) :=
      ((paddedLeading j (S.frameProducts γ)).nonsing_inv_mul_cancel_right (framePartX₀ γ) hdet.isUnit).symm
    _ = _ := mul_paddedLeading_eq_submatrix_mul_isotropicRows (fun i k hk=>
      hcell.a32_middle_padded_inv_tail S i k (hk.elim id (fun hk=>by simpa [hk,Shape.top] using hj)))

end New.Filling
