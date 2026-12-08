-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import New.Spanning.RemainingTerms.FrameParts
import New.Spanning.Unfolding.TermStructure

/-! Exact actual lift subtraction: rational frame correction pairs integrally
with a common containing lattice. No frame counting theorem is invoked. -/
noncomputable section
namespace New.Filling
open NumberField Matrix Module
open scoped Classical
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰)

/-- Full Gram invertibility gives an explicit left inverse for the adjoint
of its isotropic rows. -/
theorem a32_isotropicRows_adjoint_hasLeftInv (Z : Matrix (Fin 𝔰.n) (Fin 𝔰.n) E)
    (hZ : Z.det ≠ 0) : HasLeftInv (isotropicRows Z)ᴴ := by
  have hp : (isotropicRows Z)ᴴ = Zᴴ.submatrix id Fin.castSucc := rfl
  refine ⟨(Zᴴ)⁻¹.submatrix Fin.castSucc id,?_⟩
  rw [hp,← Matrix.submatrix_mul _ _ Fin.castSucc id Fin.castSucc Function.bijective_id]
  rw [Matrix.nonsing_inv_mul _ (by
    apply isUnit_iff_ne_zero.mpr
    simpa only [Matrix.det_conjTranspose,star_ne_zero] using hZ)]
  exact Matrix.submatrix_one _ (Fin.castSucc_injective 𝔰.ϱ)

/-- The exact correction pairing equals the difference of the actual lift maps,
including the source level M and the correct sign. -/
theorem IsLift.a32_correction_pairing {γ γ' : S.G E} {r : ℕ}
    {y : Matrix 𝔰.κ (Fin r) E} {a : GL (Fin r) (𝔸f E)}
    {w w' : Matrix (Fin 𝔰.ϱ) (Fin r) E}
    (hw : IsLift γ y a w) (hw' : IsLift γ' y a w')
    (hZ : S.frameProducts γ'=S.frameProducts γ) (hdet : (S.frameProducts γ).det ≠ 0)
    {η : Matrix 𝔰.κ (Fin 𝔰.ϱ) E}
    (hcorr : framePartX₀ γ'-framePartX₀ γ =
      (S.M:E) • (η * isotropicRows (S.frameProducts γ))) : ηᴴ*y=w-w' := by
  have hw'e : (framePartX₀ γ')ᴴ*y =
      -((S.M:E) • ((isotropicRows (S.frameProducts γ))ᴴ*w')) := by
    simpa only [hZ] using eq_neg_of_add_eq_zero_left hw'.orthogonal
  have hwe := eq_neg_of_add_eq_zero_left hw.orthogonal
  have he : (S.M:E) • ((isotropicRows (S.frameProducts γ))ᴴ*(ηᴴ*y)) =
      (S.M:E) • ((isotropicRows (S.frameProducts γ))ᴴ*(w-w')) := by
    calc
      _ = (framePartX₀ γ'-framePartX₀ γ)ᴴ*y := by
        rw [hcorr,Matrix.conjTranspose_smul,Matrix.conjTranspose_mul,Matrix.smul_mul]
        simp only [star_natCast,Matrix.mul_assoc]
      _ = _ := by
        rw [Matrix.conjTranspose_sub,Matrix.sub_mul,hw'e,hwe,Matrix.mul_sub,smul_sub]
        abel
  have hM : (S.M:E) ≠ 0 := by
    exact_mod_cast (zero_lt_two.trans_le S.two_le_M).ne'
  have hc := (smul_right_injective (Matrix (Fin 𝔰.n) (Fin r) E) hM) he
  obtain ⟨L,hL⟩ := a32_isotropicRows_adjoint_hasLeftInv (S.frameProducts γ) hdet
  have hh := congrArg (fun X => L*X) hc
  simpa only [← Matrix.mul_assoc,hL,Matrix.one_mul] using hh

/-- The correction columns pair integrally with the actual adelic basis y a
of the common lattice, even when the endpoint classes differ. -/
theorem IsLift.a32_correction_pairing_integral {γ γ' : S.G E} {r : ℕ}
    {y : Matrix 𝔰.κ (Fin r) E} {a : GL (Fin r) (𝔸f E)}
    {w w' : Matrix (Fin 𝔰.ϱ) (Fin r) E}
    (hw : IsLift γ y a w) (hw' : IsLift γ' y a w')
    (hZ : S.frameProducts γ'=S.frameProducts γ) (hdet : (S.frameProducts γ).det ≠ 0)
    {η : Matrix 𝔰.κ (Fin 𝔰.ϱ) E}
    (hcorr : framePartX₀ γ'-framePartX₀ γ =
      (S.M:E) • (η * isotropicRows (S.frameProducts γ))) :
    IsIntMatrix (Ô E) ((finAdeleMatrix η)ᴴ*(finAdeleMatrix y*a.val)) := by
  have he := hw.a32_correction_pairing S hw' hZ hdet hcorr
  rw [← Matrix.mul_assoc,← finAdeleMatrix_conjTranspose,← finAdeleMatrix_mul,he]
  have hsub : finAdeleMatrix (w-w')=finAdeleMatrix w-finAdeleMatrix w' :=
    Matrix.map_sub _ (map_sub (algebraMap E (𝔸f E))) w w'
  rw [hsub,Matrix.sub_mul]
  exact hw.isIntMatrix.sub hw'.isIntMatrix

/-- Common source containment supplies both actual lift maps; no equality of
endpoint classes or counting bound is an input. -/
theorem a32_common_lattice_correction_integral
    {c c' c'' : S.Classes} {γ γ' : S.G E} {r : ℕ}
    {y : Matrix 𝔰.κ (Fin r) E} {a : GL (Fin r) (𝔸f E)}
    (hL : colLattice (Ô E) (finAdeleMatrix y*a.val) ≤ S.termLattice c c' γ)
    (hL' : colLattice (Ô E) (finAdeleMatrix y*a.val) ≤ S.termLattice c c'' γ')
    (hZ : S.frameProducts γ'=S.frameProducts γ) (hdet : (S.frameProducts γ).det ≠ 0)
    {η : Matrix 𝔰.κ (Fin 𝔰.ϱ) E}
    (hcorr : framePartX₀ γ'-framePartX₀ γ =
      (S.M:E) • (η * isotropicRows (S.frameProducts γ))) :
    IsIntMatrix (Ô E) ((finAdeleMatrix η)ᴴ*(finAdeleMatrix y*a.val)) := by
  obtain ⟨w,hw⟩ := exists_isLift hL
  obtain ⟨w',hw'⟩ := exists_isLift hL'
  exact hw.a32_correction_pairing_integral S hw' hZ hdet hcorr


end New.Filling
