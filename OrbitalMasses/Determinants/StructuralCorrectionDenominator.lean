-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.Determinants.StructuralLiftCorrection

/-! The actual row correction has denominator M det Z in the class lattice.
Together with its exact integral pairings this defines the finite dual-lattice
quotient to be counted; no numerical frame count is used. -/
noncomputable section
namespace New.Filling
open NumberField Matrix Module
open scoped Classical
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰)

/-- An explicit cofactor identity recovers the correction with its exact
common denominator; this identity needs no lattice or counting assumptions. -/
theorem a32_correction_denominator_eq
    {γ γ' : S.G E} {η : Matrix 𝔰.κ (Fin 𝔰.ϱ) E}
    (hcorr : framePartX₀ γ'-framePartX₀ γ =
      (S.M:E) • (η * isotropicRows (S.frameProducts γ))) :
    ((S.M:E)*(S.frameProducts γ).det) • η =
      (framePartX₀ γ'-framePartX₀ γ) *
        (S.frameProducts γ).adjugate.submatrix id Fin.castSucc := by
  have hp : isotropicRows (S.frameProducts γ) *
      (S.frameProducts γ).adjugate.submatrix id Fin.castSucc =
      (S.frameProducts γ).det • (1 : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) E) := by
    ext i j
    change (S.frameProducts γ*(S.frameProducts γ).adjugate) i.castSucc j.castSucc = _
    rw [Matrix.mul_adjugate]
    simp [Matrix.one_apply]
  rw [hcorr,Matrix.smul_mul,Matrix.mul_assoc,hp,Matrix.mul_smul,Matrix.mul_one,smul_smul]

/-- Same-base actual source integrality, including arbitrary endpoint classes,
places (M det Z)η in the base class lattice. -/
theorem a32_correction_denominator_integral [S.IsAdmissible]
    {c c' c'' : S.Classes} {s s' : S.ResidueGL} {γ γ' : S.G E}
    (hγ : γ ∈ S.termsOver c s c') (hγ' : γ' ∈ S.termsOver c s' c'')
    (hZ : S.frameProducts γ'=S.frameProducts γ)
    {η : Matrix 𝔰.κ (Fin 𝔰.ϱ) E}
    (hcorr : framePartX₀ γ'-framePartX₀ γ =
      (S.M:E) • (η * isotropicRows (S.frameProducts γ))) :
    IsIntMatrix (Ô E) (S.classCoordX₀ c *
      finAdeleMatrix (((S.M:E)*(S.frameProducts γ).det) • η)) := by
  have hdiff : IsIntMatrix (Ô E) (S.classCoordX₀ c *
      finAdeleMatrix (framePartX₀ γ'-framePartX₀ γ)) := by
    intro i j
    exact col_framePartX₀_sub_mem hγ hγ' hZ j i
  have hZi : IsIntMatrix (Ô E) (finAdeleMatrix (S.frameProducts γ)) :=
    fun i j => algebraMap_mem_Ô.mpr (isIntegral_frameProducts hγ i j)
  have hAi : IsIntMatrix (Ô E) (finAdeleMatrix (S.frameProducts γ).adjugate) := by
    change IsIntMatrix (Ô E) ((algebraMap E (𝔸f E)).mapMatrix (S.frameProducts γ).adjugate)
    rw [RingHom.map_adjugate]
    exact hZi.adjugate
  rw [S.a32_correction_denominator_eq hcorr,finAdeleMatrix_mul,← Matrix.mul_assoc]
  exact hdiff.mul (fun i j => hAi i j.castSucc)

/-- The residual correction coordinate is exactly one-dimensional when the
common containing lattice has the maximal nonsingular rank. -/
theorem a32_corank_one_correction_dimension {r : ℕ}
    {y : Matrix 𝔰.κ (Fin r) E} (hy : HasLeftInv y) (hr : r+1=𝔰.k) :
    finrank E yᴴ.mulVecLin.ker=1 :=
  finrank_ker_conjTranspose hr hy

end New.Filling
