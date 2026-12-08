-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.FourierAnalysis.StructuralCommonLatticePhase
import OrbitalMasses.Determinants.CofactorResponse

/-! Actual same-phase frames have a unique rational source correction with
proved denominator and dual-lattice constraints. Actual integral unipotent
membership is kept separate. -/
noncomputable section
namespace New.Filling
open NumberField Matrix Module A32.TransverseResponse
open scoped Classical
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰)

/-- Equal source Gram and canonical residual give a unique M-normalized
rational correction, with no hidden integrality premise. -/
theorem a32_same_residual_unique_correction {γ γ' : S.G E}
    (hZ : S.frameProducts γ'=S.frameProducts γ) (hd : S.termDisc γ ≠ 0)
    (hv : S.a32CofactorResidual γ'=S.a32CofactorResidual γ) :
    ∃! η : Matrix 𝔰.κ (Fin 𝔰.ϱ) E,
      framePartX₀ γ'-framePartX₀ γ = (S.M:E) • (η*isotropicRows (S.frameProducts γ)) := by
  have hdet : (S.frameProducts γ).det ≠ 0 := ((termDisc_pos_or_eq_zero γ).resolve_right hd).2
  let Z : GL (Fin 𝔰.n) E := Matrix.GeneralLinearGroup.mkOfDetNeZero (S.frameProducts γ) hdet
  have hcof : ∀ i, (framePartX₀ γ*Z.val.adjugate) i (Fin.last 𝔰.ϱ) =
      (framePartX₀ γ'*Z.val.adjugate) i (Fin.last 𝔰.ϱ) := by
    intro i
    have h := congrFun hv i
    simpa [a32CofactorResidual,a32CofactorVector,Matrix.mulVec,Matrix.mul_apply,dotProduct,
      hZ,Z,Shape.top] using h.symm
  obtain ⟨X,hX,hunique⟩ := (equal_cofactor_iff_unique Z (framePartX₀ γ) (framePartX₀ γ')).mp hcof
  have hpZ : prefixRows Z=isotropicRows (S.frameProducts γ) := rfl
  have hM : (S.M:E) ≠ 0 := by exact_mod_cast (zero_lt_two.trans_le S.two_le_M).ne'
  refine ⟨(S.M:E)⁻¹ • X,?_,?_⟩
  · simpa only [Matrix.smul_mul,smul_smul,mul_inv_cancel₀ hM,one_smul,hpZ] using hX
  · intro η hη
    have hηX : (S.M:E) • η=X := hunique _ (by
      simpa only [Matrix.smul_mul,hpZ] using hη)
    rw [← hηX,smul_smul,inv_mul_cancel₀ hM,one_smul]

/-- The unique actual correction lies in the dual-lattice numerator and has
exact denominator M det Z. Both conclusions are sourced from actual terms,
not from an assumed finite counting inequality. -/
theorem a32_same_residual_arithmetic_correction [S.IsAdmissible]
    {c c' c'' : S.Classes} {s s' : S.ResidueGL} {γ γ' : S.G E} {r : ℕ}
    {y : Matrix 𝔰.κ (Fin r) E} {a : GL (Fin r) (𝔸f E)}
    (hγ : γ ∈ S.termsOver c s c') (hγ' : γ' ∈ S.termsOver c s' c'')
    (hL : colLattice (Ô E) (finAdeleMatrix y*a.val) ≤ S.termLattice c c' γ)
    (hL' : colLattice (Ô E) (finAdeleMatrix y*a.val) ≤ S.termLattice c c'' γ')
    (hZ : S.frameProducts γ'=S.frameProducts γ) (hd : S.termDisc γ ≠ 0)
    (hv : S.a32CofactorResidual γ'=S.a32CofactorResidual γ) :
    ∃ η : Matrix 𝔰.κ (Fin 𝔰.ϱ) E,
      framePartX₀ γ'-framePartX₀ γ = (S.M:E) • (η*isotropicRows (S.frameProducts γ)) ∧
      IsIntMatrix (Ô E) (S.classCoordX₀ c *
        finAdeleMatrix (((S.M:E)*(S.frameProducts γ).det) • η)) ∧
      IsIntMatrix (Ô E) ((finAdeleMatrix η)ᴴ*(finAdeleMatrix y*a.val)) := by
  obtain ⟨η,hη,_⟩ := S.a32_same_residual_unique_correction hZ hd hv
  have hdet : (S.frameProducts γ).det ≠ 0 := ((termDisc_pos_or_eq_zero γ).resolve_right hd).2
  exact ⟨η,hη,S.a32_correction_denominator_integral hγ hγ' hZ hη,
    S.a32_common_lattice_correction_integral hL hL' hZ hdet hη⟩

/-- A correction which is itself class-lattice integral is realized by the
already-established source Eichler construction, with the exact source level.
The finite dual quotient must measure the obstruction to this premise. -/
theorem a32_middle_move_of_integral_correction [HasPrimitiveRoot5040 E]
    {c : S.Classes} {γ γ' : S.G E}
    (hZ : S.frameProducts γ'=S.frameProducts γ)
    {η : Matrix 𝔰.κ (Fin 𝔰.ϱ) E}
    (hη : IsIntMatrix (Ô E) (S.classCoordX₀ c*finAdeleMatrix η))
    (hcorr : framePartX₀ γ'-framePartX₀ γ =
      (S.M:E) • (η*isotropicRows (S.frameProducts γ))) :
    ∃ u ∈ S.classUnipotent₀ c, framePartX₀ (u*γ')=framePartX₀ γ := by
  obtain ⟨u,hu,he⟩ := exists_framePartX₀_mul_eq_sub_smul c hη
  refine ⟨u,hu,?_⟩
  rw [he,hZ,← hcorr,sub_sub_cancel]

end New.Filling
