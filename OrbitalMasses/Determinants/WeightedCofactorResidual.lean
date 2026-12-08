-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.FourierAnalysis.WeightedPhaseIntegrality
import OrbitalMasses.IntegralGeometry.StructuralMajorantBlockCount
import OrbitalMasses.OrbitalGeometry.WeightedActualCutoffTail
import OrbitalMasses.Determinants.GramMinorBudget

/-! Canonical adjugate residual and its exact arithmetic phase denominator. -/
noncomputable section
open scoped Classical
namespace New.Filling
open Matrix NumberField Finset Complex
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰)

 def a32CofactorVector (γ : S.G E) : Fin (𝔰.ϱ+1) → E :=
  (S.frameProducts γ).adjugate.col 𝔰.top
 def a32CofactorResidual (γ : S.G E) : 𝔰.κ → E :=
  framePartX₀ γ *ᵥ S.a32CofactorVector γ

 theorem a32_cofactor_mul (γ : S.G E) :
    S.frameProducts γ *ᵥ S.a32CofactorVector γ = Pi.single 𝔰.top (S.frameProducts γ).det := by
  ext i
  change (S.frameProducts γ*(S.frameProducts γ).adjugate) i 𝔰.top = _
  simp [mul_adjugate,Matrix.one_apply,Pi.single_apply]

 theorem a32_cofactor_top (γ : S.G E) :
    S.a32CofactorVector γ 𝔰.top=leadingMinor (S.frameProducts γ) 𝔰.top.castSucc := by
  change (S.frameProducts γ).adjugate (Fin.last 𝔰.ϱ) (Fin.last 𝔰.ϱ)=((S.frameProducts γ).submatrix Fin.castSucc Fin.castSucc).det
  simp [adjugate_fin_succ_eq_det_submatrix]

 theorem a32_integral_cofactor_vector [S.IsAdmissible]
    {c c' : S.Classes} {s : S.ResidueGL} {γ : S.G E}
    (hγ : γ ∈ S.termsOver c s c') (i : Fin (𝔰.ϱ+1)) :
    IsIntegral ℤ (S.a32CofactorVector γ i) := by
  change IsIntegral ℤ ((S.frameProducts γ).adjugate i 𝔰.top)
  rw [adjugate_apply]
  apply IsIntegral.det
  intro a b
  by_cases h : a=𝔰.top
  · subst a
    simp only [Matrix.updateRow_self,Pi.single_apply]
    split_ifs <;> first | exact isIntegral_one | exact isIntegral_zero
  · simpa [Matrix.updateRow_apply,h] using S.isIntegral_frameProducts hγ a b

 theorem a32_N_cofactor_residual_mem [S.IsAdmissible]
    {c c' : S.Classes} {s : S.ResidueGL} {γ : S.G E}
    (hγ : γ ∈ S.termsOver c s c') :
    ((↑) : E → 𝔸f E) ∘ ((S.N:E) • S.a32CofactorResidual γ) ∈ S.classLatticeX₀ c := by
  let y := S.a32CofactorVector γ
  have hy (j) : algebraMap E (𝔸f E) (y j) ∈ Ô E :=
    algebraMap_mem_Ô.mpr (S.a32_integral_cofactor_vector hγ j)
  have hsum := (S.classLatticeX₀ c).sum_mem (t:=univ) (fun j _ =>
    (S.classLatticeX₀ c).smul_mem (⟨algebraMap E (𝔸f E) (y j),hy j⟩ : Ô E)
      (S.a32_N_middle_column_mem hγ j))
  convert hsum using 1
  apply funext
  intro a
  simp [a32CofactorResidual,mulVec,dotProduct,Finset.mul_sum,map_sum,map_mul,
    Function.comp_apply,Pi.smul_apply,smul_eq_mul,y]
  change (∑ j,(S.N:𝔸f E)*(algebraMap E (𝔸f E) (framePartX₀ γ a j)*algebraMap E (𝔸f E) (S.a32CofactorVector γ j))) =
    ∑ j,algebraMap E (𝔸f E) (S.a32CofactorVector γ j)*((S.N:𝔸f E)*algebraMap E (𝔸f E) (framePartX₀ γ a j))
  apply Finset.sum_congr rfl
  intro j _
  ring

 theorem a32_map_self_pairing (v : InfinitePlace E) (x : 𝔰.κ → E) :
    Φ v (star x ⬝ᵥ x) = ((∑ i,‖Φ v (x i)‖^2 : ℝ) : ℂ) := by
  simp [dotProduct,conj_mul']

 theorem a32_cofactor_residual_norm_identity (γ : S.G E) :
    (S.N:E)*(star (S.a32CofactorResidual γ) ⬝ᵥ S.a32CofactorResidual γ)=S.termDisc γ := by
  let v : InfinitePlace E := Classical.ofNonempty
  apply (Φ v).injective
  have h := S.mul_sum_norm_sq_frameImage_mulVec_eq (S.a32_cofactor_mul γ) v
  rw [S.a32_cofactor_top] at h
  have hpart (i : 𝔰.κ) :
      (frameImage γ.val.val *ᵥ S.a32CofactorVector γ) (𝔰.indexX₀ i)=S.a32CofactorResidual γ i := rfl
  simp_rw [hpart] at h
  rw [map_mul,map_natCast,a32_map_self_pairing]
  have hdisc : Φ v (S.termDisc γ) = ((‖Φ v (S.frameProducts γ).det‖^2-
      ((S.N:ℝ)*‖Φ v (leadingMinor (S.frameProducts γ) 𝔰.top.castSucc)‖)^2 : ℝ) : ℂ) := by
    simp [termDisc,frameDisc,mul_conj',mul_pow]
  rw [hdisc]
  exact_mod_cast h

end New.Filling
