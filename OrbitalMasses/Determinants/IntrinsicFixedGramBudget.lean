-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.OrbitalGeometry.IntrinsicQuotientBudget

/-! Literal shared-vector, intrinsic-correction and isotropic cost before
counting the Gram image. This is the scalar interface used by the proper-cell
source reconstruction, not a frame count assumed as an input. -/
noncomputable section
namespace New.Filling
open NumberField Matrix
open scoped Classical
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape}
  (S : Filling E 𝔰) [S.IsAdmissible]

theorem a32_intrinsic_fixed_gram_shared_budget {j : Fin (𝔰.ϱ+2)} {γ : S.G E}
    (hnear : S.IsNear γ) (hj : j.val≤𝔰.ϱ) (l : ℕ)
    {D : ℝ} (hD : 0≤D) (hDbound : D≤S.discriminantBound) :
    S.b^(366*𝔰.n^4*Core.numInfPlaces E)*
      (genIndex (((S.M:E)^j.val*leadingMinor (S.frameProducts γ) j : E) : 𝔸f E)^l*
        D^(2*j.val))*
      genIndex (S.frameModulus j (S.frameProducts γ) : 𝔸f E)^(𝔰.ϱ*𝔰.n) ≤
      S.b^((194*l+710)*𝔰.n^4*Core.numInfPlaces E) := by
  have hmod : 0≤genIndex (S.frameModulus j (S.frameProducts γ) : 𝔸f E) := by
    rw [genIndex_algebraMap]
    positivity
  have hindex : 0≤genIndex (((S.M:E)^j.val*leadingMinor (S.frameProducts γ) j : E) : 𝔸f E) := by
    rw [genIndex_algebraMap]
    positivity
  calc
    _ ≤ S.b^(366*𝔰.n^4*Core.numInfPlaces E)*
        S.b^((194*l+2)*𝔰.n^4*Core.numInfPlaces E)*
        S.b^(342*𝔰.n^4*Core.numInfPlaces E) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left
        (S.a32_intrinsic_correction_budget hnear hj l hD hDbound) (by positivity [S.b_pos]))
        (S.a32_final_isotropic_gauge_budget hnear) (pow_nonneg hmod _) (by positivity [S.b_pos])
    _ = _ := by
      rw [← pow_add,← pow_add]
      congr 1
      ring

omit [S.IsAdmissible] in
theorem a32_cell_gram_image_budget :
    (𝔰.n+1:ℝ)*S.b^(148*𝔰.n^3*Core.numInfPlaces E) ≤
      S.b^(148*𝔰.n^4*Core.numInfPlaces E) := by
  have hn : 2≤𝔰.n := by
    have hh := S.ten_pow_five_le_varrho
    dsimp [Shape.n]
    omega
  have hn3 : 1≤𝔰.n^3 := one_le_pow₀ (by omega)
  have he : 148*𝔰.n^3+2≤148*𝔰.n^4 := by
    rw [pow_succ]
    nlinarith
  have hf : 1≤Core.numInfPlaces E := by
    have hk := S.thousand_mul_le_k
    have hkf := S.k_le_f
    omega
  have hnb : (𝔰.n:ℝ)≤S.b := by simpa [Shape.n] using S.succ_le_b
  have hcard : (𝔰.n:ℝ)+1≤S.b^2 := by
    nlinarith only [hnb,sq_nonneg (S.b-1),S.two_le_b]
  calc
    _ ≤ S.b^2*S.b^(148*𝔰.n^3*Core.numInfPlaces E) :=
      mul_le_mul_of_nonneg_right hcard (by positivity [S.b_pos])
    _ = S.b^(2+148*𝔰.n^3*Core.numInfPlaces E) := by rw [← pow_add]
    _ ≤ _ := by
      apply pow_le_pow_right₀ S.one_le_b
      calc
        _ ≤ 2*Core.numInfPlaces E+148*𝔰.n^3*Core.numInfPlaces E := by omega
        _ = (148*𝔰.n^3+2)*Core.numInfPlaces E := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ he

end New.Filling
