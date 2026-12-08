-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.Determinants.WeightedCorrectionInputs

/-! Quantitative coefficients for the final isotropic-frame quotient.  The
combined coefficient is not a frame count: the arithmetic quotient and its
source orbit injection must be supplied separately. -/
noncomputable section
open scoped Classical
namespace New.Filling
open Matrix NumberField
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰) [S.IsAdmissible]

 theorem a32_near_frame_modulus_index {j : Fin (𝔰.ϱ+2)} {γ : S.G E}
    (hnear : S.IsNear γ) :
    genIndex (S.frameModulus j (S.frameProducts γ) : 𝔸f E) ≤
      S.b^((46+296*𝔰.n^2)*Core.numInfPlaces E) := by
  apply genIndex_algebraMap_le_pow_of_norm_sq_le
  intro v
  calc
    ‖Φ v (S.frameModulus j (S.frameProducts γ))‖^2 =
        ((S.M:ℝ)*‖Φ v (leadingMinor (S.frameProducts γ) j)‖^2)^2 := by
      simp [frameModulus,sq,mul_assoc]
    _ ≤ (S.b^23*S.b^(148*𝔰.n^2))^2 := by
      gcongr
      · positivity [S.b_pos]
      · exact S.M_le_b_pow
      · exact S.a32_near_minor_radius_sq_148 hnear v j
    _ = _ := by rw [mul_pow,← pow_mul,← pow_mul,← pow_add]; congr 1; ring

 theorem a32_final_isotropic_gauge_budget {j : Fin (𝔰.ϱ+2)} {γ : S.G E}
    (hnear : S.IsNear γ) :
    (genIndex (S.frameModulus j (S.frameProducts γ) : 𝔸f E))^(𝔰.ϱ*𝔰.n) ≤
      S.b^(342*𝔰.n^4*Core.numInfPlaces E) := by
  have hn : 1 ≤ 𝔰.n := Nat.succ_le_iff.mpr (Nat.succ_pos _)
  have hn2 : 𝔰.n^2 ≤ 𝔰.n^4 := pow_le_pow_right₀ hn (by decide : 2 ≤ 4)
  have hh : 𝔰.ϱ*𝔰.n ≤ 𝔰.n^2 := by
    calc
      _ ≤ 𝔰.n*𝔰.n := Nat.mul_le_mul_right 𝔰.n (by dsimp [Shape.n]; omega)
      _ = _ := (pow_two _).symm
  have he : (46+296*𝔰.n^2)*(𝔰.ϱ*𝔰.n) ≤ 342*𝔰.n^4 := by
    calc
      _ ≤ (46+296*𝔰.n^2)*𝔰.n^2 := Nat.mul_le_mul_left _ hh
      _ = 46*𝔰.n^2+296*𝔰.n^4 := by ring
      _ ≤ _ := by omega
  have hi : 0 ≤ genIndex (S.frameModulus j (S.frameProducts γ) : 𝔸f E) := by
    rw [genIndex_algebraMap]
    positivity
  calc
    _ ≤ (S.b^((46+296*𝔰.n^2)*Core.numInfPlaces E))^(𝔰.ϱ*𝔰.n) :=
      pow_le_pow_left₀ hi (S.a32_near_frame_modulus_index hnear) _
    _ = S.b^(((46+296*𝔰.n^2)*(𝔰.ϱ*𝔰.n))*Core.numInfPlaces E) := by
      rw [← pow_mul]; congr 1; ring
    _ ≤ _ := pow_le_pow_right₀ S.one_le_b (Nat.mul_le_mul_right _ he)

 theorem a32_gram_phase_correction_gauge_budget {γ : S.G E}
    (hnear : S.IsNear γ) {D : ℝ} (hD : 0 ≤ D) (hDbound : D ≤ S.discriminantBound) :
    S.b^(148*𝔰.n^3*Core.numInfPlaces E)*
      (S.b^((296*𝔰.n^2+120*𝔰.n+2)*Core.numInfPlaces E)*
        ((genIndex (((S.M:E)*(S.frameProducts γ).det : E) : 𝔸f E))^𝔰.ϱ*D^(2*𝔰.ϱ)))*
      (genIndex (S.frameModulus ⊤ (S.frameProducts γ) : 𝔸f E))^(𝔰.ϱ*𝔰.n) ≤
      S.b^(1130*𝔰.n^4*Core.numInfPlaces E) := by
  have hn : 1 ≤ 𝔰.n := Nat.succ_le_iff.mpr (Nat.succ_pos _)
  have hn3 : 𝔰.n^3 ≤ 𝔰.n^4 := pow_le_pow_right₀ hn (by decide : 3 ≤ 4)
  have hi : 0 ≤ genIndex (S.frameModulus ⊤ (S.frameProducts γ) : 𝔸f E) := by
    rw [genIndex_algebraMap]; positivity
  calc
    _ ≤ S.b^(148*𝔰.n^3*Core.numInfPlaces E)*S.b^(640*𝔰.n^4*Core.numInfPlaces E)*
        S.b^(342*𝔰.n^4*Core.numInfPlaces E) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left (S.a32_phase_correction_budget hnear hD hDbound)
        (by positivity [S.b_pos])) (S.a32_final_isotropic_gauge_budget hnear)
        (pow_nonneg hi _) (by positivity [S.b_pos])
    _ = S.b^((148*𝔰.n^3+982*𝔰.n^4)*Core.numInfPlaces E) := by
      rw [← pow_add,← pow_add]; congr 1; ring
    _ ≤ _ := pow_le_pow_right₀ S.one_le_b (Nat.mul_le_mul_right _ (by omega))

 theorem a32_squared_gram_phase_correction_gauge_budget {γ : S.G E}
    (hnear : S.IsNear γ) {D : ℝ} (hD : 0 ≤ D) (hDbound : D ≤ S.discriminantBound) :
    (S.b^(148*𝔰.n^3*Core.numInfPlaces E)*
      (S.b^((296*𝔰.n^2+120*𝔰.n+2)*Core.numInfPlaces E)*
        ((genIndex (((S.M:E)*(S.frameProducts γ).det : E) : 𝔸f E))^𝔰.ϱ*D^(2*𝔰.ϱ)))*
      (genIndex (S.frameModulus ⊤ (S.frameProducts γ) : 𝔸f E))^(𝔰.ϱ*𝔰.n))^2 ≤
      S.b^(2260*𝔰.n^4*Core.numInfPlaces E) := by
  have hi : 0 ≤ genIndex (((S.M:E)*(S.frameProducts γ).det : E) : 𝔸f E) := by
    rw [genIndex_algebraMap]; positivity
  have hj : 0 ≤ genIndex (S.frameModulus ⊤ (S.frameProducts γ) : 𝔸f E) := by
    rw [genIndex_algebraMap]; positivity
  have hh := pow_le_pow_left₀ (by positivity [S.b_pos,hi,hj])
    (S.a32_gram_phase_correction_gauge_budget hnear hD hDbound) 2
  convert hh using 1
  rw [← pow_mul]
  congr 1
  ring

end New.Filling
