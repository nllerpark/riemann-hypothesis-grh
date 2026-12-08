-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.FourierAnalysis.WeightedActualPhaseCount

/-! Exact source budgets for a proposed finite correction quotient.
The quotient cardinality theorem and its actual IsLift application are separate;
this module does not assume them silently or assert a complete frame count. -/
noncomputable section
open scoped Classical
namespace New.Filling
open Matrix NumberField Finset
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰) [S.IsAdmissible]

 theorem a32_near_correction_modulus_index {γ : S.G E} (hnear : S.IsNear γ) :
    genIndex (((S.M:E)*(S.frameProducts γ).det : E) : 𝔸f E) ≤
      S.b^((148*𝔰.n^2+46)*Core.numInfPlaces E) := by
  apply genIndex_algebraMap_le_pow_of_norm_sq_le
  intro v
  calc
    _ = (S.M:ℝ)^2*‖Φ v (S.frameProducts γ).det‖^2 := by simp [mul_pow]
    _ ≤ (S.b^23)^2*S.b^(148*𝔰.n^2) := by
      gcongr
      · exact S.M_le_b_pow
      · exact S.a32_near_minor_radius_sq_148 hnear v ⊤
    _ = _ := by rw [← pow_mul,← pow_add]; congr 1; omega

 theorem a32_corank_one_correction_price {γ : S.G E} (hnear : S.IsNear γ)
    {D : ℝ} (hD : 0 ≤ D) (hDbound : D ≤ S.discriminantBound) :
    (genIndex (((S.M:E)*(S.frameProducts γ).det : E) : 𝔸f E))^𝔰.ϱ*D^(2*𝔰.ϱ) ≤
      S.b^((148*𝔰.n^2+46+2*𝔰.n^3)*𝔰.ϱ*Core.numInfPlaces E) := by
  calc
    _ ≤ (S.b^((148*𝔰.n^2+46)*Core.numInfPlaces E))^𝔰.ϱ*
        (S.b^(𝔰.n^3*Core.numInfPlaces E))^(2*𝔰.ϱ) := by
      have hi : 0 ≤ genIndex (((S.M:E)*(S.frameProducts γ).det : E) : 𝔸f E) := by
        rw [genIndex_algebraMap]
        positivity
      exact mul_le_mul (pow_le_pow_left₀ hi (S.a32_near_correction_modulus_index hnear) _)
        (pow_le_pow_left₀ hD hDbound _) (pow_nonneg hD _) (by positivity [S.b_pos])
    _ = _ := by rw [← pow_mul,← pow_mul,← pow_add]; congr 1; ring

 theorem a32_phase_correction_budget {γ : S.G E} (hnear : S.IsNear γ)
    {D : ℝ} (hD : 0 ≤ D) (hDbound : D ≤ S.discriminantBound) :
    S.b^((296*𝔰.n^2+120*𝔰.n+2)*Core.numInfPlaces E)*
      ((genIndex (((S.M:E)*(S.frameProducts γ).det : E) : 𝔸f E))^𝔰.ϱ*D^(2*𝔰.ϱ)) ≤
      S.b^(640*𝔰.n^4*Core.numInfPlaces E) := by
  have hn : 1 ≤ 𝔰.n := Nat.succ_le_iff.mpr (Nat.succ_pos _)
  have hn1 : 𝔰.n ≤ 𝔰.n^4 := by simpa using pow_le_pow_right₀ hn (by decide : 1 ≤ 4)
  have hn2 : 𝔰.n^2 ≤ 𝔰.n^4 := pow_le_pow_right₀ hn (by decide : 2 ≤ 4)
  have hn3 : 𝔰.n^3 ≤ 𝔰.n^4 := pow_le_pow_right₀ hn (by decide : 3 ≤ 4)
  have hK : (148*𝔰.n^2+46+2*𝔰.n^3)*𝔰.ϱ ≤
      148*𝔰.n^3+46*𝔰.n+2*𝔰.n^4 := by
    calc
      _ ≤ (148*𝔰.n^2+46+2*𝔰.n^3)*𝔰.n := Nat.mul_le_mul_left _ (by dsimp [Shape.n]; omega)
      _ = _ := by ring
  have he : (296*𝔰.n^2+120*𝔰.n+2)+(148*𝔰.n^2+46+2*𝔰.n^3)*𝔰.ϱ ≤
      640*𝔰.n^4 := by omega
  calc
    _ ≤ S.b^((296*𝔰.n^2+120*𝔰.n+2)*Core.numInfPlaces E)*
        S.b^((148*𝔰.n^2+46+2*𝔰.n^3)*𝔰.ϱ*Core.numInfPlaces E) :=
      mul_le_mul_of_nonneg_left (S.a32_corank_one_correction_price hnear hD hDbound)
        (by positivity [S.b_pos])
    _ = S.b^(((296*𝔰.n^2+120*𝔰.n+2)+(148*𝔰.n^2+46+2*𝔰.n^3)*𝔰.ϱ)*Core.numInfPlaces E) := by
      rw [← pow_add]; congr 1; ring
    _ ≤ _ := pow_le_pow_right₀ S.one_le_b (Nat.mul_le_mul_right _ he)

 theorem a32_squared_phase_correction_budget {γ : S.G E} (hnear : S.IsNear γ)
    {D : ℝ} (hD : 0 ≤ D) (hDbound : D ≤ S.discriminantBound) :
    (S.b^((296*𝔰.n^2+120*𝔰.n+2)*Core.numInfPlaces E)*
      ((genIndex (((S.M:E)*(S.frameProducts γ).det : E) : 𝔸f E))^𝔰.ϱ*D^(2*𝔰.ϱ)))^2 ≤
      S.b^(1280*𝔰.n^4*Core.numInfPlaces E) := by
  have hi : 0 ≤ genIndex (((S.M:E)*(S.frameProducts γ).det : E) : 𝔸f E) := by
    rw [genIndex_algebraMap]
    positivity
  have h := pow_le_pow_left₀ (by positivity [S.b_pos,hi])
    (S.a32_phase_correction_budget hnear hD hDbound) 2
  convert h using 1
  rw [← pow_mul]
  congr 1
  ring

end New.Filling
