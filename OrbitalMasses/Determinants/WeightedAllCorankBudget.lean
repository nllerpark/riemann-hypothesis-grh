-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.OrbitalGeometry.WeightedFrameGaugeBudget

/-! All-corank budgets for the actual residual-vector/correction/isotropic
count. Residual packing is supplied separately; no frame cardinality is assumed.
The full squared fiber cost fits one tailScale for every source corank l≤n³. -/
noncomputable section
namespace New.Filling
open NumberField Matrix
open scoped Classical
variable {E : Type} [Field E] [CMType E]
  {𝔰 : Shape} (S : Filling E 𝔰) [S.IsAdmissible]

 theorem a32_all_corank_correction_price {γ : S.G E} (hnear : S.IsNear γ)
    (l : ℕ) {D : ℝ} (hD : 0≤D) (hDbound : D≤S.discriminantBound) :
    (genIndex (((S.M:E)*(S.frameProducts γ).det : E) : 𝔸f E)^l*D^2)^𝔰.ϱ ≤
      S.b^(((148*𝔰.n^2+46)*l+2*𝔰.n^3)*𝔰.ϱ*Core.numInfPlaces E) := by
  have hi : 0≤genIndex (((S.M:E)*(S.frameProducts γ).det : E) : 𝔸f E) := by
    rw [genIndex_algebraMap]
    positivity
  calc
    _ ≤ ((S.b^((148*𝔰.n^2+46)*Core.numInfPlaces E))^l*
        (S.b^(𝔰.n^3*Core.numInfPlaces E))^2)^𝔰.ϱ := by
      gcongr
      · positivity [S.b_pos]
      · exact S.a32_near_correction_modulus_index hnear
      · exact hDbound
    _ = _ := by rw [← pow_mul,← pow_mul,← pow_add,← pow_mul];congr 1;ring

 theorem a32_all_corank_fixed_gram_budget {γ : S.G E} (hnear : S.IsNear γ)
    (l : ℕ) {D : ℝ} (hD : 0≤D) (hDbound : D≤S.discriminantBound) :
    S.b^((148*𝔰.n^2+60*𝔰.n+4)*Core.numInfPlaces E*l)*
      (genIndex (((S.M:E)*(S.frameProducts γ).det : E) : 𝔸f E)^l*D^2)^𝔰.ϱ*
      genIndex (S.frameModulus ⊤ (S.frameProducts γ) : 𝔸f E)^(𝔰.ϱ*𝔰.n) ≤
        S.b^((406*l+344)*𝔰.n^4*Core.numInfPlaces E) := by
  have hn : 1≤𝔰.n := Nat.succ_le_iff.mpr (Nat.succ_pos _)
  have hn1 : 𝔰.n≤𝔰.n^4 := by simpa using pow_le_pow_right₀ hn (by decide : 1≤4)
  have hn2 : 𝔰.n^2≤𝔰.n^4 := pow_le_pow_right₀ hn (by decide : 2≤4)
  have hn3 : 𝔰.n^3≤𝔰.n^4 := pow_le_pow_right₀ hn (by decide : 3≤4)
  have hn4 : 1≤𝔰.n^4 := one_le_pow₀ hn
  have hp : 𝔰.ϱ≤𝔰.n := by dsimp [Shape.n];omega
  have hres : (148*𝔰.n^2+60*𝔰.n+4)*l≤212*𝔰.n^4*l := by
    apply Nat.mul_le_mul_right
    omega
  have hcorr : ((148*𝔰.n^2+46)*l+2*𝔰.n^3)*𝔰.ϱ≤
      194*𝔰.n^4*l+2*𝔰.n^4 := by
    calc
      _ ≤ ((148*𝔰.n^2+46)*l+2*𝔰.n^3)*𝔰.n := Nat.mul_le_mul_left _ hp
      _ = (148*𝔰.n^3+46*𝔰.n)*l+2*𝔰.n^4 := by ring
      _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_right l (by omega)) _
  have he : (148*𝔰.n^2+60*𝔰.n+4)*l+
      ((148*𝔰.n^2+46)*l+2*𝔰.n^3)*𝔰.ϱ+342*𝔰.n^4≤(406*l+344)*𝔰.n^4 := by
    calc
      _ ≤ 212*𝔰.n^4*l+(194*𝔰.n^4*l+2*𝔰.n^4)+342*𝔰.n^4 :=
        Nat.add_le_add_right (Nat.add_le_add hres hcorr) _
      _ = _ := by ring
  have hj : 0≤genIndex (S.frameModulus ⊤ (S.frameProducts γ) : 𝔸f E) := by
    rw [genIndex_algebraMap]
    positivity
  calc
    _ ≤ S.b^((148*𝔰.n^2+60*𝔰.n+4)*Core.numInfPlaces E*l)*
        S.b^(((148*𝔰.n^2+46)*l+2*𝔰.n^3)*𝔰.ϱ*Core.numInfPlaces E)*
        S.b^(342*𝔰.n^4*Core.numInfPlaces E) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left
        (S.a32_all_corank_correction_price hnear l hD hDbound) (by positivity [S.b_pos]))
        (S.a32_final_isotropic_gauge_budget hnear) (pow_nonneg hj _) (by positivity [S.b_pos])
    _ = S.b^(((148*𝔰.n^2+60*𝔰.n+4)*l+
        ((148*𝔰.n^2+46)*l+2*𝔰.n^3)*𝔰.ϱ+342*𝔰.n^4)*Core.numInfPlaces E) := by
      rw [← pow_add,← pow_add];congr 1;ring
    _ ≤ _ := pow_le_pow_right₀ S.one_le_b (Nat.mul_le_mul_right _ he)

 omit [S.IsAdmissible] in
 theorem a32_all_corank_gram_budget (l : ℕ) :
    S.b^(148*𝔰.n^3*Core.numInfPlaces E)*S.b^((406*l+344)*𝔰.n^4*Core.numInfPlaces E) ≤
      S.b^((406*l+492)*𝔰.n^4*Core.numInfPlaces E) := by
  rw [← pow_add]
  apply pow_le_pow_right₀ S.one_le_b
  have hn : 1≤𝔰.n := Nat.succ_le_iff.mpr (Nat.succ_pos _)
  have hh : 𝔰.n^3≤𝔰.n^4 := pow_le_pow_right₀ hn (by decide : 3≤4)
  calc
    _ = (148*𝔰.n^3+(406*l+344)*𝔰.n^4)*Core.numInfPlaces E := by ring
    _ ≤ (148*𝔰.n^4+(406*l+344)*𝔰.n^4)*Core.numInfPlaces E := by gcongr
    _ = _ := by ring

 theorem a32_all_corank_squared_count_le_tailScale {l : ℕ} (hl : l≤𝔰.n^3) :
    S.b^(2*((406*l+492)*𝔰.n^4*Core.numInfPlaces E))≤S.tailScale := by
  apply pow_le_tailScale
  have hn : 1≤𝔰.n := Nat.succ_le_iff.mpr (Nat.succ_pos _)
  have hn4 : 𝔰.n^4≤𝔰.n^9 := pow_le_pow_right₀ hn (by decide : 4≤9)
  have hn7 : 𝔰.n^7≤𝔰.n^9 := pow_le_pow_right₀ hn (by decide : 7≤9)
  have he : 2*((406*l+492)*𝔰.n^4)≤10^5*𝔰.n^9 := by
    calc
      _ ≤ 2*((406*𝔰.n^3+492)*𝔰.n^4) := by gcongr
      _ = 812*𝔰.n^7+984*𝔰.n^4 := by ring
      _ ≤ _ := by omega
  simpa only [← mul_assoc] using Nat.mul_le_mul_right (Core.numInfPlaces E) he

end New.Filling
