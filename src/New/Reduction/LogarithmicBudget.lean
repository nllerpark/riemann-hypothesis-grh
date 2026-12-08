import New.Reduction.MainInequality
import New.Reduction.LogarithmicSelection

namespace New
open Real Finset Data Module Submodule

/-- The all-rank determinant comparison with the short logarithmic family and
the auxiliary completion height linear in b. -/
theorem star_inequality_of_logarithmic_family {P : Parameters} (D : Data P)
    (family : ∃ t : Finset D.chosenGL,
      (#t * finrank ℂ D.ramifiedSourceForms : ℝ) ≤ D.targetDim * (66 * D.logX) ∧
      (1-(D.x^63)⁻¹)*D.targetDim ≤ finrank ℂ ↥(⨆ g ∈ t, (D.normalizedPoincare g).range)) :
    D.m * D.totalRemainder ≤ (2000001/1000000:ℝ)*(D.f*D.a*D.logB^4) := by
  let S : ℝ := D.f*D.a*D.logB^4
  let v := (D.x^63)⁻¹
  have hv : v ≤ 1/1000000000 := D.le_of_hasLogBound
  obtain ⟨r,hr,hr',hcost⟩ := exists_rank_collision D (66 * D.logX) v family
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hcharge : D.b + v*D.completionHeight ≤ S / 1000000000 := by
    dsimp only [v, completionHeight, S]
    have hmain : (D.x^63)⁻¹ * (D.x^99 + D.x^75*D.b+D.b) =
        D.x^36 + D.b*D.x^12 + D.b/(D.x^63) := by field_simp
    rw [hmain]
    have h₁ : D.x^36 ≤ D.b*D.x^12 := D.le_of_hasLogBound
    have h₂ : D.b/D.x^63 ≤ D.b*D.x^12 := D.le_of_hasLogBound
    have h₃ : D.b ≤ D.b*D.x^12 := D.le_of_hasLogBound
    have h₄ : 4000000000 * (D.b*D.x^12) ≤ D.f*D.a*D.logB^4 := D.le_of_hasLogBound
    linarith only [h₁,h₂,h₃,h₄]
  have hindex : 4*(66*D.logX)*D.errorUnit ≤ S / 1000000000 := by
    have hrates : 264*D.logX ≤ D.logB / 1000000000 := by
      linarith only [D.logX_le_logX₁,D.logX₁_le_logB,D.constantBound_le,D.mul_log_logB_le_logX,(le_constantBound (P:=P)).1]
    calc 4*(66*D.logX)*D.errorUnit = (264*D.logX)*D.errorUnit := by ring
         _ ≤ (D.logB/1000000000)*D.errorUnit :=
           mul_le_mul_of_nonneg_right hrates (HasLogBound.pos D).le
         _ = S/1000000000 := by dsimp [S, Data.errorUnit]; ring
  have hH := mul_le_mul_of_nonneg_right (show 1-r ≤ v by linarith) D.completionHeight_pos.le
  have hA := mul_le_mul_of_nonneg_right hr' D.mainAmount_nonneg
  have hlow : (1-1/1000000000:ℝ)*S ≤ r*S :=
    mul_le_mul_of_nonneg_right (by linarith only [hr,hv]) hS
  change D.mainAmount - S - D.b ≤ r*(D.mainAmount-D.m*D.totalRemainder+S)+
    4*(66*D.logX)*D.errorUnit+(1-r)*D.completionHeight at hcost
  change D.m*D.totalRemainder ≤ (2000001/1000000:ℝ)*S
  apply le_of_mul_le_mul_left (a := r) _ (by linarith only [hr,hv])
  nlinarith only [hcost,hH,hA,hlow,hS,hindex,hcharge]

theorem star_inequality_logarithmic {P : Parameters} (D : Data P) :
    D.m * D.totalRemainder ≤ (2000001/1000000:ℝ)*(D.f*D.a*D.logB^4) :=
  star_inequality_of_logarithmic_family D D.exists_logarithmic_family

end New
