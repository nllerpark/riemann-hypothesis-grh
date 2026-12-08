-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.OrbitalGeometry.WeightedFrameGaugeBudget

/-! The actual leading-minor denominator for the projected correction quotient.
These are scalar budgets, not a theorem that a source frame family injects into
that quotient. The latter geometric construction is a separate obligation. -/
noncomputable section
namespace New.Filling
open NumberField Matrix
open scoped Classical
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape}
  (S : Filling E 𝔰) [S.IsAdmissible]

theorem a32_intrinsic_projected_index_budget {j : Fin (𝔰.ϱ+2)} {γ : S.G E}
    (hnear : S.IsNear γ) :
    genIndex (((S.M:E)^j.val*leadingMinor (S.frameProducts γ) j : E) : 𝔸f E) ≤
      S.b^((46*j.val+148*𝔰.n^2)*Core.numInfPlaces E) := by
  apply genIndex_algebraMap_le_pow_of_norm_sq_le
  intro v
  calc
    ‖Φ v ((S.M:E)^j.val*leadingMinor (S.frameProducts γ) j)‖^2 =
        ((S.M:ℝ)^j.val)^2*‖Φ v (leadingMinor (S.frameProducts γ) j)‖^2 := by
      simp only [map_mul,map_pow,map_natCast,norm_mul,norm_pow,norm_natCast,mul_pow]
    _ ≤ ((S.b^23)^j.val)^2*S.b^(148*𝔰.n^2) := by
      gcongr
      · exact S.M_le_b_pow
      · exact S.a32_near_minor_radius_sq_148 hnear v j
    _ = _ := by
      rw [← pow_mul,← pow_mul,← pow_add]
      congr 1
      ring

theorem a32_intrinsic_correction_budget {j : Fin (𝔰.ϱ+2)} {γ : S.G E}
    (hnear : S.IsNear γ) (hj : j.val≤𝔰.ϱ) (l : ℕ)
    {D : ℝ} (hD : 0≤D) (hDbound : D≤S.discriminantBound) :
    genIndex (((S.M:E)^j.val*leadingMinor (S.frameProducts γ) j : E) : 𝔸f E)^l*
      D^(2*j.val) ≤ S.b^((194*l+2)*𝔰.n^4*Core.numInfPlaces E) := by
  have hn : 1≤𝔰.n := Nat.succ_le_iff.mpr (Nat.succ_pos _)
  have hjn : j.val≤𝔰.n := hj.trans (by dsimp [Shape.n];omega)
  have hn1 : 𝔰.n≤𝔰.n^4 := by simpa using pow_le_pow_right₀ hn (by decide : 1≤4)
  have hn2 : 𝔰.n^2≤𝔰.n^4 := pow_le_pow_right₀ hn (by decide : 2≤4)
  have hcoef : 46*j.val+148*𝔰.n^2≤194*𝔰.n^4 := by omega
  have hdisc : 2*j.val*𝔰.n^3≤2*𝔰.n^4 := by
    calc
      _ ≤ 2*𝔰.n*𝔰.n^3 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hjn)
      _ = _ := by ring
  have hexp : (46*j.val+148*𝔰.n^2)*l+𝔰.n^3*(2*j.val)≤(194*l+2)*𝔰.n^4 := by
    calc
      _ ≤ 194*𝔰.n^4*l+2*𝔰.n^4 := Nat.add_le_add
        (Nat.mul_le_mul_right _ hcoef) (by simpa only [Nat.mul_comm] using hdisc)
      _ = _ := by ring
  have hindex : 0≤genIndex (((S.M:E)^j.val*leadingMinor (S.frameProducts γ) j : E) : 𝔸f E) := by
    rw [genIndex_algebraMap]
    positivity
  calc
    _ ≤ (S.b^((46*j.val+148*𝔰.n^2)*Core.numInfPlaces E))^l*
        (S.b^(𝔰.n^3*Core.numInfPlaces E))^(2*j.val) := by
      exact mul_le_mul
        (pow_le_pow_left₀ hindex (S.a32_intrinsic_projected_index_budget (j:=j) hnear) l)
        (pow_le_pow_left₀ hD hDbound (2*j.val)) (pow_nonneg hD _)
        (by positivity [S.b_pos])
    _ = S.b^(((46*j.val+148*𝔰.n^2)*l+𝔰.n^3*(2*j.val))*Core.numInfPlaces E) := by
      rw [← pow_mul,← pow_mul,← pow_add]
      congr 1
      ring
    _ ≤ _ := pow_le_pow_right₀ S.one_le_b (Nat.mul_le_mul_right _ hexp)


end New.Filling
