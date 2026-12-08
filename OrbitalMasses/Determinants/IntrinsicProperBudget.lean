-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.OrbitalGeometry.IntrinsicQuotientBudget

/-! Proper-cell scalar budgets including the separately required shared-vector
color cost. No source frame count or orbit injection is assumed here. -/
noncomputable section
namespace New.Filling
open NumberField Matrix
open scoped Classical
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape}
  (S : Filling E 𝔰) [S.IsAdmissible]


theorem a32_unified_frame_squared_budget {l : ℕ} (hl : l≤𝔰.n^3) :
    S.b^(2*((406*l+858)*𝔰.n^4*Core.numInfPlaces E))≤S.tailScale := by
  apply pow_le_tailScale
  have hn : 1≤𝔰.n := Nat.succ_le_iff.mpr (Nat.succ_pos _)
  have hn4 : 𝔰.n^4≤𝔰.n^9 := pow_le_pow_right₀ hn (by decide : 4≤9)
  have hn7 : 𝔰.n^7≤𝔰.n^9 := pow_le_pow_right₀ hn (by decide : 7≤9)
  have he : 2*((406*l+858)*𝔰.n^4)≤10^5*𝔰.n^9 := by
    calc
      _ ≤ 2*((406*𝔰.n^3+858)*𝔰.n^4) := by gcongr
      _ = 812*𝔰.n^7+1716*𝔰.n^4 := by ring
      _ ≤ _ := by omega
  simpa only [← mul_assoc] using Nat.mul_le_mul_right (Core.numInfPlaces E) he

end New.Filling
