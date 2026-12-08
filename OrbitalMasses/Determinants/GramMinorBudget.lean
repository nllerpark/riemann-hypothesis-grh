-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.Determinants.GramRadiusBudget

/-! Sharpen the actual leading-minor budget using the actual cut radius.
No bound on arithmetic amplitudes is inferred from this geometric estimate. -/
noncomputable section
open scoped Classical
namespace New.Filling
open Matrix NumberField Real
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : Filling E 𝔰}
  [S.IsAdmissible]


/-- Squared leading minors improve from b^(270n²) to b^(148n²).
The sharper factorial/N bound above is available before exponent rounding. -/
theorem a32_near_minor_radius_sq_148 {g : S.G E} (hg : S.IsNear g)
    (v : InfinitePlace E) (l : Fin (𝔰.ϱ+2)) :
    ‖Φ v (leadingMinor (S.frameProducts g) l)‖^2 ≤ S.b^(148*𝔰.n^2) := by
  have hb : 0 < S.b := S.b_pos
  have hdet : ‖Φ v (leadingMinor (S.frameProducts g) l)‖ ≤
      (l:ℝ)^l.val*S.b^(73*𝔰.n*l.val) := by
    grw [← place_apply, leadingMinor, det_le (by bound [S.a32_near_gram_radius_73 hg v]),
      Nat.factorial_le_pow]
    simp [← pow_mul]
  have hl : (l:ℝ) ≤ S.b := by grw [l.is_le, S.succ_le_b]
  have he : (l.val+73*𝔰.n*l.val)*2 ≤ 148*𝔰.n^2 := by
    nlinarith [S.ten_pow_five_le_varrho,l.is_le]
  grw [hdet,hl,← pow_add,← pow_mul]
  exact pow_le_pow_right₀ S.one_le_b he

end New.Filling
