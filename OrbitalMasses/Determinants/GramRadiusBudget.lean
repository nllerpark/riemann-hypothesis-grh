-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import New.Spanning.Unfolding.Terms

/-! Retain the actual cut radius before the old coarse exponent rounding.
These are actual source-geometric bounds, not amplitude-energy estimates. -/
noncomputable section
open scoped Classical
namespace New.Filling
open Matrix NumberField Real
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : Filling E 𝔰}
  [S.IsAdmissible]

/-- The existing reduced-domain frame bound gives b^(6n+29) directly. -/
theorem a32_boxed_frame_radius {y : InfinitePlace E → 𝔰.G₁}
    (hy : y ∈ S.boxedPoints) (v : InfinitePlace E) (a : Fin (𝔰.ϱ+1)) :
    ‖frameVector (y v) a‖ ≤ S.b^(6*𝔰.n+29) := by
  have hb : 0 < S.b := S.b_pos
  have hD : S.IsResidueDomain (Classical.epsilon S.IsResidueDomain) :=
    Classical.epsilon_spec S.exists_isResidueDomain
  calc _ ≤ S.b^27*besselLength (y v) := hD.mem_frameBox hy.1 v a
       _ ≤ S.b^27*S.b^(6*𝔰.n+2) := by
          gcongr
          exact S.inCut_of_mem_boxedPoints hy v
       _ = _ := by rw [← pow_add]; congr 1; omega

/-- Keep the exact anisotropic real-frame scale and N, before replacing them
by the size parameter. -/
theorem a32_near_gram_anisotropic {g : S.G E} (hg : S.IsNear g)
    (v : InfinitePlace E) (a b : Fin (𝔰.ϱ+1)) :
    |S.realM v|^(𝔰.ϱ-a+(𝔰.ϱ-b))*‖Φ v (S.frameProducts g a b)‖ ≤
      S.N*S.b^(12*𝔰.n+58) := by
  have hb : 0 < S.b := S.b_pos
  have hN : 0 < S.N := S.N_prime.pos
  obtain ⟨y,hy,hy'⟩ := hg
  have he : |S.realM v|^(𝔰.ϱ-a+(𝔰.ϱ-b))*‖Φ v (S.frameProducts g a b)‖ ≤
      S.N*‖frameVector (y v) a‖*‖frameVector (((S.ratToInf g)⁻¹*y) v) b‖ := by
    simpa [field, ← pow_add] using norm_realFrameGram_le_mul (S.ratToInf g v) (y v) a b
  calc _ ≤ _ := he
       _ ≤ (S.N:ℝ)*S.b^(6*𝔰.n+29)*S.b^(6*𝔰.n+29) := by
          gcongr
          · exact S.a32_boxed_frame_radius hy v a
          · exact S.a32_boxed_frame_radius hy' v b
       _ = _ := by rw [mul_assoc, ← pow_add]; congr 1; ring

/-- The uniform bound retaining the actual auxiliary prime. -/
theorem a32_near_gram_radius {g : S.G E} (hg : S.IsNear g)
    (v : InfinitePlace E) (a b : Fin (𝔰.ϱ+1)) :
    ‖Φ v (S.frameProducts g a b)‖ ≤ S.N*S.b^(12*𝔰.n+58) := by
  have hp := one_le_pow₀ (S.one_le_abs_realM v) (n := 𝔰.ϱ-a+(𝔰.ϱ-b))
  exact (le_mul_of_one_le_left (norm_nonneg _) hp).trans (S.a32_near_gram_anisotropic hg v a b)

/-- At the actual n>=100001, the coarse 134n exponent improves to 73n. -/
theorem a32_near_gram_radius_73 {g : S.G E} (hg : S.IsNear g)
    (v : InfinitePlace E) (a b : Fin (𝔰.ϱ+1)) :
    ‖Φ v (S.frameProducts g a b)‖ ≤ S.b^(73*𝔰.n) := by
  have hb : 0 < S.b := S.b_pos
  apply (S.a32_near_gram_radius hg v a b).trans
  calc _ ≤ S.b^(60*𝔰.n)*S.b^(12*𝔰.n+58) := by
          gcongr
          exact S.N_le
       _ = S.b^(72*𝔰.n+58) := by rw [← pow_add]; congr 1; ring
       _ ≤ _ := pow_le_pow_right₀ S.one_le_b (by
          have h := S.ten_pow_five_le_varrho
          simp only [Shape.n]
          omega)


end New.Filling
