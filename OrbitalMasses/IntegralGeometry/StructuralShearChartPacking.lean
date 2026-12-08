-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.Determinants.GramRadiusBudget
import New.Spanning.RemainingTerms.FrameCount

/-! Direct integral Gram packing for an actual opposite-shear frame chart.
No FramesOverLattice counting theorem or lattice inventory occurs in the proof. -/
noncomputable section
namespace New.Filling
open NumberField Matrix Module Fintype ENNReal
open scoped Classical BigOperators
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰)

/-- Any Gram-injective set of actual near integral terms has this elementary
packing bound, with no ambient k-dimensional frame count. -/
theorem a32_gram_injective_near_count [S.IsAdmissible]
    {c : S.Classes} {B : Set (S.Classes × S.G E)}
    (hnear : ∀ p ∈ B, S.IsNear p.2)
    (hover : ∀ p ∈ B, ∃ s, p.2 ∈ S.termsOver c s p.1)
    (hinj : Set.InjOn (fun p : S.Classes × S.G E => S.frameProducts p.2) B) :
    B.encard ≤ ENNReal.ofReal (S.b^(148*𝔰.n^3*Core.numInfPlaces E)) := by
  have hcount : B.encard ≤ ENNReal.ofReal
      ((1+2*S.b^(73*𝔰.n))^(card (Fin 𝔰.n × Fin 𝔰.n)*Core.numInfPlaces E*2)) := by
    apply encard_le_of_isIntegral_norm_le
      (fun p (ij : Fin 𝔰.n × Fin 𝔰.n) => S.frameProducts p.2 ij.1 ij.2) (by positivity [S.b_pos])
    · intro p hp ij
      obtain ⟨s,hs⟩ := hover p hp
      exact ⟨isIntegral_frameProducts hs ij.1 ij.2,
        fun v => S.a32_near_gram_radius_73 (hnear p hp) v ij.1 ij.2⟩
    · intro p hp q hq he
      apply hinj hp hq
      ext i j
      exact congrFun he (i,j)
  have hr : 1+2*S.b^(73*𝔰.n) ≤ S.b^(74*𝔰.n) := by
    have hx : 1 ≤ S.b^(73*𝔰.n) := one_le_pow₀ S.one_le_b
    have hbn : (3:ℝ) ≤ S.b^𝔰.n := by
      have h := pow_le_pow_right₀ S.one_le_b (show 1 ≤ 𝔰.n by simp [Shape.n])
      rw [pow_one] at h
      exact (show (3:ℝ) ≤ S.b by have h:=S.thousand_le_b; linarith).trans h
    calc _ ≤ 3*S.b^(73*𝔰.n) := by linarith
      _ ≤ S.b^𝔰.n*S.b^(73*𝔰.n) := mul_le_mul_of_nonneg_right hbn (by positivity [S.b_pos])
      _ = _ := by rw [← pow_add]; congr 1; omega
  calc (B.encard : ℝ≥0∞) ≤ _ := hcount
    _ ≤ ENNReal.ofReal ((S.b^(74*𝔰.n))^(card (Fin 𝔰.n × Fin 𝔰.n)*Core.numInfPlaces E*2)) := by
      exact ofReal_le_ofReal (pow_le_pow_left₀ (by positivity [S.b_pos]) hr _)
    _ = _ := by
      rw [← pow_mul]
      congr 2
      simp only [Fintype.card_prod,Fintype.card_fin]
      ring


end New.Filling
