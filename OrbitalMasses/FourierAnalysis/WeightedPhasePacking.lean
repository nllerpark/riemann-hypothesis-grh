-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import New.Spanning.Unfolding.Terms

/-! Finite uniform count for norm-bounded phases with an explicit integral
denominator. Rational norm-one phases are not presumed integral. -/
noncomputable section
open scoped Classical
namespace New
open NumberField Finset ENNReal
variable {E : Type} [Field E] [CMType E]

 theorem a32_denominator_phase_count (A : Set E) {d : E} (hd : d ≠ 0)
    (hint : ∀ ζ ∈ A,IsIntegral ℤ (d*ζ)) {R : ℝ} (hR : 0 ≤ R)
    (hden : ∀ v : InfinitePlace E,‖Φ v d‖ ≤ R)
    (hphase : ∀ ζ ∈ A,∀ v : InfinitePlace E,‖Φ v ζ‖ ≤ 1) :
    A.encard ≤ ENNReal.ofReal ((1+2*R)^(Core.numInfPlaces E*2)) := by
  let F (ζ : E) (v : InfinitePlace E) : ℂ := Φ v (d*ζ)
  have hsep : A.Pairwise (fun ζ ζ' => (1:ℝ) ≤ ‖F ζ-F ζ'‖) := by
    intro ζ hζ ζ' hζ' hne
    by_contra! hsmall
    have hz := eq_zero_of_forall_norm_lt_one ((hint ζ hζ).sub (hint ζ' hζ')) (fun v => ?_)
    · apply hne
      exact mul_left_cancel₀ hd (sub_eq_zero.mp hz)
    · have hv := (norm_le_pi_norm (F ζ-F ζ') v).trans_lt hsmall
      simpa only [F,Pi.sub_apply,map_sub] using hv
  have hb : ∀ ζ ∈ A,‖F ζ‖ ≤ R := by
    intro ζ hζ
    apply (pi_norm_le_iff_of_nonneg hR).mpr
    intro v
    calc
      _ = ‖Φ v d‖*‖Φ v ζ‖ := by simp [F]
      _ ≤ R*1 := mul_le_mul (hden v) (hphase ζ hζ v) (norm_nonneg _) hR
      _ = R := mul_one _
  have h := New.encard_le_of_separated (by norm_num : (0:ℝ)<1) hR hsep hb
  simpa [Module.finrank_pi_fintype] using h

end New
