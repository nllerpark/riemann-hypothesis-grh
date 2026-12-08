-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.Arithmetic.TwistDensity

noncomputable section
namespace TrackA34
open New TrackA31 Complex Filter Set DirichletCharacter
open scoped Classical Topology

/-- Actual entire-L zeros, counted with analytic multiplicity on any compact set. -/
private theorem finite_L_zeros {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {K : Set ℂ} (hK : IsCompact K) : (K ∩ {s | entireL χ s = 0}).Finite := by
  have hne : {s | entireL χ s ≠ 0} ∈ codiscreteWithin K := by
    apply mem_codiscreteWithin_iff_forall_mem_nhdsNE.mpr
    intro z _
    have h := (analyticAt_entireL χ z).eventually_eq_zero_or_eventually_ne_zero
    exact mem_of_superset (h.resolve_left (fun hz ↦ (analyticOrderAt_entireL_ne_top χ z)
      (analyticOrderAt_eq_top.mpr hz))) Set.subset_union_left
  apply (hK.finite_sdiff_of_mem_codiscreteWithin hne).subset
  intro z hz
  exact ⟨hz.1,fun h ↦ h hz.2⟩

def compactZeroCount {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {K : Set ℂ} (hK : IsCompact K) : ℕ :=
  ∑ z ∈ (finite_L_zeros χ hK).toFinset, analyticOrderNatAt (entireL χ) z

theorem point_order_le_compact_count {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {K : Set ℂ} (hK : IsCompact K) {z : ℂ} (hz : z ∈ K) :
    analyticOrderNatAt (entireL χ) z ≤ compactZeroCount χ hK := by
  by_cases h : entireL χ z = 0
  · exact Finset.single_le_sum (f:=fun z ↦ analyticOrderNatAt (entireL χ) z)
      (fun _ _ ↦ Nat.zero_le _) ((finite_L_zeros χ hK).mem_toFinset.mpr ⟨hz,h⟩)
  · simp [(analyticOrderNatAt_entireL_eq_zero_iff χ z).mpr h]


def twistRectangle (σ H : ℝ) := Set.Icc σ 1 ×ℂ Set.Icc (-H) H

private theorem rectangle_compact (σ H : ℝ) : IsCompact (twistRectangle σ H) :=
  isCompact_Icc.reProdIm isCompact_Icc

/-- Actual finite integer in the classical density bound, with the original modulus
and multiplicity convention. -/
def rectangleIncidences (q : ℕ) [NeZero q] (σ H : ℝ) (d : Nat.Primes) : ℕ :=
  ∑ ξ : DirichletCharacter ℂ q, compactZeroCount (quadTwist ξ d) (rectangle_compact σ H)

theorem twisted_order_le_incidences (q : ℕ) [NeZero q] (d : Nat.Primes)
    {σ H : ℝ} {z : ℂ} (hz : σ ≤ z.re) (him : |z.im| ≤ H) :
    twistedOrders q d z ≤ rectangleIncidences q σ H d := by
  by_cases h : 1 ≤ z.re
  · simp [twistedOrders_zero_of_one_le q d h]
  · have hzK : z ∈ twistRectangle σ H := ⟨⟨hz,le_of_not_ge h⟩,abs_le.mp him⟩
    unfold twistedOrders rectangleIncidences
    push_cast
    apply Finset.sum_le_sum
    intro ξ _
    exact_mod_cast point_order_le_compact_count (quadTwist ξ d) (rectangle_compact σ H) hzK


end TrackA34
