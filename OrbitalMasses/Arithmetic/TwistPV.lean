-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import Lib.Analytic.PrimeNumberTheorem.LFunctionGrowth
import Lib.Analytic.PolyaVinogradov

noncomputable section
namespace TrackA35
open Complex Real Set Filter MeasureTheory Asymptotics DirichletCharacter Finset New
open scoped Classical Topology

def partialL {q : ℕ} (χ : DirichletCharacter ℂ q) (L : ℕ) (s : ℂ) : ℂ :=
  ∑ n ∈ Icc 1 L, χ n / (n : ℂ)^s

/-- In the whole open half-plane, partial summation bounds the sharp truncation
error of the actual continued L-function in terms of its ordinary character sums. -/
theorem truncation_of_prefix_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) {L : ℕ} (hL : 1 ≤ L) {B : ℝ}
    (hB : ∀ m : ℕ, ‖∑ n ∈ Icc 1 m, χ n‖ ≤ B)
    {s : ℂ} (hs : 0 < s.re) :
    ‖entireL χ s - partialL χ L s‖ ≤ ‖s‖ * (2*B) * (L : ℝ)^(-s.re) / s.re := by
  classical
  let head (n : ℕ) : ℂ := if n ≤ L then χ n else 0
  let tail : ℕ → ℂ := (fun n : ℕ ↦ χ n) - head
  let A (x : ℝ) := ∑ n ∈ Icc 1 ⌊x⌋₊, tail n
  have hhead (m : ℕ) : (∑ n ∈ Icc 1 m, head n) = ∑ n ∈ Icc 1 (min L m), χ n := by
    unfold head
    rw [← sum_filter]
    congr 1
    ext n
    simp only [mem_filter, Finset.mem_Icc, le_min_iff]
    tauto
  have hA (x : ℝ) : A x = (∑ n ∈ Icc 1 ⌊x⌋₊, χ n) -
      ∑ n ∈ Icc 1 (min L ⌊x⌋₊), χ n := by
    simp only [A,tail,Pi.sub_apply,sum_sub_distrib,hhead]
  have hAle (x : ℝ) (_ : 1 < x) : ‖A x‖ ≤ 2*B := by
    rw [hA]
    exact (norm_sub_le _ _).trans ((add_le_add (hB _) (hB _)).trans_eq (two_mul B).symm)
  have hA0 {x : ℝ} (hx : x ≤ L) : A x = 0 := by
    rw [hA,min_eq_right (Nat.floor_le_of_le (by exact_mod_cast hx)),sub_self]
  have hmeas : Measurable A := (measurable_of_countable
    fun m : ℕ ↦ ∑ n ∈ Icc 1 m, tail n).comp Nat.measurable_floor
  let T (z : ℂ) := ∫ x : ℝ in Ioi (1:ℝ), A x * x ^ (-(z+1))
  have holL (z : ℂ) : DifferentiableAt ℂ (partialL χ L) z := by
    apply DifferentiableAt.fun_sum
    intro n hn
    have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast Nat.one_le_iff_ne_zero.mp (Finset.mem_Icc.mp hn).1
    exact (differentiableAt_const _).div (differentiableAt_id.const_cpow (.inl hn'))
      (Complex.cpow_ne_zero_iff.mpr (.inl hn'))
  have hright (z : ℂ) (hz : 1 < z.re) : entireL χ z - partialL χ L z = z * T z := by
    have nhead (n : ℕ) : ‖head n‖ ≤ 1 := by dsimp [head]; split <;> simp [χ.norm_le_one]
    have ntail (n : ℕ) : ‖tail n‖ ≤ 1 := by
      dsimp [tail,head]; split <;> simp [χ.norm_le_one]
    have hd : LSeries head z = partialL χ L z := by
      unfold LSeries partialL
      rw [tsum_eq_sum fun n hn ↦ ?_]
      · apply sum_congr rfl
        intro n hn
        simp [LSeries.term,head,(Finset.mem_Icc.mp hn).2,(Nat.one_le_iff_ne_zero.mp (Finset.mem_Icc.mp hn).1)]
      · by_cases hn0 : n = 0
        · simp [hn0]
        · have hnl : ¬n ≤ L := fun h ↦ hn (Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hn0,h⟩)
          simp [LSeries.term,head,hnl,hn0]
    have hnorm : (fun m : ℕ ↦ ∑ n ∈ Icc 1 m, ‖tail n‖) =O[atTop]
        fun m ↦ (m:ℝ)^(1:ℝ) := by
      refine isBigO_of_le _ fun m ↦ ?_
      have hn : ∑ n ∈ Icc 1 m, ‖tail n‖ ≤ m := by
        simpa using (Finset.Icc 1 m).sum_le_card_nsmul _ 1 fun n _ ↦ ntail n
      simpa [abs_of_nonneg,Finset.sum_nonneg] using hn
    rw [show entireL χ z = χ.LFunction z by simp [entireL,hχ], χ.LFunction_eq_LSeries hz, ← hd,
      ← LSeries_sub (χ.LSeriesSummable_of_one_lt_re hz)
        (LSeriesSummable_of_bounded_of_one_lt_re (fun n _ ↦ nhead n) hz)]
    exact LSeries_eq_mul_integral' tail zero_le_one hz hnorm
  have hId : EqOn (fun z ↦ entireL χ z - partialL χ L z) (fun z ↦ z * T z)
      {z : ℂ | 0 < z.re} := by
    have analytic {f : ℂ → ℂ} (hf : ∀ z : ℂ, 0 < z.re → DifferentiableAt ℂ f z) :
        AnalyticOnNhd ℂ f {z : ℂ | 0 < z.re} :=
      DifferentiableOn.analyticOnNhd (fun z hz ↦ (hf z hz).differentiableWithinAt) (isOpen_re_gt 0)
    exact (analytic fun z _ ↦ (analyticAt_entireL χ z).differentiableAt.sub (holL z)
      ).eqOn_of_preconnected_of_eventuallyEq
        (analytic fun _ hz ↦ differentiableAt_id.mul (differentiableAt_integral_mul_cpow hmeas hAle hz))
        (convex_halfSpace_re_gt 0).isPreconnected (by simp : (2:ℂ) ∈ {z : ℂ | 0 < z.re})
        (eventually_of_mem ((isOpen_re_gt 1).mem_nhds (by simp)) hright)
  have lpos : (0:ℝ) < L := by exact_mod_cast (Nat.zero_lt_of_lt hL)
  have lge : (1:ℝ) ≤ L := by exact_mod_cast hL
  have hexp : -(s.re+1) < -1 := by linarith
  have htail : T s = ∫ x : ℝ in Ioi (L:ℝ), A x * x ^ (-(s+1)) := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi (Set.Ioi_subset_Ioi lge)
    intro x hx
    simp [hA0 (le_of_not_gt hx.2)]
  have hval : entireL χ s - partialL χ L s = s * T s := hId hs
  rw [hval,norm_mul,htail]
  have hbound := norm_integral_le_of_norm_le
    ((integrableOn_Ioi_rpow_of_lt hexp lpos).const_mul (2*B))
    (ae_restrict_of_forall_mem measurableSet_Ioi fun x (hx : (L:ℝ) < x) ↦
      norm_mul_cpow_neg_add_one_le (s := s) hAle (lge.trans_lt hx))
  rw [integral_const_mul,integral_Ioi_rpow_of_lt hexp lpos] at hbound
  convert mul_le_mul_of_nonneg_left hbound (norm_nonneg s) using 1
  simp [neg_div_neg_eq]
  ring

/-- Explicit sharp truncation at a zero, for every nonprincipal character,
including complex and imprimitive mixed twists. -/
theorem partialL_at_zero {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) {L : ℕ} (hL : 1 ≤ L) {s : ℂ} (hs : 0 < s.re)
    (hz : entireL χ s = 0) :
    ‖partialL χ L s‖ ≤ ‖s‖ * (4 * Real.sqrt q * (1+Real.log q)) *
      (L : ℝ)^(-s.re) / s.re := by
  have hB (m : ℕ) : ‖∑ n ∈ Finset.Icc 1 m, χ n‖ ≤ 2 * Real.sqrt q * (1+Real.log q) := by
    rw [show Finset.Icc 1 m = Finset.Ioc 0 m by ext i; simp; omega]
    exact polya_vinogradov hχ m
  have h := truncation_of_prefix_bound χ hχ hL hB hs
  rw [hz,zero_sub,norm_neg] at h
  convert h using 1
  ring


end TrackA35
