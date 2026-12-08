-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
/-
Adapted material and project-specific additions.
Upstream proof: Levent Alpöge. Readable edition: Copyright 2026 Anthropic, PBC.
Modifications and original contributions: Copyright (c) 2026 Park Junhu.
SPDX-License-Identifier: Apache-2.0
Source details and retained third-party credits: FILE_PROVENANCE_MANIFEST.tsv and ATTRIBUTION.md.
-/
import OrbitalMasses.OrbitalGeometry.MassSharperBudget
import OrbitalMasses.OrbitalGeometry.MassAuxiliaryTransfer

/-! Use the same CM field, measure, ranks and masses as the two admissibility
arms. The signed mass error sums across ranks before the level correction. -/
noncomputable section
open New New.Data Finset Real NumberField
namespace TrackA35.MassPrice
variable {P : Parameters} (D : Data P)

/-- Highest exponent allowed by checkpoint 18 at the lowest rank of the interval. -/
def rankBits : ℕ := (D.k - 8) / 4

theorem rankBits_maximal (u : ℕ) : 4*u+8 ≤ D.k ↔ u ≤ rankBits D := by
  have hk : 8 ≤ D.k := D.nat_le_of_hasLogBound
  dsimp [rankBits]
  omega

theorem rankBits_ge_two_varrho : 2*D.ϱ ≤ rankBits D :=
  (rankBits_maximal D _).mp D.nat_le_of_hasLogBound

theorem rank_optimized_mass :
    |∑ i ∈ Ico D.k D.r, (log (mass D.E (i + 1)) - log (mass D.E i) -
      D.f * ((i + 1 / 2) * log D.rootDisc + log i.factorial - (i + 1) * log (2 * π)))| ≤
      6 / (2 : ℝ) ^ rankBits D := by
  have hv : D.ϱ ≤ rankBits D := by have := rankBits_ge_two_varrho D; omega
  apply New.a32_sharper_rank_adaptive_mass_ratio_sum_le
  · exact (D.nat_le_of_hasLogBound : 8*D.f ≤ 2^D.ϱ).trans (Nat.pow_le_pow_right (by decide) hv)
  · exact (rankBits_maximal D _).mpr le_rfl

theorem rank_optimized_sphere (i : ℕ) (hi : D.k ≤ i) :
    |log (∏ v : D.Φ, D.unitSphereMass (i+1) v) - (log (mass D.E i) - log (mass D.E (i+1)))| ≤
      3 / (4 * (2 : ℝ)^((i-8)/4)) := by
  have h : D.ϱ ≤ (i-8)/4 := by
    have := rankBits_ge_two_varrho D
    dsimp [rankBits] at this
    omega
  have hk : 8 ≤ D.k := D.nat_le_of_hasLogBound
  rw [log_prod_unitSphereMass, ← neg_sub (log (mass D.E (i+1))), neg_sub_neg]
  apply New.a32_abs_log_mass_ratio_sub_le_three_quarters
  · exact (D.nat_le_of_hasLogBound : 8*D.f ≤ 2^D.ϱ).trans (Nat.pow_le_pow_right (by decide) h)
  · omega

/-- Unused part of the old rank-by-rank allocation, in logarithmic units. -/
def intervalReserve : ℝ := (2 * (↑(D.r - D.k) : ℝ) - 6) / 2 ^ D.ϱ


theorem interval_reserve_lower : 10 / (2 : ℝ) ^ D.ϱ ≤ intervalReserve D := by
  have hm : 9 ≤ D.m := D.nat_le_of_hasLogBound
  have h : 8 ≤ D.r - D.k := by have := D.r_add_one; omega
  have h' : (8 : ℝ) ≤ ↑(D.r - D.k) := by exact_mod_cast h
  exact div_le_div_of_nonneg_right (by linarith : 10 ≤ 2 * (↑(D.r - D.k) : ℝ) - 6) (by positivity)

def optimalReserve : ℝ := 2 * (↑(D.r-D.k) : ℝ)/2^D.ϱ - 6/(2:ℝ)^rankBits D

theorem optimalReserve_ge : intervalReserve D ≤ optimalReserve D := by
  have h : D.ϱ ≤ rankBits D := by have := rankBits_ge_two_varrho D; omega
  have hc : 6/(2:ℝ)^rankBits D ≤ 6/2^D.ϱ :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) h)
  simp only [optimalReserve,intervalReserve,sub_div]
  linarith

/-- Minimal dyadic exponent that bounds the actual degree of the CM field. -/
def degreeBits : ℕ := Nat.clog 2 (Module.finrank ℚ D.E)

/-- Best exponent admitted by the two-rank estimate at rank i and the actual degree. -/
def twoRankBits (i : ℕ) : ℕ := (i+1)/2 - degreeBits D - 3

theorem degreeBits_le_shift : degreeBits D ≤ D.ϱ - 2 :=
  Nat.clog_le_of_le_pow (New.a32_degree_shift D.E D.ϱ
    D.nat_le_of_hasLogBound D.nat_le_of_hasLogBound)


theorem twoRankBits_gain {i : ℕ} (hi : D.k ≤ i) :
    (i-8)/4 + 2 ≤ twoRankBits D i := by
  have hd := degreeBits_le_shift D
  have hk : 8*D.ϱ+16 ≤ D.k := D.nat_le_of_hasLogBound
  dsimp [twoRankBits]
  omega

def bestIntervalPrice : ℝ := min (6/(2:ℝ)^rankBits D)
  (min (3/(16*(2:ℝ)^D.ϱ)) (min (6/(2:ℝ)^((D.k+1)/2-D.ϱ-1)) (6/(2:ℝ)^twoRankBits D D.k)))

def bestSpherePrice (i : ℕ) : ℝ := min (3/(4*(2:ℝ)^((i-8)/4))) (3/(2*(2:ℝ)^twoRankBits D i))

theorem combined_interval :
    |∑ i ∈ Ico D.k D.r, (log (mass D.E (i + 1)) - log (mass D.E i) -
      D.f * ((i + 1 / 2) * log D.rootDisc + log i.factorial - (i + 1) * log (2 * π)))| ≤
      bestIntervalPrice D := by
  refine le_min (rank_optimized_mass D) (le_min ?_ (le_min ?_ ?_))
  · exact New.a32_mass_interval_original_degree_le D.E D.k D.r D.ϱ
      D.nat_le_of_hasLogBound D.nat_le_of_hasLogBound D.nat_le_of_hasLogBound
  · exact New.a32_mass_interval_degree_exponential_le D.E D.k D.r D.ϱ
      D.nat_le_of_hasLogBound D.nat_le_of_hasLogBound D.nat_le_of_hasLogBound
  · apply New.a32_mass_interval_rank_exponential_le D.E D.k D.r (degreeBits D)
    · exact Nat.le_pow_clog (by decide) _
    · have := degreeBits_le_shift D
      have hk : 4*D.ϱ+12 ≤ D.k := D.nat_le_of_hasLogBound
      omega

theorem combined_sphere {i : ℕ} (hi : D.k ≤ i) :
    |log (∏ v : D.Φ, D.unitSphereMass (i+1) v) - (log (mass D.E i) - log (mass D.E (i+1)))| ≤
      bestSpherePrice D i := by
  refine le_min (rank_optimized_sphere D i hi) ?_
  rw [log_prod_unitSphereMass, ← neg_sub (log (mass D.E (i+1))), neg_sub_neg]
  apply New.a32_mass_error_decoupled_le D.E i (twoRankBits D i) (degreeBits D)
  · have := twoRankBits_gain D hi
    omega
  · exact Nat.le_pow_clog (by decide) _
  · have := degreeBits_le_shift D
    have hk : 4*D.ϱ+12 ≤ D.k := D.nat_le_of_hasLogBound
    dsimp [twoRankBits]
    omega

def twoRankReserve : ℝ := 2 * (↑(D.r-D.k) : ℝ)/2^D.ϱ - bestIntervalPrice D


theorem twoRankReserve_ge : optimalReserve D ≤ twoRankReserve D :=
  sub_le_sub_left (min_le_left _ _) _

theorem combined_interval_with_reserve :
    |∑ i ∈ Ico D.k D.r, (log (mass D.E (i + 1)) - log (mass D.E i) -
      D.f * ((i + 1 / 2) * log D.rootDisc + log i.factorial - (i + 1) * log (2 * π)))| +
      twoRankReserve D ≤ log (1 + D.b⁻¹ ^ 9) - 2 * (D.f * (2 / D.N)) := by
  refine (add_le_add (combined_interval D) le_rfl).trans ?_
  convert D.sum_two_div_two_pow_le_log_sub using 1
  rw [sum_const, Nat.card_Ico, nsmul_eq_mul, twoRankReserve]
  ring

theorem optimal_interval_with_reserve :
    |∑ i ∈ Ico D.k D.r, (log (mass D.E (i + 1)) - log (mass D.E i) -
      D.f * ((i + 1 / 2) * log D.rootDisc + log i.factorial - (i + 1) * log (2 * π)))| +
      optimalReserve D ≤ log (1 + D.b⁻¹ ^ 9) - 2 * (D.f * (2 / D.N)) := by
  exact (add_le_add le_rfl (twoRankReserve_ge D)).trans (combined_interval_with_reserve D)

/-- The actual signed interval sum fits the original budget with a quantified reserve. -/
theorem interval_with_reserve :
    |∑ i ∈ Ico D.k D.r, (log (mass D.E (i + 1)) - log (mass D.E i) -
      D.f * ((i + 1 / 2) * log D.rootDisc + log i.factorial - (i + 1) * log (2 * π)))| +
      intervalReserve D ≤ log (1 + D.b⁻¹ ^ 9) - 2 * (D.f * (2 / D.N)) := by
  exact (add_le_add le_rfl (optimalReserve_ge D)).trans (optimal_interval_with_reserve D)

/-- Drop the positive reserve to provide exactly the original interface. -/
theorem abs_sum_log_mass_ratio_sub_le :
    |∑ i ∈ Ico D.k D.r, (log (mass D.E (i + 1)) - log (mass D.E i) -
      D.f * ((i + 1 / 2) * log D.rootDisc + log i.factorial - (i + 1) * log (2 * π)))| ≤
      log (1 + D.b⁻¹ ^ 9) - 2 * (D.f * (2 / D.N)) :=
  (le_add_of_nonneg_right ((by positivity : 0 ≤ 10 / (2 : ℝ) ^ D.ϱ).trans
    (interval_reserve_lower D))).trans (interval_with_reserve D)

/-- The actual sphere-mass estimate gains a further factor of two for every
four extra ranks above the initial rank. -/
theorem sphere_mass_adaptive {i : ℕ} (hi : D.k ≤ i) :
    |log (∏ v : D.Φ, D.unitSphereMass (i + 1) v) - (log (mass D.E i) - log (mass D.E (i + 1)))| ≤
      3 / (4 * (2 : ℝ) ^ (D.ϱ + (i - D.k) / 4)) := by
  have hk : 4*D.ϱ+8 ≤ D.k := D.nat_le_of_hasLogBound
  have h : D.ϱ + (i-D.k)/4 ≤ (i-8)/4 := by omega
  refine ((combined_sphere D hi).trans (min_le_left _ _)).trans ?_
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) h) (by norm_num))

/-- At the first rank the exact saving against the old pointwise allocation
is five quarters of one dyadic unit. Larger ranks improve the certificate. -/
theorem sphere_mass_with_reserve {i : ℕ} (hi : D.k ≤ i) :
    |log (∏ v : D.Φ, D.unitSphereMass (i + 1) v) - (log (mass D.E i) - log (mass D.E (i + 1)))| +
      5 / (4 * (2 : ℝ) ^ D.ϱ) ≤ 2 / 2 ^ D.ϱ := by
  have h : 3 / (4 * (2 : ℝ) ^ (D.ϱ + (i - D.k) / 4)) ≤ 3 / (4 * (2 : ℝ) ^ D.ϱ) := by
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.le_add_right _ _)) (by norm_num)
  exact (add_le_add ((sphere_mass_adaptive D hi).trans h) le_rfl).trans_eq (by ring)

theorem abs_log_prod_unitSphereMass_sub_le {i : ℕ} (hi : D.k ≤ i) :
    |log (∏ v : D.Φ, D.unitSphereMass (i + 1) v) - (log (mass D.E i) - log (mass D.E (i + 1)))| ≤
      2 / 2 ^ D.ϱ :=
  (le_add_of_nonneg_right (by positivity)).trans (sphere_mass_with_reserve D hi)

end TrackA35.MassPrice
