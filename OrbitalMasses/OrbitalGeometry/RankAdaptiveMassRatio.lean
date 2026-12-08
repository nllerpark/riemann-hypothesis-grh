-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.OrbitalGeometry.RankAdaptiveMassBudget
import OrbitalMasses.OrbitalGeometry.WeightedMassZetaReplacement

/-! Rank-adaptive actual unitary mass ratios. This removes the interval-length
loss from the recovered uniform per-rank bound. Gauss/Siegel identities remain
explicit inherited inputs; the old numerical zeta and old pointwise mass bounds
are not used. -/
noncomputable section
open Finset Real New NumberField

lemma New.a32_rank_adaptive_mass_ratio_sum_le
    (E : Type) [Field E] [CMType E] [WeilData E] (k r u : ℕ)
    (hu : 8 * Core.numInfPlaces E ≤ 2 ^ u) (hk : 4 * u + 12 ≤ k) :
    |∑ i∈Ico k r,
      (log (mass E (i + 1)) - log (mass E i) - Core.numInfPlaces E *
      ((i + 1 / 2) * log (rootDiscr E) + log i.factorial - (i + 1) * log (2 * π)))|
      ≤ 16 / (2 : ℝ) ^ u := by
  apply A32.MassBudget.interval_signed_error_le
  intro i hi
  apply New.a32_abs_log_mass_ratio_sub_le
  · apply hu.trans
    gcongr
    omega
  · have := mem_Ico.mp hi
    omega
