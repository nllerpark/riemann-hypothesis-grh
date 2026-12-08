-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
/-
Adapted material and project-specific additions.
Upstream proof: Levent Alpöge. Readable edition: Copyright 2026 Anthropic, PBC.
Modifications and original contributions: Copyright (c) 2026 Park Junhu.
SPDX-License-Identifier: Apache-2.0
Source details and retained third-party credits: FILE_PROVENANCE_MANIFEST.tsv and ATTRIBUTION.md.
-/
import OrbitalMasses.Arithmetic.WeightedQuarterEuler
import OrbitalMasses.Arithmetic.SharpEuler
import Mathlib.Analysis.Real.Pi.Bounds

/- The finite-index contraction is the A32 proof. The final logarithmic comparison is sharper. -/
noncomputable section
open NumberField Complex Finset Ideal Module Set Real ENNReal AddSubgroup Nat Function
namespace TrackA42.Euler
open New
variable {E : Type} [Field E] [NumberField E]


/-- The sharp degree-uniform Euler coefficient also pays the rational interface. -/
lemma uniform (u : ℕ) {v n : ℕ} (h_le : n * Module.finrank ℚ E ≤ 2 ^ v) :
    idealZeta (Ô E) (u + v + 4) ^ n ≤ ENNReal.ofReal (1 + (14/89:ℝ)*2⁻¹ ^ u) := by
  refine (TrackA42.SharpEuler.uniform E u h_le).trans (ENNReal.ofReal_le_ofReal ?_)
  gcongr
  have hpi := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d2.le 4
  norm_num at hpi
  linarith only [hpi]

/-- This allows the sharper estimate to discharge the original interface at unchanged degree. -/
theorem oldInterface {E : Type} [Field E] [NumberField E] (u : ℕ) {v n : ℕ}
    (h : n * Module.finrank ℚ E ≤ 2^v) :
    idealZeta (Ô E) (u+v+4)^n ≤ ENNReal.ofReal (1+(2:ℝ)⁻¹^u) := by
  refine (uniform u h).trans (ENNReal.ofReal_le_ofReal ?_)
  have : 0 ≤ (2:ℝ)⁻¹^u := by positivity
  linarith only [this]
end TrackA42.Euler
