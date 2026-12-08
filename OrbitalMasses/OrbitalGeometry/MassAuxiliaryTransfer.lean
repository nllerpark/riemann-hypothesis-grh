-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
/-
Adapted material and project-specific additions.
Upstream proof: Levent Alpöge. Readable edition: Copyright 2026 Anthropic, PBC.
Modifications and original contributions: Copyright (c) 2026 Park Junhu.
SPDX-License-Identifier: Apache-2.0
Source details and retained third-party credits: FILE_PROVENANCE_MANIFEST.tsv and ATTRIBUTION.md.
-/
import OrbitalMasses.OrbitalGeometry.MassTwoRank
import OrbitalMasses.OrbitalGeometry.RankAdaptiveMassRatio
import New.Spanning.Unfolding.FrameMass

/-! The A29 tolerance and the mass error have different units. These results
retain the historical mass allowance and improve its independent alternative
under the SAME original dimension and degree constraints. -/
noncomputable section
open Finset Real NumberField
namespace New

theorem a32_degree_shift (E : Type) [Field E] [CMType E] (u : ℕ)
    (hu2 : 2 ≤ u) (hu : 8*Core.numInfPlaces E ≤ 2^u) :
    Module.finrank ℚ E ≤ 2^(u-2) := by
  rw [finrank_eq_two_mul_card_infinitePlace]
  have hp : 2^u = 4*2^(u-2) := by
    conv_lhs => rw [show u = (u-2)+2 by omega]
    rw [pow_add]
    ring
  rw [hp] at hu
  omega

theorem a32_mass_interval_degree_exponential_le
    (E : Type) [Field E] [CMType E] [WeilData E] (k r u : ℕ)
    (hu2 : 2 ≤ u) (hu : 8*Core.numInfPlaces E ≤ 2^u) (hk : 4*u+12 ≤ k) :
    |∑ i ∈ Ico k r,
      (log (mass E (i+1))-log (mass E i)-Core.numInfPlaces E *
        ((i+1/2)*log (rootDiscr E)+log i.factorial-(i+1)*log (2*π)))| ≤
      6/(2:ℝ)^((k+1)/2-u-1) := by
  have h := a32_mass_interval_rank_exponential_le E k r (u-2)
    (a32_degree_shift E u hu2 hu) (by omega)
  convert h using 1
  congr 2
  omega

theorem a32_mass_interval_original_degree_le
    (E : Type) [Field E] [CMType E] [WeilData E] (k r u : ℕ)
    (hu2 : 2 ≤ u) (hu : 8*Core.numInfPlaces E ≤ 2^u) (hk : 4*u+12 ≤ k) :
    |∑ i ∈ Ico k r,
      (log (mass E (i+1))-log (mass E i)-Core.numInfPlaces E *
        ((i+1/2)*log (rootDiscr E)+log i.factorial-(i+1)*log (2*π)))| ≤
      3/(16*(2:ℝ)^u) := by
  have h := a32_mass_interval_decoupled_le E k r (u+5) (u-2) (by omega)
    (a32_degree_shift E u hu2 hu) (by omega)
  convert h using 1
  ring

namespace Data
variable {P : Parameters} (D : Data P)

end Data
end New
