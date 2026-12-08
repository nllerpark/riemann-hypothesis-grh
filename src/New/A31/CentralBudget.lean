-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
/-
Adapted material and project-specific additions.
Upstream proof: Levent Alpöge. Readable edition: Copyright 2026 Anthropic, PBC.
Modifications and original contributions: Copyright (c) 2026 Park Junhu.
SPDX-License-Identifier: Apache-2.0
Source details and retained third-party credits: FILE_PROVENANCE_MANIFEST.tsv and ATTRIBUTION.md.
-/
import New.A30.Arithmetic

/-! Pay the actual Green-label defect using only the two one-prime slices.
The finite Green count used below is the arithmetic label count from BadTypes.
Conjugacy reindexing follows the definition of the Bessel trace; no local shell
estimate is supplied to the conditional arithmetic transfer. -/
noncomputable section
open Finset Complex Fintype Matrix
open scoped Classical
namespace New.Data
open Filling
variable {P : Parameters} (D : Data P)
attribute [local instance low] Fintype.ofFinite

/-- Unnormalized off-identity energy of the genuine Bessel conjugacy mean
restricted to one prime. -/
def sliceEnergy (i : Fin 2) : ℝ :=
  ∑ t ∈ (univ.erase (1 : ∀ w : D.filling.chosenPlaces i, GL D.RowIndex (ResField w.val))),
    ‖D.filling.reducedCharMean (Pi.mulSingle i t)‖^2

end New.Data
