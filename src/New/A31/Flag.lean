-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
/-
Adapted material and project-specific additions.
Upstream proof: Levent Alpöge. Readable edition: Copyright 2026 Anthropic, PBC.
Modifications and original contributions: Copyright (c) 2026 Park Junhu.
SPDX-License-Identifier: Apache-2.0
Source details and retained third-party credits: FILE_PROVENANCE_MANIFEST.tsv and ATTRIBUTION.md.
-/
import New.A30.Arithmetic
import New.A30.ConductorCut
import New.Main

/-! The finite union over minor orders costs the actual rank, independently
of the factor used to price each failed determinant. -/
noncomputable section
namespace New.Filling
open Matrix Complex Module InnerProductSpace EuclideanSpace Finset Fintype
open scoped Classical
attribute [local instance low] Fintype.ofFinite
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : Filling E 𝔰}

variable [S.IsAdmissible] [WeilData E]

end New.Filling

namespace New.Data
open Finset Fintype Module Filling
open scoped Classical
variable {P : Parameters} (D : Data P)

end New.Data
