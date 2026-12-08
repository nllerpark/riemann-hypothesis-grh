-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
/-
Adapted material and project-specific additions.
Upstream proof: Levent Alpöge. Readable edition: Copyright 2026 Anthropic, PBC.
Modifications and original contributions: Copyright (c) 2026 Park Junhu.
SPDX-License-Identifier: Apache-2.0
Source details and retained third-party credits: FILE_PROVENANCE_MANIFEST.tsv and ATTRIBUTION.md.
-/
import New.A30.JointMinors
import New.Reduction.LogarithmicSupply

/-! An estimate off a common vanishing minor of low meet norm, on the actual
unprojected Poincaré coefficients. Both residue primes enter the test. -/

noncomputable section
namespace New.Filling
open Finset Fintype Matrix InnerProductSpace
open scoped Classical
attribute [local instance low] Fintype.ofFinite
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : Filling E 𝔰}
variable [WeilData E] [S.IsAdmissible]

end New.Filling

namespace New.Data
open Finset Fintype Module Filling
open scoped Classical
variable {P : Parameters} (D : Data P)

def residueWeight (s : D.filling.ResidueGL) : ℝ :=
  hilbertSchmidtNorm (D.scaledPoincare.adjoint ∘ₗ D.levelRepresentation s ∘ₗ D.scaledPoincare)^2


end New.Data
