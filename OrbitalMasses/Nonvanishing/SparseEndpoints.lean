-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
/-
Park Junhu adapted the construction of proof terms from inherited declarations.
Upstream proof: Levent Alpöge. Readable edition: Copyright 2026 Anthropic, PBC.
Modifications and original contributions: Copyright (c) 2026 Park Junhu.
SPDX-License-Identifier: Apache-2.0
Source details and retained third-party credits: FILE_PROVENANCE_MANIFEST.tsv and ATTRIBUTION.md.
-/
import OrbitalMasses.Determinants.SparseCut
import OrbitalMasses.Determinants.Final2

noncomputable section
namespace TrackA35.Sparse
open Lean Meta Elab Command

/-- Replay only the additional weighted declarations affected by the A34
numerical substitution. Both type and proof are sent to the kernel. -/
private def reprice (old : Name) (additional : NameMap Name) : CoreM Unit := do
  let env ← getEnv
  let src ← getConstInfo old
  let name := `TrackA35.Sparse ++ old
  let subst (expr : Expr) := expr.replace fun
    | .const n us => do
      if let some n' := additional.find? n then return .const n' us
      if n == `New.Data.projectedSource_half_count then
        return .const `TrackA35.Final.Rebuilt.TrackA34.Repriced.New.Data.projectedSource_half_count us
      let n' := `TrackA34.Repriced ++ n
      if env.contains n' then return .const n' us
      none
    | _ => none
  let type := subst src.type
  let some proof := src.value? (allowOpaque := true) | throwError "Missing body: {old}"
  let value := subst proof
  if src.type == type && proof == value then throwError "Unaffected declaration: {old}"
  match src with
  | .thmInfo d => addDecl (.thmDecl {d with name,type,value,all := [name]})
  | .defnInfo d => addDecl (.defnDecl {d with name,type,value,all := [name]})
  | _ => throwError "Unexpected weighted declaration kind: {old}"

run_cmd Lean.Elab.Command.liftCoreM do
  let mut m : NameMap Name := {}
  for n in [
    `New.Data.a32_scaledPoincare_canonical_remainder_eq,
    `New.Data.rootDirectionCost,
    `New.Data.a35_cost_eq_shallow,
    `New.Data.a35_site_histogram_of_cut,
    (Name.num `_private.OrbitalMasses.OrbitalGeometry.RootIncidence 0 ++ `New.Data.site_minor_weight),
    `New.Data.root_mass_from_directions,
    `New.Data.mixed_of_root_direction_budget,
    `New.Data.rawFourth_of_direction_price,
    `New.Data.rawFourth_of_split_histogram,
    `New.Data.a35_raw_fourth_of_cut,
    `New.Data.a35_raw_fourth_of_sparse_cut] do
    reprice n m
    m := m.insert n (`TrackA35.Sparse ++ n)
end TrackA35.Sparse

namespace TrackA35
open New New.Filling Finset Fintype Matrix
open scoped Classical
attribute [local instance low] Fintype.ofFinite
attribute [local instance 2000] TrackA34.Repriced.New.Data.instIsAdmissibleEFilling

/-- The empty fixer supplies precisely the witness required by the arithmetic
histogram. No terminal covered-fixer assertion enters this proof. -/
theorem witnessed_from_orbital {P : Parameters} (D : Data P)
    (prices : @Filling.OrbitalPrices _ _ _ _ _ D.filling (TrackA34.Repriced.New.Data.instIsAdmissibleEFilling D)) :
    (∑ s : D.filling.ResidueGL with D.filling.JointMinorWitness s,
      TrackA34.Repriced.New.Data.residueWeight D s) ≤
      (1+(20000001/10000000:ℝ)/D.b^6+4/D.b^15)*D.filling.mainSecondMoment := by
  let S := D.filling
  let v (w : S.chosenPlaces 0) : S.FrameVector w := ⟨true,1,one_ne_zero⟩
  have h := TrackA35.Orbital.New.Filling.regular_fixer_sixth (S:=S) prices ∅ v
  rw [secondMoment_eq_sum_secondMoment_singleton] at h
  simp only [TrackA34.Repriced.New.Data.residueWeight,
    (TrackA34.Repriced.New.Data.hasAmplitudeBlocks_scaledPoincare D).hilbertSchmidtNorm_sq_eq_secondMoment]
  convert (by simpa [mem_fixer] using h :
    (∑ s : S.ResidueGL with S.JointMinorWitness s, secondMoment (S.amplitudeSum .full .univ) {s}) ≤
    (1+((20000001/10000000:ℝ)*(S.b^6)⁻¹)+4*(S.b^15)⁻¹)*S.mainSecondMoment) using 2
  congr 3

end TrackA35
