/-
Park Junhu adapted the construction of proof terms from inherited declarations.
Upstream proof: Levent Alpöge. Readable edition: Copyright 2026 Anthropic, PBC.
Modifications and original contributions: Copyright (c) 2026 Park Junhu.
SPDX-License-Identifier: Apache-2.0
Source details and retained third-party credits: FILE_PROVENANCE_MANIFEST.tsv and ATTRIBUTION.md.
-/
import OrbitalMasses.Determinants.RankBudget
import OrbitalMasses.OrbitalGeometry.MassPrice

/-! Rebuild the arithmetic admissibility record and its actual downstream users with
the sharper pointwise and rank-summed mass estimates. The list follows the dependency
order in the elaborated closed, orbital and quarter-price proofs. -/
namespace TrackA35.Cumulative
open Lean Meta Elab Command

private def manifest : String := include_str "data/mass-replay.json"

private def resolve (s : String) : CoreM Name := do
  let some n := Syntax.decodeNameLit ("`" ++ s) | throwError "Invalid global name {s}"
  return n

run_cmd liftTermElabM do
  let mut replacements : NameMap Name := {}
  for (old,new) in [
      (`TrackA34.Repriced.New.Data.abs_sum_log_mass_ratio_sub_le,`TrackA35.MassPrice.abs_sum_log_mass_ratio_sub_le),
      (`TrackA34.Repriced.New.Data.abs_log_prod_unitSphereMass_sub_le,`TrackA35.MassPrice.abs_log_prod_unitSphereMass_sub_le)] do
    let a ← getConstInfo old
    let b ← getConstInfo new
    unless a.levelParams == b.levelParams && (← isDefEq a.type b.type) do
      throwError "Unequal mass interfaces: {old}, {new}"
    replacements := replacements.insert old new
  let rows : List (String × String) ← ofExcept (Json.parse manifest >>= fromJson?)
  for (a,b) in rows do
    let old ← resolve a
    let fresh ← resolve b
    let d ← getConstInfo old
    let subst (e : Expr) := e.replace fun
      | .const n ls => (replacements.find? n).map fun n' => .const n' ls
      | _ => none
    let ty := subst d.type
    let some body := d.value? (allowOpaque := true) | throwError "Missing expression at {old}"
    let val := subst body
    if ty == d.type && val == body then throwError "Unaffected mass consumer {old}"
    match d with
    | .thmInfo i => addDecl (.thmDecl {i with name := fresh, type := ty, value := val, all := [fresh]})
    | .defnInfo i =>
      unless i.safety == .safe do throwError "Unsafe definition {old}"
      addDecl (.defnDecl {i with name := fresh, type := ty, value := val, all := [fresh]})
    | _ => throwError "Unexpected declaration {old}"
    replacements := replacements.insert old fresh

end TrackA35.Cumulative
