-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
/-
Park Junhu adapted the construction of proof terms from inherited declarations.
Upstream proof: Levent Alpöge. Readable edition: Copyright 2026 Anthropic, PBC.
Modifications and original contributions: Copyright (c) 2026 Park Junhu.
SPDX-License-Identifier: Apache-2.0
Source details and retained third-party credits: FILE_PROVENANCE_MANIFEST.tsv and ATTRIBUTION.md.
-/
import OrbitalMasses.Determinants.Control
import OrbitalMasses.Determinants.Failure
import OrbitalMasses.Arithmetic.Euler

noncomputable section
namespace TrackA42.Control
open Lean Meta Elab Command

private def consumers : String := include_str "data/euler-control-path.json"

-- Apply the independently proved inequality to every affected type and body.
-- The historical estimates on all other branches keep their original proofs.
run_cmd liftTermElabM do
  let old ← getConstInfo `New.idealZeta_intAdeles_pow_le
  let fresh ← getConstInfo `TrackA42.Euler.oldInterface
  unless old.levelParams == fresh.levelParams && (← isDefEq old.type fresh.type) do
    throwError "Euler interface mismatch"
  let mut names : NameMap Name := {}
  names := names.insert old.name fresh.name
  let ordered : List String ← ofExcept (Json.parse consumers >>= fromJson?)
  for raw in ordered do
    let some n := Syntax.decodeNameLit ("`" ++ raw) | throwError "Invalid consumer {raw}"
    let d ← getConstInfo n
    let replace (e : Expr) := e.replace fun
      | .const c us => (names.find? c).map fun dst => .const dst us
      | _ => none
    let ty := replace d.type
    let some oldBody := d.value? (allowOpaque := true) | throwError "No proof for {n}"
    let body := replace oldBody
    unless ty != d.type || body != oldBody do throwError "Unchanged proof {n}"
    let dst := `TrackA42.Control.Rebuilt ++ n
    match d with
    | .thmInfo i => addDecl (.thmDecl {i with name := dst, type := ty, value := body, all := [dst]})
    | .defnInfo i =>
      unless i.safety == .safe do throwError "Unexpected definition safety at {n}"
      addDecl (.defnDecl {i with name := dst, type := ty, value := body, all := [dst]})
    | _ => throwError "Unexpected declaration kind at {n}"
    names := names.insert n dst

open New TrackA40
open TrackA35.Cumulative.Rebuilt.TrackA34.Repriced.New.Data
attribute [local instance 2000] TrackA35.Cumulative.Rebuilt.TrackA34.Repriced.New.Data.instIsAdmissibleEFilling

end TrackA42.Control
