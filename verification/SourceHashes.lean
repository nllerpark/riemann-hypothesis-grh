import Lake.Build.Trace

/-- Emit the pinned Lake text hashes of the public source files used by the module audit. -/
def main : IO Unit := do
  let rows := (← IO.FS.readFile "FILE_PROVENANCE_MANIFEST.tsv").splitOn "\n"
  for row in rows.drop 1 do
    if !row.isEmpty then
      let fields := row.splitOn "\t"
      let some m := fields[0]? | throw <| IO.userError "missing module name"
      let some p := fields[1]? | throw <| IO.userError "missing source path"
      IO.println s!"{m}\t{(← Lake.computeTextFileHash ⟨p⟩).hex}"
  IO.println s!"GRH\t{(← Lake.computeTextFileHash "GRH.lean").hex}"
