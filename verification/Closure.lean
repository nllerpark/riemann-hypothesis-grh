import Lean
import Lean.Util.FoldConsts

open Lean

-- Write the actual kernel predecessors. Module ownership is recorded separately
-- so elaboration imports can be distinguished from mathematical dependencies.
def main (args : List String) : IO Unit := do
  let sysroot :: dest :: inputs := args | throw <| IO.userError "expected PREFIX OUTPUT MODULE..."
  let imports := inputs.takeWhile (· != "--")
  let selected := (inputs.dropWhile (· != "--")).drop 1
  let roots := if selected.isEmpty then
    #[`OrbitalMasses.riemannHypothesis, `OrbitalMasses.generalizedRiemannHypothesis]
    else selected.toArray.map String.toName
  initSearchPath sysroot
  let env ← importModules (imports.toArray.map fun n => {module := n.toName}) {} 0
  let mut todo := roots
  let mut seen : Std.HashSet Name := {}
  for n in todo do seen := seen.insert n
  let modules := env.allImportedModuleNames
  IO.FS.writeFile (dest ++ "/imports.txt") <| (String.intercalate "\n" (modules.toList.map Name.toString) ++ "\n")
  let out ← IO.FS.Handle.mk (dest ++ "/closure.tsv") .write
  let inventory ← IO.FS.Handle.mk (dest ++ "/inventory.tsv") .write
  let sourceMap ← IO.FS.readFile "FILE_PROVENANCE_MANIFEST.tsv"
  let project : Std.HashSet String := ((sourceMap.splitOn "\n").drop 1).foldl
    (fun acc row => acc.insert ((row.splitOn "\t").head!)) ({} : Std.HashSet String)
  let names ← IO.FS.Handle.mk (dest ++ "/project-declarations.tsv") .write
  for i in [:modules.size] do
    let m := modules[i]!
    let owned := env.header.moduleData[i]!.constNames.filter fun n => env.getModuleIdxFor? n == some i
    inventory.putStrLn s!"{m}\t{owned.size}"
    if m == `GRH || project.contains m.toString then
      for n in owned do names.putStrLn s!"{m}\t{n}"
  names.flush
  inventory.flush
  -- Every module of the import closure whose compiled file lies in the build directory of this
  -- tree is a project module. The list is read from the environment, not from the manifest, so
  -- that the audit can compare the two.
  let buildRoot := (← IO.FS.realPath (".lake/build/lib/lean" : System.FilePath)).toString ++ "/"
  let paths ← IO.FS.Handle.mk (dest ++ "/resolved-oleans.tsv") .write
  for m in modules do
    let path := (← IO.FS.realPath (← findOLean m)).toString
    if path.startsWith buildRoot then
      paths.putStrLn s!"{m}\t{path}"
  paths.flush
  let mut pos := 0
  while pos < todo.size do
    let n := todo[pos]!
    pos := pos + 1
    let some ci := env.find? n | throw <| IO.userError s!"missing constant {n}"
    let some idx := env.getModuleIdxFor? n | throw <| IO.userError s!"no defining module for {n}"
    let kind := match ci with
      | .axiomInfo _ => "axiom"
      | _ => if ci.isUnsafe then "unsafe" else "decl"
    let mut used := ci.getUsedConstantsAsSet
    match ci with
    | .inductInfo v => for dep in v.all do used := used.insert dep
    | .recInfo v =>
      for rule in v.rules do used := (used.insert rule.ctor) ++ rule.rhs.getUsedConstantsAsSet
    | _ => pure ()
    let deps := used.toList.mergeSort (fun a b => a.toString < b.toString)
    out.putStrLn <| String.intercalate "\t" ([n.toString, modules[idx]!.toString, kind] ++ deps.map Name.toString)
    for d in deps do
      unless seen.contains d do
        seen := seen.insert d
        todo := todo.push d
  out.flush
  IO.println s!"{pos} reachable constants from {roots.size} selected theorem types and bodies"
