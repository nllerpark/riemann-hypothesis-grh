import Lean
import Lean.Util.FoldConsts

open Lean

private def loadTree (moduleName : Name) (oleans : System.FilePath) (base : SearchPath) : IO Environment := do
  searchPathRef.set (oleans :: base)
  importModules #[{module := moduleName}] {} 0

private def localModule (env : Environment) (n : Name) : Bool := Id.run do
  let some i := env.getModuleIdxFor? n | return false
  let m := env.allImportedModuleNames[i]!
  return [`Main, `Statements, `GRH, `New, `Lib, `Portfolio, `UnifiedHodgeheg, `OrbitalMasses].any (·.isPrefixOf m)

private def extra (ci : ConstantInfo) : NameSet := Id.run do
  let mut s : NameSet := {}
  match ci with
  | .inductInfo v => for n in v.all ++ v.ctors do s := s.insert n
  | .recInfo v =>
    for n in v.all do s := s.insert n
    for rule in v.rules do s := (s.insert rule.ctor) ++ rule.rhs.getUsedConstantsAsSet
  | _ => pure ()
  return s

private def slice (env : Environment) (roots : Array Name) (dest : System.FilePath) : IO (Array Name) := do
  let out ← IO.FS.Handle.mk dest .write
  let names ← IO.FS.Handle.mk (dest.addExtension "names") .write
  let mut todo := roots
  let mut seen : Std.HashSet Name := {}
  for r in roots do seen := seen.insert r
  let mut locals := #[]
  let mut i := 0
  while i < todo.size do
    let n := todo[i]!
    i := i + 1
    let some ci := env.find? n | throw <| IO.userError s!"missing {n}"
    let isLocal := localModule env n
    names.putStrLn n.toString
    if isLocal then locals := locals.push n
    let edges := [("type", ci.type.getUsedConstantsAsSet), ("body", (ci.value? true).map Expr.getUsedConstantsAsSet |>.getD {}), ("metadata", extra ci)]
    for (k, ds) in edges do
      if isLocal then
        let ps := (ds.toList.filter (localModule env)).map Name.toString |>.mergeSort
        let m := env.allImportedModuleNames[(env.getModuleIdxFor? n).get!]!
        out.putStrLn <| String.intercalate "\t" ([n.toString, m.toString, k] ++ ps)
      for d in ds do
        unless seen.contains d do
          seen := seen.insert d
          todo := todo.push d
  names.flush
  out.flush
  return locals

private def showEq (x y : Expr) := if Expr.equal x y then "equal" else "different"

private def bodyStatus (u v : ConstantInfo) : String :=
  match u.value? true, v.value? true with
  | some oldValue, some newValue => showEq oldValue newValue
  | none, none => "no-value"
  | _, _ => "different"

def main (args : List String) : IO Unit := do
  let [sysroot, oldPath, newPath, dest, targetsFile] := args | throw <| IO.userError "expected PREFIX READABLE_OLEANS RELEASE_OLEANS DIRECTORY CORRESPONDENCE_MODULES_TSV"
  initSearchPath sysroot
  let base ← searchPathRef.get
  let a ← loadTree `Main oldPath base
  let b ← loadTree `GRH newPath base
  let dir : System.FilePath := dest
  let pairs ← IO.FS.Handle.mk (dir / "paired-roots.tsv") .write
  for (before, after) in [(`riemannHypothesis, `OrbitalMasses.riemannHypothesis), (`LFunction_eq_zero_re, `OrbitalMasses.generalizedRiemannHypothesis)] do
    let x := (a.find? before).get!
    let y := (b.find? after).get!
    pairs.putStrLn s!"{before}\t{after}\t{showEq x.type y.type}\t{showEq (x.value? true).get! (y.value? true).get!}"
  pairs.flush
  let cross ← IO.FS.Handle.mk (dir / "correspondence-bodies.tsv") .write
  cross.putStrLn "name\treadable_present\trelease_present\ttype\tbody"
  for line in (← IO.FS.readFile targetsFile).splitOn "\n" do
    if !line.isEmpty then
      let n := ((line.splitOn "\t").head!).toName
      let x := a.find? n
      let y := b.find? n
      let (t, v) := match x, y with
        | some u, some v => (showEq u.type v.type, bodyStatus u v)
        | _, _ => ("uncompared", "uncompared")
      cross.putStrLn s!"{n}\t{x.isSome}\t{y.isSome}\t{t}\t{v}"
  cross.flush
  let xs ← slice a #[`riemannHypothesis, `LFunction_eq_zero_re] (dir / "readable.tsv")
  let ys ← slice b #[`OrbitalMasses.riemannHypothesis, `OrbitalMasses.generalizedRiemannHypothesis] (dir / "release.tsv")
  let right : Std.HashSet Name := Std.HashSet.ofArray ys
  let out ← IO.FS.Handle.mk (dir / "body-diff.tsv") .write
  out.putStrLn "name\ttype\tbody"
  for n in xs do
    if right.contains n then
      let u := (a.find? n).get!
      let v := (b.find? n).get!
      out.putStrLn s!"{n}\t{showEq u.type v.type}\t{bodyStatus u v}"
  out.flush
