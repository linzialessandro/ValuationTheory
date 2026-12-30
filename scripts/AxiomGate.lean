import Lean

/-!
# Project-wide axiom gate

Run `python3 scripts/check_axioms.py`. That script generates a Lean file importing every
library and Examples module and prepends those imports to this file.
-/

open Lean Elab Command

/-- All source modules of the library and of the examples, relative to the repository root. -/
def axiomGateModules : IO (Array Name) := do
  let mut mods : Array Name := #[]
  let mut paths : Array System.FilePath := #["ValuationTheory.lean", "Examples.lean"]
  for dir in ["ValuationTheory", "Examples"] do
    if ← System.FilePath.isDir dir then
      paths := paths ++ (← System.FilePath.walkDir dir)
  for path in paths do
    if path.extension == some "lean" && (← path.pathExists) then
      let s := (path.toString.dropEnd 5).toString
      mods := mods.push ((s.splitOn "/").foldl (fun n part => Name.mkStr n part) Name.anonymous)
  return mods

run_cmd do
  let env ← getEnv
  let mods ← axiomGateModules
  if mods.isEmpty then
    throwError "Axiom gate: no project modules found"
  let allowed : Array Name := #[Name.mkSimple "propext",
    Name.mkStr2 "Classical" "choice", Name.mkStr2 "Quot" "sound"]
  let mut declCount : Nat := 0
  let mut privateCount : Nat := 0
  let mut failures : Nat := 0
  let mut missing : Nat := 0
  for mod in mods do
    match env.getModuleIdx? mod with
    | none =>
      logError m!"Axiom gate: module {mod} is not imported"
      missing := missing + 1
    | some idx =>
      let data := env.header.moduleData[idx.toNat]!
      for c in data.constants do
        let n := c.name
        declCount := declCount + 1
        if isPrivateName n then
          privateCount := privateCount + 1
        let axs ← liftCoreM <| Lean.collectAxioms n
        let bad := axs.filter fun a => !allowed.contains a
        if !bad.isEmpty then
          failures := failures + 1
          logError m!"Axiom gate: {mod}: {privateToUserName n} depends on {bad.toList}"
  if missing > 0 || failures > 0 then
    throwError m!"Axiom gate failed: {missing} missing modules, {failures} bad declarations"
  logInfo m!"Axiom gate passed: {mods.size} modules, {declCount} declarations"
  logInfo m!"Axiom gate: {privateCount} of these declarations are private"
