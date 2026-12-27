module

import SoftwareChallengeTests.Contract
import SoftwareChallengeTests.Grade

namespace SoftwareChallengeTests

def runAll (checks : Array (String × Check Unit)) : IO UInt32 := do
  let running ← checks.mapM fun (name, check) => IO.asTask do
    match ← try check.run catch error => pure (.error s!"stopped on `{error}`") with
    | .ok _ => IO.println s!"held {name}"; return true
    | .error failure => IO.println s!"FAILED {name}: {failure}"; return false
  let held ← running.mapM fun task => IO.ofExcept task.get
  IO.println s!"{held.count true} of {held.size} checks held"
  return if held.contains false then 1 else 0

def checks : Array (String × (Context → Check Unit)) :=
  (fixtures.toArray.map fun fixture => (s!"fixture {fixture.name}", (fixtureRun · fixture))) ++
  #[("template", templateRun), ("plain", plainRun), ("coverage", coverageRun), ("grade", gradeRun)] ++
  attacks.toArray.map fun attack => (attack.title, attack.run)

def run (lsc : System.FilePath) (mode : List String) : IO UInt32 := do
  let context : Context := { lsc, root := lsc / ".lake" / "build" / "tests" }
  if ← context.root.pathExists then IO.FS.removeDirAll context.root
  let unchanged : IO UInt32 := do
    let copy := context.root / "lsc"
    copyTree lsc copy
    let built ← lakeIn copy #["build"]
    unless built.code == 0 do throw (.userError s!"`lake build` in {copy} exited {built.code}:\n{built.output}")
    let context := { context with lsc := copy }
    runAll (#[("source", sourceRun lsc), ("imports", importsRun context)] ++
      checks.map fun (name, check) => (name, check context))
  match mode with
  | [] => unchanged
  | ["mutants"] =>
    unless (← unchanged) == 0 do return 1
    runAll ((← mutants lsc).toArray.map fun mutant =>
      (s!"mutant {mutant.file}:{mutant.line} `{mutant.new.trimAscii}`", mutant.run context checks))
  | _ =>
    IO.eprintln "usage: `lake test` runs every check, and `lake test -- mutants` runs each mutant of the library too, \
      which some check must notice"
    return 1

end SoftwareChallengeTests

public def main (args : List String) : IO UInt32 := do
  SoftwareChallengeTests.run (← IO.currentDir) args
