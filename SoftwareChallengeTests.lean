module

import SoftwareChallengeTests.Attacks
import SoftwareChallengeTests.Messages
import SoftwareChallengeTests.Programs
import SoftwareChallengeTests.Proofs
import SoftwareChallengeTests.Source

namespace SoftwareChallengeTests

def runAll (words : List String) (checks : Array (String × Check Unit)) : IO UInt32 := do
  let running ← (checks.filter fun (name, _) => words.all (name.contains ·)).mapM fun (name, check) => IO.asTask do
    match ← try check.run catch error => pure (.error s!"stopped on `{error}`") with
    | .ok _ => IO.println s!"held {name}"; return true
    | .error failure => IO.println s!"FAILED {name}: {failure}"; return false
  let held ← running.mapM fun task => IO.ofExcept task.get
  IO.println s!"{held.count true} of {held.size} checks held"
  return if held.contains false || held.isEmpty then 1 else 0

def checks : Array (String × (Context → Check Unit)) :=
  (fixtures.toArray.map fun fixture => (s!"message {fixture.name}", fixture.run)) ++
  #[("contract", contractRun), ("coverage", coverageRun), ("plain", plainRun), ("grade", gradeRun)] ++
  (programs.toArray.flatMap fun program => #[(s!"program {program.name}", program.run []),
    (s!"program {program.name} over other code", program.run program.otherCode)]) ++
  attacks.toArray.map fun attack => (attack.title, attack.run)

def run (lsc : System.FilePath) (mode : List String) : IO UInt32 := do
  let root := lsc / ".lake" / "build" / "tests"
  if ← root.pathExists then IO.FS.removeDirAll root
  let context : Context := { lsc := root / "lsc", root }
  copyTree lsc context.lsc
  let built ← lakeIn context.lsc library
  unless built.code == 0 do throw (.userError s!"`lake build` in {context.lsc} exited {built.code}:\n{built.output}")
  let unchanged := fun words => runAll words (#[("source", sourceRun lsc), ("imports", importsRun context),
    ("attributes", attributesRun context)] ++ checks.map fun (name, check) => (name, check context))
  let "mutants" :: words := mode | unchanged mode
  unless (← unchanged []) == 0 do return 1
  runAll words ((← mutants lsc).toArray.map fun mutant =>
    (s!"mutant {mutant.file}:{mutant.line} `{mutant.new.trimAscii}`", mutant.run context checks))

end SoftwareChallengeTests

public def main (args : List String) : IO UInt32 := do
  SoftwareChallengeTests.run (← IO.currentDir) args
