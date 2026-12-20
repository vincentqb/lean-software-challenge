import SoftwareChallengeTests.Contract
import SoftwareChallengeTests.Grade

namespace SoftwareChallengeTests

open Lean

structure Outcome where
  name : String
  failure? : Option String
  shown : String
  elapsed : Nat

def timed (name : String) (check : ExceptT String IO String) : IO Outcome := do
  let start ← IO.monoMsNow
  let result ← try check.run catch error => pure (.error s!"stopped on `{error}`")
  let elapsed := (← IO.monoMsNow) - start
  return match result with
    | .ok shown => { name, failure? := none, shown, elapsed }
    | .error failure => { name, failure? := some failure, shown := "", elapsed }

def pool (jobs : Nat) (tasks : Array (IO Outcome)) : IO (Array Outcome) := do
  let next ← IO.mkRef 0
  let done ← IO.mkRef (#[] : Array (Nat × Outcome))
  let worker : IO Unit := do
    repeat
      let index ← next.modifyGet fun index => (index, index + 1)
      let some task := tasks[index]? | break
      let outcome ← task
      done.modify (·.push (index, outcome))
  let workers ← (List.range (min jobs tasks.size)).mapM fun _ => IO.asTask worker (prio := .dedicated)
  for worker in workers do IO.ofExcept worker.get
  return ((← done.get).qsort (·.1 < ·.1)).map (·.2)

def seconds (ms : Nat) : String := s!"{ms / 1000}.{ms % 1000 / 100} s"

def ctorName (kind : InductiveVal) (index : Nat) : String := (kind.ctors[index]?.map (·.getString!)).getD kind.name.toString

def checks (rule claim : InductiveVal) : Array (String × (Context → Check String)) :=
  let quiet := fun (check : Context → Check Unit) (context : Context) => do check context; return ""
  #[("grade", gradeRun), ("template", templateRun), ("coverage", quiet coverageRun),
    ("grade candidates", quiet candidatesRun), ("grade base", quiet baseRun), ("grade sandbox", quiet sandboxRun),
    ("scale", quiet scaleRun)] ++
  fixtures.toArray.map (fun fixture => (s!"rule {ctorName rule fixture.rule.ctorIdx}",
    quiet (fixtureRun · fixture (ctorName rule fixture.rule.ctorIdx)))) ++
  probes.toArray.map fun (probed, probe) => (s!"claim {ctorName claim probed.ctorIdx}", quiet probe)

def slowFirst : List String := ["grade candidates", "coverage", "scale", "template", "grade"]

def report (start : Nat) (outcomes : Array Outcome) : IO UInt32 := do
  for outcome in outcomes do
    IO.println s!"{if outcome.failure?.isSome then "FAILED" else "held  "} {outcome.name}  {seconds outcome.elapsed}"
    unless outcome.shown.isEmpty do IO.println ("  " ++ outcome.shown.replace "\n" "\n  ")
  for outcome in outcomes do
    if let some failure := outcome.failure? then IO.eprintln s!"FAILED {outcome.name}: {failure}"
  let failed := (outcomes.filter (·.failure?.isSome)).size
  IO.println s!"{outcomes.size - failed} of {outcomes.size} checks held in {seconds ((← IO.monoMsNow) - start)}"
  return if failed == 0 then 0 else 1

def mutants : List Mutant := lintMutants ++ gradeMutants

def run (lsc : System.FilePath) (mode : List String) : IO UInt32 := do
  let start ← IO.monoMsNow
  let context : Context := { lsc, root := lsc / ".lake" / "build" / "tests" }
  IO.FS.createDirAll context.root
  let env ← importModules #[{ module := `SoftwareChallenge.Contract }] {}
  let some (.inductInfo rule) := env.find? ``SoftwareChallenge.Rule | throw (.userError "SoftwareChallenge.Rule is missing")
  let some (.inductInfo claim) := env.find? ``SoftwareChallenge.Claim | throw (.userError "SoftwareChallenge.Claim is missing")
  let some (.inductInfo guarantee) := env.find? ``SoftwareChallenge.Guarantee
    | throw (.userError "SoftwareChallenge.Guarantee is missing")
  let checks := checks rule claim
  let trusted := (List.range claim.ctors.length).filter fun index => !probes.any (·.1.ctorIdx == index)
  match mode with
  | [] =>
    let copy := context.root / "lsc"
    freshCopy lsc copy
    let built ← lakeIn copy #["build"]
    unless built.code == 0 do throw (.userError s!"`lake build` in {copy} exited {built.code}:\n{built.output}")
    let runs ← IO.asTask (prio := .dedicated) <| pool 6 (checks.map fun (name, check) =>
      timed name (check { context with lsc := copy }))
    let guards ← [timed s!"library within {lineBudget} lines" (withinBudget lsc *> pure ""),
      timed "no comments" (noComments lsc *> pure ""), timed "no dead code" (noDeadCode *> pure ""),
      timed "one fixture per rule, a rule per guarantee" (onePerRule rule guarantee *> pure "")].mapM id
    IO.println s!"Assumed, trusted with no probe: {", ".intercalate (trusted.map (ctorName claim))}"
    report start ((← IO.ofExcept runs.get) ++ guards.toArray)
  | ["mutants"] =>
    let dirs := mutants.map (·.dir)
    if let some mutant := mutants.find? fun mutant => dirs.count mutant.dir > 1 then
      throw (.userError s!"{mutant.file}: two mutants replace `{mutant.old}` by `{mutant.new}`, so they share one \
        directory. Delete one, then run `lake test -- mutants`")
    for entry in ← context.root.readDir do
      if entry.fileName.startsWith "mutant" && !dirs.contains entry.fileName then IO.FS.removeDirAll entry.path
    let rank := fun (mutant : Mutant) => (slowFirst.findIdx? (· == mutant.check)).getD slowFirst.length
    let order := (mutants.toArray.mapIdx (·, ·)).qsort fun a b => rank a.2 < rank b.2
    let outcomes ← pool 32 (order.map fun (index, mutant) =>
      timed s!"mutant {index} of {mutant.file} breaks {mutant.check}" (mutantRun context checks mutant))
    report start (((order.map (·.1)).zip outcomes).qsort (·.1 < ·.1) |>.map (·.2))
  | _ =>
    IO.eprintln "usage: `lake test` runs every check, and `lake test -- mutants` runs each mutant of the library \
      against the check that must fail on it"
    return 3

end SoftwareChallengeTests

def main (args : List String) : IO UInt32 := do
  SoftwareChallengeTests.run (← IO.currentDir) args
