import SoftwareChallenge.Source

namespace SoftwareChallenge

open Lean Meta

def listing (title : String) (problems : Array Problem) : Array String :=
  if problems.isEmpty then #[] else #[s!"{title}: {problems.size}"] ++ problems.map ("  " ++ ·.render)

def readTested (plan : Plan) : IO Challenge := do
  let tested ← Program.load plan.challenge.module
  let challenge ← readChallenge plan tested.env
  let swaps := tested.declared.filterMap swapOf
  let problems ← inEnv tested.env <| challenge.tests.flatMapM fun (test, _) => do
    tested.reachedProblems plan challenge .test s!"test {privateToUserName test}"
      (tested.walk swaps (← getConstInfo test).type.getUsedConstants)
  return { challenge with problems := challenge.problems ++ problems }

def statementStep (plan : Plan) : IO UInt32 := do
  let challenge ← readTested plan
  IO.println ("\n".intercalate (listing "Errors" challenge.problems).toList)
  return if challenge.problems.isEmpty then 0 else 1

def standing (plan : Plan) (env : Environment) (stated : Stated) : MetaM (Option Problem) := do
  let problem := fun (what why fix : String) =>
    some { rule := .pending, place := stated.place, what, why, fix, next := "lake lint" : Problem }
  let name := stated.name
  let some info := env.find? name | return (problem s!"{stated.kind} {name} is not declared in a module that \
    {plan.main} imports" "so nothing is proved or computed for it yet"
    s!"Declare {name} : `{stated.statement}` in {plan.agentFiles} that it imports")
  if isHole info then
    return problem s!"hole {name} is not implemented yet" "so there is no code to run or prove"
      s!"Define {name} : `{stated.statement}` in {plan.agentFiles} that it imports"
  if (← collectAxioms name).contains ``sorryAx then
    return problem s!"{stated.kind} {name} uses sorry" "so it is not proved or computed yet"
      "Replace each sorry it relies on with a proof or a definition"
  return none

def lintStep (plan : Plan) : IO UInt32 := do
  let challenge ← readTested plan
  let program ← Program.load plan.main
  let (runs, standings) ← inEnv program.env do
    return (← program.problems plan challenge, ← challenge.stated.mapM (standing plan program.env))
  let errors := challenge.problems ++ runs ++ (← mainProblems plan program) ++ (← builtProblems plan)
  let pending := standings.filterMap id
  let proved := fun (kind plural : String) =>
    let counted := (challenge.stated.zip standings).filter (·.1.kind == kind)
    s!"{(counted.filter (·.2.isNone)).size} of {counted.size} {plural}"
  let assumed := challenge.assumed.map fun
    | (claim, some package) => s!"{claim}, by {package}'s grade"
    | (claim, none) =>
      s!"{claim}, tested by {", ".intercalate ((challenge.tests.filter (·.2 == claim)).map (toString ·.1)).toList}"
  IO.println ("\n".intercalate (listing "Errors" errors ++ listing "Pending" pending ++
    #[s!"Done: {proved "hole" "holes"}, {proved "headline" "headlines"}, {proved "witness" "witnesses"}"] ++
    (if challenge.assuming.isEmpty then #[] else #[s!"Assumed by \
      {", ".intercalate (challenge.assuming.map toString).toList}: {"; ".intercalate assumed.toList}"])).toList)
  return if !errors.isEmpty then 1 else if !pending.isEmpty then 2 else 0

end SoftwareChallenge
