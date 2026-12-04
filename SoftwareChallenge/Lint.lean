import SoftwareChallenge.Statement

namespace SoftwareChallenge

open Lean Meta

def compiled (env : Environment) (info : ConstantInfo) : Option Expr :=
  (if info matches .opaqueInfo _ then (env.find? (Compiler.mkUnsafeRecName info.name)).getD info else info).value?
    (allowOpaque := true)

def callees (env : Environment) (info : ConstantInfo) : Array Name :=
  ((compiled env info).map (·.getUsedConstants)).getD #[] ++ (Compiler.getImplementedBy? env info.name).toArray

def reach (plan : Plan) (env : Environment) (roots : Array Name) : NameSet := Id.run do
  let mut pending := roots
  let mut reached : NameSet := {}
  while !pending.isEmpty do
    let name := pending.back!
    pending := pending.pop
    let some info := env.find? name | continue
    if reached.contains name || info.isTheorem || !plan.inPackage env name then continue
    reached := reached.insert name
    pending := pending ++ callees env info
  return reached

def isUnsafeTerm (env : Environment) (name : Name) : CoreM Bool := do
  return (env.find? name).any (· matches .opaqueInfo _) && !(← isWritten name) &&
    (Compiler.getImplementedBy? env name).any fun impl => (env.find? impl).any (·.isUnsafe)

def impurity (env : Environment) (foreign withUnsafeTerm : Array Name) (info : ConstantInfo) : Option String :=
  if isExtern env info.name then if foreign.contains info.name then none else some "@[extern]"
  else if (Compiler.getImplementedBy? env info.name).isSome then some "@[implemented_by]"
  else if info.isUnsafe || withUnsafeTerm.contains (privateToUserName info.name) then some "unsafe"
  else if info matches .opaqueInfo _ && (env.find? (Compiler.mkUnsafeRecName info.name)).any (·.isPartial) then
    some "partial"
  else if (Elab.PartialFixpoint.eqnInfoExt.find? env info.name).any (·.fixpointType.any (· matches .partialFixpoint)) then
    some "partial_fixpoint"
  else none

structure Stated where
  kind : String
  info : ConstantInfo
  statement : String
  place : String
  module : Name

def lintProblem (rule : Rule) (place what why fix : String) : Problem :=
  { rule, place, what, why, fix, next := "lake lint" }

def declaredAs : ConstantInfo → String
  | .thmInfo _ => "theorem"
  | .defnInfo _ => "def"
  | .axiomInfo _ => "axiom"
  | .opaqueInfo _ => "opaque"
  | _ => "constant"

def isImplemented (env : Environment) (hole : Name) : Bool := (env.find? hole).any (!isHole ·)

def standing (plan : Plan) (permitted : Array Name) (stated : Stated) : MetaM (Option Problem) := do
  let name := stated.info.name
  if isHole stated.info && !isImplemented (← getEnv) name then
    return some (lintProblem .pending stated.place s!"hole {name} is not implemented yet"
      "so there is no code to run or prove"
      s!"Define {name} : `{stated.statement}` in an agent module that {plan.solution} imports")
  let some found := (← getEnv).find? name | return some (lintProblem .pending stated.place
    s!"{stated.kind} {name} is not in {plan.solution} or a module it imports" "so the comparator cannot check it"
    s!"Declare {name} : `{stated.statement}` there, as {stated.place} states it")
  let place ← plan.place name
  if declaredAs found != declaredAs stated.info || found.levelParams != stated.info.levelParams ||
      !(← sameStatement stated.info.type name) then
    return some (lintProblem .pending place s!"{stated.kind} {name} is the {declaredAs found} `{← shown found.type}`"
      s!"so it is not the {declaredAs stated.info} `{stated.statement}` of {stated.place}"
      s!"State it exactly as {stated.place} does")
  if stated.info.isAxiom then return none
  let axioms ← collectAxioms name
  if axioms.contains ``sorryAx then
    return some (lintProblem .pending place s!"{stated.kind} {name} uses sorry" "so it is not proved yet"
      "Replace each sorry it relies on with a proof or a definition")
  let allowed := if stated.kind == "consistency theorem" then standardAxioms else permitted
  return (axioms.find? (!allowed.contains ·)).map fun used => lintProblem .axiomUsed place
    s!"{stated.kind} {name} uses the axiom {used}"
    (if permitted.contains used then "so it does not show that the world claims can hold without assuming them"
      else "which comparator.json does not permit, so the comparator rejects it")
    s!"Prove it without {used}, which `#print axioms {name}` traces"

def purity (plan : Plan) (challenge : Challenge) (checked : NameSet) (hole : Name) : MetaM (Array Problem × NameSet) := do
  let env ← getEnv
  let reached := reach plan env #[hole]
  let withUnsafeTerm := (← reached.toArray.filterM (isUnsafeTerm env ·)).map (privateToUserName · |>.getPrefix)
  let impure ← ((reached.toArray.filter (!checked.contains ·)).qsort Name.lt).filterMapM fun name => do
    let some info := env.find? name | return none
    let some reason := impurity env challenge.foreign withUnsafeTerm info | return none
    unless ← isWritten name do return none
    return some (lintProblem .impure (← plan.place name) s!"{name}, which hole {hole} computes through, is {reason}"
      "so the program does not run the Lean definition that the proofs are about"
      s!"Define {name} in plain Lean, without {reason}")
  return (impure, reached.foldl NameSet.insert checked)

def reachedFromMain (plan : Plan) (module : Name) : IO (Environment × NameSet) := do
  let env ← importEnv module
  return (env, reach plan env #[`main])

def unreached (plan : Plan) (implemented : Array Name) (program : Name) : IO (Array Problem) := do
  let (env, reached) ← reachedFromMain plan program
  let place ← inEnv env (plan.place `main)
  let imports := if env.header.moduleNames.contains plan.solution then #[] else #[lintProblem .unreached place
    s!"{program} does not import {plan.solution}" "so its main may run definitions other than the proved ones"
    s!"Import {plan.solution} in {program}, so that Lean refuses any second definition of a hole"]
  return imports ++ (implemented.filter (!reached.contains ·)).map fun hole => lintProblem .unreached place
    s!"the main of {program} does not reach hole {hole}" "so the program does not run the code that is proved"
    s!"Make main compute through {hole}"

def proves (env : Environment) (claim : Name) (proof : Expr) : Bool :=
  proof.getAppFn.isConstOf claim || match env.find? proof.getAppFn.constName with
    | some (.thmInfo aux) => aux.name.isInternalDetail && aux.value.getAppFn.isConstOf claim
    | _ => false

def decides (env : Environment) (claim name : Name) : Bool :=
  ((env.find? name).bind (compiled env)).any fun value =>
    (value.find? fun e => e.isAppOf ``holds && e.getAppArgs[2]?.any (proves env claim)).isSome

def untested (plan : Plan) (claims : Array Stated) : IO (Array Problem × Array String) := do
  let (env, reached) ← match plan.tests with
    | some root => reachedFromMain plan root
    | none => pure (← mkEmptyEnvironment, {})
  let runner := (plan.tests.map toString).getD "the lean_exe that testDriver names"
  let mocked := fun (claim : Stated) => env.contains claim.info.name && moduleOf env claim.info.name != claim.module
  let testsOf := fun (claim : Stated) =>
    if mocked claim then #[] else (reached.toArray.filter (decides env claim.info.name)).qsort Name.lt
  let assumed := claims.map fun claim => match testsOf claim with
    | #[] => s!"{claim.info.name}, untested"
    | tests => s!"{claim.info.name}, tested by {", ".intercalate (tests.map toString).toList}"
  return (claims.filterMap fun claim =>
    if mocked claim then
      some (lintProblem .unreached claim.place s!"the tests' {claim.info.name} is declared in \
        {moduleOf env claim.info.name}, not in {claim.module}" "so the tests do not check the code that the claim is about"
        s!"Import {claim.module} in place of {moduleOf env claim.info.name} in the modules of {runner}")
    else if (testsOf claim).isEmpty then
      some (lintProblem .untested claim.place s!"world claim {claim.info.name} has no test that `lake test` runs"
        "so nothing checks that the native code satisfies it"
        s!"Add `@[tests] def … : IO Unit := SoftwareChallenge.holds ({claim.info.name} …) \"…\"` to a module of \
          {runner}, whose main is `SoftwareChallenge.testsMain`")
    else none, assumed)

def listing (title : String) (problems : Array Problem) : Array String :=
  if problems.isEmpty then #[] else #[s!"{title}: {problems.size}"] ++ problems.map ("  " ++ ·.render)

def lintStep (plan : Plan) : IO UInt32 := do
  let (challenge, stated) ← inEnv (← importEnv plan.challenge.module) do
    let challenge ← Challenge.read plan
    let stated := fun (kind : String) (names : Array Name) => names.mapM fun name => do
      let info ← getConstInfo name
      return { kind, info, statement := ← shown info.type, place := ← plan.place name, module := moduleOf (← getEnv) name : Stated }
    return (challenge, (← stated "headline" challenge.headlines) ++ (← stated "kill" (challenge.kills.map (·.1))) ++
      (← stated "witness" (challenge.witnesses.map (·.1))) ++ (← stated "consistency theorem" challenge.consistent) ++
      (← stated "hole" challenge.holes) ++ (← stated "world claim" challenge.claims))
  let (standings, impure, implemented) ← inEnv (← importEnv plan.solution) do
    let implemented := challenge.holes.filter (isImplemented (← getEnv))
    let (impure, _) ← implemented.foldlM (init := (#[], {})) fun (impure, checked) hole => do
      let (found, checked) ← purity plan challenge checked hole
      return (impure ++ found, checked)
    return (← stated.mapM (standing plan (standardAxioms ++ challenge.claims)), impure, implemented)
  let (untestedClaims, assumed) ← untested plan (stated.filter (·.kind == "world claim"))
  let problems := standings.filterMap id ++ impure ++ (← plan.programs.flatMapM (unreached plan implemented)) ++
    untestedClaims
  let errors := problems.filter (·.rule != .pending)
  let pending := problems.filter (·.rule == .pending)
  let proved := [("headline", "headlines"), ("kill", "kills"), ("witness", "witnesses"),
    ("consistency theorem", "consistency theorems")].filterMap fun (kind, plural) =>
    let counted := (stated.zip standings).filter (·.1.kind == kind)
    if counted.isEmpty then none else some s!"{(counted.filter (·.2.isNone)).size} of {counted.size} {plural}"
  IO.println ("\n".intercalate (listing "Errors" errors ++ listing "Pending" pending ++
    #["Proved: " ++ ", ".intercalate proved] ++ (if assumed.isEmpty then #[] else #["Assumed: " ++ "; ".intercalate assumed.toList])).toList)
  return if !errors.isEmpty then 1 else if !pending.isEmpty then 2 else 0

end SoftwareChallenge
