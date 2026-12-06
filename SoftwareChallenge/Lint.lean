import SoftwareChallenge.Statement

namespace SoftwareChallenge

open Lean Meta

def reach (plan : Plan) (env : Environment) (roots : Array Name) : NameSet := Id.run do
  let mut pending := roots
  let mut reached : NameSet := {}
  while !pending.isEmpty do
    let name := pending.back!
    pending := pending.pop
    let some info := env.find? name | continue
    if reached.contains name || !plan.inPackage env name then continue
    reached := reached.insert name
    pending := pending ++ (info.value?.map (·.getUsedConstants)).getD #[]
  return reached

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
  if declaredAs found != declaredAs stated.info || !(← sameStatement stated.info.type name) then
    return some (lintProblem .pending place s!"{stated.kind} {name} is the {declaredAs found} `{← shown found.type}`"
      s!"so it is not the {declaredAs stated.info} `{stated.statement}` of {stated.place}"
      s!"State it exactly as {stated.place} does")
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

def purity (plan : Plan) (challenge : Challenge) : MetaM (Array Problem) := do
  let modules := (← getEnv).header.moduleNames.filter fun module => plan.owns module && !challenge.owned.contains module
  let impure := (← impurities plan modules fun _ reason => pure reason).map fun (place, name, reason) => lintProblem .impure place
    s!"{name} is {reason}" "so the code that runs is not the Lean definition that the proofs are about"
    s!"Define {name} in plain Lean, without {reason}{if reason.startsWith "partial" then ", by structural or \
      well-founded recursion, or, in IO, with a `repeat` or `while` loop" else ""}"
  let unproved ← (← modules.flatMapM declaredIn).filterMapM fun info => do
    unless (← isWritten info.name) && !(challenge.holes ++ challenge.targets).contains info.name do return none
    let used ← collectAxioms info.name
    let place ← plan.place info.name
    let name := privateToUserName info.name
    if used.contains ``sorryAx then
      return some (lintProblem .pending place s!"{name} uses sorry" "so the package holds a step that no proof backs"
        "Replace each sorry it relies on with a proof, or delete it")
    return (used.find? (!(standardAxioms ++ challenge.claims).contains ·)).map fun extra => lintProblem .axiomUsed place
      s!"{name} uses the axiom {extra}" "so the package assumes more than its world claims"
      s!"Prove it without {extra}, which `#print axioms {name}` traces"
  return impure ++ unproved

def reachedFromMain (plan : Plan) (challenge : Challenge) (module : Name) : IO (Environment × NameSet × Array Problem) := do
  let env ← importEnv module
  return (env, reach plan env #[`main], ← inEnv env (purity plan challenge))

def unreached (plan : Plan) (challenge : Challenge) (implemented : Array Name) (program : Name) : IO (Array Problem) := do
  let (env, reached, impure) ← reachedFromMain plan challenge program
  let place ← inEnv env (plan.place `main)
  let imports := if env.header.moduleNames.contains plan.solution then #[] else #[lintProblem .unreached place
    s!"{program} does not import {plan.solution}" "so its main may run definitions other than the proved ones"
    s!"Import {plan.solution} in {program}, so that Lean refuses any second definition of a hole"]
  return impure ++ imports ++ (implemented.filter (!reached.contains ·)).map fun hole => lintProblem .unreached place
    s!"the main of {program} does not reach hole {hole}" "so the program does not run the code that is proved"
    s!"Make main compute through {hole}"

def proves (env : Environment) (claim : Name) (proof : Expr) : Bool :=
  proof.getAppFn.isConstOf claim || match env.find? proof.getAppFn.constName with
    | some (.thmInfo lemma) => lemma.value.getAppFn.isConstOf claim
    | _ => false

def decides (env : Environment) (claim name : Name) : Bool :=
  ((env.find? name).bind (·.value?)).any fun value =>
    (value.find? fun e => e.isAppOf ``holds && e.getAppArgs[2]?.any (proves env claim)).isSome

def untested (plan : Plan) (challenge : Challenge) (claims : Array Stated) : IO (Array Problem × Array String) := do
  let (env, reached, impure) ← match plan.tests with
    | some root => reachedFromMain plan challenge root
    | none => pure (← mkEmptyEnvironment, {}, #[])
  let runner := (plan.tests.map toString).getD "the lean_exe that testDriver names"
  let imported := fun (claim : Stated) => env.header.moduleNames.contains claim.module
  let testsOf := fun (claim : Stated) =>
    if imported claim then (reached.toArray.filter (decides env claim.info.name)).qsort Name.lt else #[]
  let assumed := claims.map fun claim => match testsOf claim with
    | #[] => s!"{claim.info.name}, untested"
    | tests => s!"{claim.info.name}, tested by {", ".intercalate (tests.map toString).toList}"
  return (impure ++ claims.filterMap fun claim =>
    if !imported claim then
      some (lintProblem .unreached claim.place s!"the tests do not import {claim.module}"
        s!"so they do not check the code that {claim.info.name} is about"
        s!"Import {claim.module} in the modules of {runner}, in place of any module that declares {claim.info.name}")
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
  let (standings, implemented, unimported, loops) ← inEnv (← importEnv plan.solution) do
    let env ← getEnv
    let implemented := challenge.holes.filter (isImplemented env)
    let looping := (reach plan env implemented).toArray.filter fun name =>
      ((env.find? name).bind (·.value?)).any (·.getUsedConstants.contains ``Lean.Loop)
    let loops ← looping.mapM fun name => do
      return lintProblem .impure (← plan.place name) s!"{privateToUserName name}, which a hole runs, loops with `repeat` \
        or `while`" "so core runs it as a partial loop, which no proof shows ends" s!"Compute {privateToUserName name} \
        by structural or well-founded recursion, or with `for … in` over a list or range"
    return (← stated.mapM (standing plan (standardAxioms ++ challenge.claims)), implemented,
      challenge.owned.filter fun module => module != plan.challenge.module && !env.header.moduleNames.contains module, loops)
  let copies := unimported.map fun module => lintProblem .unreached s!"{plan.fileOf plan.solution}:1"
    s!"{plan.solution} does not import {module}" "so its proofs and programs may use a copy of the owner's declarations"
    s!"Import {module} in {plan.solution}, in place of any module that copies it"
  let (untestedClaims, assumed) ← untested plan challenge (stated.filter (·.kind == "world claim"))
  let problems := (standings.filterMap id ++ copies ++ loops ++ (← plan.programs.flatMapM (unreached plan challenge implemented)) ++
    untestedClaims).foldl (fun kept problem => if kept.any (·.render == problem.render) then kept else kept.push problem) #[]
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
