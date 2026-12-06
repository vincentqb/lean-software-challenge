import Lake.Toml.Load
import SoftwareChallenge.Plan
import SoftwareChallenge.Problem

namespace SoftwareChallenge

open Lean Meta

structure Challenge where
  holes : Array Name
  headlines : Array Name
  kills : Array (Name × Name)
  witnesses : Array (Name × Name)
  replaced : Array (Name × Name × Name)
  derived : Array (Name × Name)
  consistent : Array Name
  claims : Array Name
  foreign : Array Name
  owned : Array Name

def standardAxioms : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]

def declaredIn (module : Name) : MetaM (Array ConstantInfo) := do
  let env ← getEnv
  let some index := env.getModuleIdx? module | return #[]
  let found := env.header.moduleData[index.toNat]!.constNames.filterMap env.find?
  let lines ← found.mapM (lineOf ·.name)
  return ((found.zip lines).qsort (·.2 < ·.2)).map (·.1)

def isHole : ConstantInfo → Bool
  | .defnInfo info => info.value.hasSorry
  | _ => false

def impurity (env : Environment) (unsafeParents : Array Name) (info : ConstantInfo) : Option String :=
  if isExtern env info.name then some "@[extern]"
  else if (Compiler.getImplementedBy? env info.name).isSome then some "@[implemented_by]"
  else if info.isUnsafe || unsafeParents.contains (privateToUserName info.name) then some "unsafe"
  else if info matches .opaqueInfo _ && (env.find? (Compiler.mkUnsafeRecName info.name)).any (·.isPartial) then
    some "partial"
  else if (Elab.PartialFixpoint.eqnInfoExt.find? env info.name).any (·.fixpointType.any (· matches .partialFixpoint)) then
    some "partial_fixpoint"
  else none

def impurities (plan : Plan) (modules : Array Name) (judge : ConstantInfo → Option String → MetaM (Option String)) :
    MetaM (Array (String × Name × String)) := do
  let env ← getEnv
  let declared ← modules.flatMapM declaredIn
  let unsafeParents := (declared.filter (·.isUnsafe)).map (privateToUserName ·.name |>.getPrefix)
  declared.filterMapM fun info => do
    unless ← isWritten info.name do return none
    let some reason ← judge info (impurity env unsafeParents info) | return none
    return some (← plan.place info.name, privateToUserName info.name, reason)

def typeOf (name : Name) : MetaM Expr := return (← getConstInfo name).type

def statesResult (type : Expr) : MetaM Bool :=
  forallTelescope type fun arguments result => return arguments.any (result.containsFVar ·.fvarId!) ||
    (← result.getUsedConstants.anyM fun name => return (← typeOf name).getForallBody.isProp)

def needsWitness (holes : Array Name) (headline : Expr) : MetaM Bool :=
  return (← witnessOf headline).any (·.getUsedConstants.any holes.contains)

partial def withoutMData (expr : Expr) : Expr :=
  expr.replace fun
    | .mdata _ inner => some (withoutMData inner)
    | _ => none

partial def existsModels (claims : Array Expr) : List Name → Array (Name × Expr) → MetaM Expr
  | [], bound => return mkAndN (claims.map (replaceBound bound)).toList
  | name :: rest, bound => do
    let type := replaceBound bound (withoutMData (← typeOf name))
    withLocalDeclD (.mkSimple name.getString!) type fun model => do
      mkAppM ``Exists #[← mkLambdaFVars #[model] (← existsModels claims rest (bound.push (name, model)))]
where
  replaceBound (bound : Array (Name × Expr)) (expr : Expr) : Expr :=
    expr.replace fun | .const name _ => (bound.find? (·.1 == name)).map (·.2) | _ => none

def consistency (claims foreign : Array Name) : MetaM Expr := do
  let types ← claims.mapM typeOf
  existsModels types (foreign.filter fun name => types.any (·.getUsedConstants.contains name)).toList #[]

def sameStatement (expected : Expr) (name : Name) : MetaM Bool :=
  return withoutMData (← typeOf name) == withoutMData expected

def Challenge.read (plan : Plan) : MetaM Challenge := do
  let env ← getEnv
  let module := plan.challenge.module
  let written ← (← declaredIn module).filterM (isWritten ·.name)
  let marked := (links env .kills ++ links env .witness).map (·.1)
  let modules := env.header.moduleNames.filter plan.owns
  let owned ← modules.flatMapM declaredIn
  let claims := (owned.filter (·.isAxiom)).map (·.name)
  let foreign := (owned.filter (isExtern env ·.name)).map (·.name)
  let theorems := (written.filter fun info => info.isTheorem && !marked.contains info.name).map (·.name)
  let expected ← consistency claims foreign
  let consistent ← theorems.filterM (sameStatement expected)
  let holes := (written.filter isHole).map (·.name)
  return { holes, headlines := theorems.filter (!consistent.contains ·), kills := links env .kills
           witnesses := links env .witness, replaced := replacements env, consistent, claims, foreign, owned := modules
           derived := written.filterMap fun info => (info.value?.bind (·.getUsedConstants.find? holes.contains)).map (info.name, ·) }

def Challenge.targets (challenge : Challenge) : Array Name :=
  challenge.headlines ++ challenge.kills.map (·.1) ++ challenge.witnesses.map (·.1) ++ challenge.consistent

def killFix (holes : Array Name) (headline : Name) : MetaM String := do
  let replaced := holes.filter (← typeOf headline).getUsedConstants.contains
  return s!"Add `theorem {headline.getString!}_rejects : kill {headline}\
    {String.join (replaced.map (s!" ({·} := …)")).toList} := by sorry`, with each … a closed term the headline rejects"

def nestsHypothesis (holes : Array Name) (headline : Expr) : MetaM Bool :=
  forallTelescopeReducing headline fun binders conclusion => do
    let aboutHole := fun (type : Expr) => type.getUsedConstants.any holes.contains
    let typed ← binders.anyM fun binder => return aboutHole (← inferType binder) && !(← isProp (← inferType binder))
    return typed || (conclusion.find? fun | .forallE _ type _ _ => aboutHole type | _ => false).isSome

def statementProblems (plan : Plan) (challenge : Challenge) : MetaM (Array Problem) := do
  let problem := fun (rule : Rule) (name : Name) (what why fix : String) => do
    return { rule, place := ← plan.place name, what, why, fix, next := "lake build" : Problem }
  let mut problems := #[]
  let env ← getEnv
  let native := fun (info : ConstantInfo) (reason : Option String) => do
    unless info matches .opaqueInfo _ do return reason
    if reason.isNone then return some "an opaque without @[extern]"
    unless isExtern env info.name do return reason
    if ← statesResult info.type then return some "an @[extern] opaque whose result type states a proposition or \
      depends on an argument"
    return none
  for (place, name, reason) in ← impurities plan challenge.owned native do
    problems := problems.push
      { rule := .native, place, what := s!"{name} is {reason}", next := "lake build"
        why := "so the program may run other code than the proofs and axioms describe"
        fix := "Define it in plain Lean, or as an `@[extern \"symbol\"] opaque` whose result type mentions no proposition \
          and no argument, with axioms that say what the native code computes" }
  for headline in challenge.headlines do
    unless challenge.kills.any (·.2 == headline) do
      let fix ← if (← typeOf headline).getUsedConstants.any challenge.holes.contains then
          killFix challenge.holes headline
        else pure s!"State {headline} about a hole, since a kill replaces holes, or make it a lemma of an owned module"
      problems := problems.push (← problem .kill headline s!"headline {headline} has no kill"
        "so nothing shows that it rejects a wrong implementation" fix)
  for (name, headline) in challenge.kills do
    unless challenge.headlines.contains headline do
      problems := problems.push (← problem .kill name s!"kill {name} names {headline}, which is not a headline"
        "so it does not show that a headline rejects a wrong implementation" "Name a headline in `kill`")
  for (name, headline, replaced) in challenge.replaced do
    if !challenge.holes.contains replaced then
      problems := problems.push (← problem .kill name s!"kill {name} replaces {replaced}, which is not a hole"
        "so it rejects a change to the owner's code, not a wrong implementation"
        s!"Replace only holes, the `def … := sorry` of {plan.challenge.file}")
    else if !(← typeOf headline).getUsedConstants.contains replaced then
      problems := problems.push (← problem .kill name s!"kill {name} replaces {replaced}, which {headline} does not mention"
        "so that replacement changes nothing in the headline"
        s!"Delete `({replaced} := …)` from {name}, and replace a hole that {headline} mentions")
  for (name, hole) in challenge.derived do
    problems := problems.push (← problem .kill name s!"{name} is defined with hole {hole}"
      s!"so a kill that replaces {hole} leaves it inside {name}"
      s!"Make {name} a hole of its own, `def … := sorry`, or write {hole} in the headlines in place of {name}")
  for hole in challenge.holes do
    unless challenge.replaced.any (·.2.2 == hole) do
      let fix ← match ← challenge.headlines.findM? fun headline => return (← typeOf headline).getUsedConstants.contains hole with
        | some headline => killFix #[hole] headline
        | none => pure s!"State a headline about {hole}, with a kill that replaces it"
      problems := problems.push (← problem .kill hole s!"no kill replaces hole {hole}"
        "so nothing shows that the headlines reject a wrong implementation of it" fix)
  for headline in challenge.headlines do
    if ← nestsHypothesis challenge.holes (← typeOf headline) then
      problems := problems.push (← problem .witness headline s!"headline {headline} states a hypothesis about a hole \
        inside its conclusion or the type of a binder" "so no witness shows that it can hold"
        "State each such hypothesis as `(h : …)` before the colon, over binders whose types mention no hole, in a \
        headline of its own if it is part of the conclusion")
    if (← needsWitness challenge.holes (← typeOf headline)) && !challenge.witnesses.any (·.2 == headline) then
      problems := problems.push (← problem .witness headline s!"headline {headline} has no witness"
        "so nothing shows that its hypotheses about a hole can hold"
        s!"Add `theorem {headline.getString!}_applies : witness {headline} := by sorry`")
  for (name, headline) in challenge.witnesses do
    unless ← needsWitness challenge.holes (← typeOf headline) do
      problems := problems.push (← problem .witness name s!"witness {name} names {headline}, which is not a headline \
        with a hypothesis about a hole" "so it shows nothing, and escapes the kill a headline needs"
        s!"Name in `witness` the headline whose hypotheses {name} meets, or state {name} as a headline")
  if !challenge.claims.isEmpty && challenge.consistent.isEmpty then
    let expected ← consistency challenge.claims challenge.foreign
    problems := problems.push (← problem .consistent challenge.claims[0]! s!"no theorem of {plan.challenge.module} \
      states `{← shown expected}`" "so nothing shows that the world claims can hold together"
      s!"State `theorem world_consistent : {← shown expected} := by sorry` in {plan.challenge.file}")
  return problems

def readAccount (file : System.FilePath) : IO (FileMap × Lake.Toml.Table) := do
  let text ← if ← file.pathExists then IO.FS.readFile file else pure ""
  match ← (Lake.Toml.loadToml (Parser.mkInputContext text file.toString)).toBaseIO with
  | .ok table => return (FileMap.ofString text, table)
  | .error log => throw (.userError ("\n".intercalate (← log.toList.mapM (·.toString))))

def listed (account : FileMap × Lake.Toml.Table) (part key : Name) : Array (Name × Nat) :=
  let named := fun | Lake.Toml.Value.table' _ entry => entry.find? `lean | other => some other
  match (account.2.find? part).bind fun | .table' _ inner => inner.find? key | _ => none with
  | some (.array _ values) => values.filterMap fun value => match named value with
    | some (.string ref name) => some (name.toName, (account.1.toPosition (ref.getPos?.getD 0)).line)
    | _ => none
  | _ => #[]

def formalizationProblems (plan : Plan) (challenge : Challenge) : MetaM (Array Problem) := do
  let account ← readAccount (System.FilePath.mk plan.packageDir / "formalization.toml")
  let check := fun (part key : Name) (noun : String) (expected : Array Name) (entry : Name → String) => do
    let listed := listed account part key
    let problem := fun place what why fix => { rule := .formalization, place, what, why, fix, next := "lake build" : Problem }
    let missing ← (expected.filter fun name => !listed.any (·.1 == name)).mapM fun name => do
      return problem (← plan.place name) s!"{part}.{key} in formalization.toml does not list {name}, one of the {noun}"
        "so the account that reviewers audit leaves it out" (entry name)
    return missing ++ (listed.filter (!expected.contains ·.1)).map fun (name, line) =>
      problem s!"formalization.toml:{line}" s!"{part}.{key} lists {name}, which is not one of the {noun}"
        "so its account describes something that Lean does not check" s!"Remove {name} from {part}.{key}"
  return (← check `alignment `statements "targets of the challenge" (challenge.holes ++ challenge.targets)
      (s!"Add to formalization.toml a `[[alignment.statements]]` table with `lean = \"{·}\"`, its source, module, \
        status and note")) ++
    (← check `status `axioms "world claims" challenge.claims (s!"Add \"{·}\" to `axioms` in `[status]` of formalization.toml"))

def comparatorConfig (plan : Plan) (challenge : Challenge) : MetaM Json := do
  let targets ← challenge.targets.mapM fun name => return (name, ← lineOf name)
  return Json.mkObj [("challenge_module", toJson plan.challenge.module), ("solution_module", toJson plan.solution),
    ("theorem_names", toJson ((targets.qsort (·.2 < ·.2)).map (·.1))), ("definition_names", toJson challenge.holes),
    ("permitted_axioms", toJson (standardAxioms ++ challenge.claims))]

def statementStep (plan : Plan) : IO UInt32 := do
  inEnv (← importEnv plan.challenge.module) do
    let challenge ← Challenge.read plan
    let problems := (← statementProblems plan challenge) ++ (← formalizationProblems plan challenge)
    for problem in problems do IO.println problem.render
    unless problems.isEmpty do return 1
    IO.FS.writeFile (System.FilePath.mk plan.packageDir / "comparator.json") (← comparatorConfig plan challenge).pretty
    return 0

end SoftwareChallenge
