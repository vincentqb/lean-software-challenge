import SoftwareChallenge.Plan
import SoftwareChallenge.Problem

namespace SoftwareChallenge

open Lean Meta

def standardAxioms : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]

structure Stated where
  kind : String
  name : Name
  place : String
  statement : String

structure Challenge where
  holes : Array Name
  headlines : Array Name
  witnesses : Array (Name × Array Name)
  tests : Array (Name × Name)
  externs : Array Name
  claims : Array Name
  assuming : Array Name
  assumed : Array (Name × Option Name)
  stated : Array Stated
  problems : Array Problem

def Challenge.targets (challenge : Challenge) : Array Name :=
  challenge.headlines ++ challenge.witnesses.map (·.1)

def problemAt (plan : Plan) (rule : Rule) (name : Name) (what why fix : String) : CoreM Problem := do
  return { rule, place := ← plan.place name, what, why, fix, next := "lake lint" }

def agreesWith (externs : Array Name) (type : Expr) : MetaM (Option Name) :=
  forallTelescope type fun bound body => return match body.eq? with
    | some (_, lhs, rhs) => lhs.getAppFn.constName?.filter fun extern =>
      externs.contains extern && lhs.getAppArgs == bound && !rhs.getUsedConstants.any externs.contains
    | none => none

def claimStatement (claim : Name) : MetaM Expr := do
  return (← getConstInfo claim).type.bindingBody!

def worldOf (plan : Plan) : MetaM (Array Name × Array Name × Array Problem) := do
  let env ← getEnv
  let mut externs := #[]
  let mut claims := #[]
  let mut classes := 0
  let mut problems := #[]
  for module in env.header.moduleNames.filter plan.owns do
    for info in ← writtenIn module do
      let extern := isExtern env info.name
      if info matches .axiomInfo _ then
        problems := problems.push (← problemAt plan .world info.name s!"{info.name} is an axiom"
          "so the challenge assumes what no test checks"
          "State it as a field `… : ∀ x…, f x… = twin x…` of class World, with f an @[extern] opaque, or prove it")
      else if module == plan.world then
        if info matches .opaqueInfo _ && isExternC env info.name then externs := externs.push info.name
        else if let some world := (getStructureInfo? env info.name).filter fun _ =>
            isWorldClass env info.name && classes == 0 then
          classes := classes + 1
          claims := world.fieldNames.map (info.name ++ ·)
        else problems := problems.push (← problemAt plan .world info.name s!"{info.name} in {module} is not an \
          `@[extern \"symbol\"] opaque` or the one `class World : Prop`"
          "so World holds code or assumptions that no test checks"
          s!"Write it as `@[extern \"symbol\"] opaque f : …`, with no body and no other attribute, or as a field of \
          the one `class World : Prop`, or move it out of {module}")
      else if extern then
        problems := problems.push (← problemAt plan .world info.name s!"{info.name} is @[extern] outside {plan.world}"
          "so native code runs that no world claim describes"
          s!"Move it to {plan.world} as `@[extern \"symbol\"] opaque`")
  let described ← claims.mapM fun claim => return (claim, ← agreesWith externs (← claimStatement claim))
  for (claim, extern) in described do
    if extern.isNone then
      problems := problems.push (← problemAt plan .world claim s!"world claim {claim} is not `∀ x…, f x… = twin x…`, with \
        f an @[extern] opaque of World applied to the bound variables and twin Lean code that mentions no @[extern] \
        opaque" "so it does not state what the native code computes as Lean code that the tests compare it with"
        s!"State {claim} as the agreement of one @[extern] opaque with Lean code")
  for extern in externs do
    let count := (described.filter (·.2 == some extern)).size
    unless count == 1 do
      problems := problems.push (← problemAt plan .world extern s!"@[extern] opaque {extern} is described by {count} \
        world claims `∀ x…, {extern} x… = twin x…`" "so no one Lean twin states what its native code computes"
        s!"State exactly one field `… : ∀ x…, {extern} x… = twin x…` in class World")
  return (externs, claims, problems)

def ranges (binder : Expr) : MetaM Bool := do
  let .app (.app (.app (.app (.app (.const ``Membership.mem _) _) _) _) list) _ ← inferType binder | return false
  return (Kernel.whnf (← getEnv) (← getLCtx) list).toOption.any (·.isAppOf ``List.cons)

def testOf (claims : Array Name) (type : Expr) : MetaM (Option Name) :=
  forallTelescope type fun binders body => do
    let pairs := List.range (binders.size / 2)
    unless ← pairs.allM fun index => ranges binders[2 * index + 1]! do return none
    let inputs := pairs.toArray.map (binders[2 * ·]!)
    claims.findM? fun claim => do
      forallTelescope (← claimStatement claim) fun bound statement => do
        unless bound.size == inputs.size do return false
        isDefEq (statement.replaceFVars bound inputs) body

def isOwnNativeAxiom (test : Name) (axiomName : Name) : Bool :=
  match privateToUserName axiomName with
  | .str (.str (.str base "_native") "native_decide") _ => base == test
  | _ => false

def killParts? (env : Environment) : Expr → Option (Array Name × Expr × Expr)
  | .app (.const ``Not _) (.app lambda@(.lam ..) wrong) => some (#[], lambda, wrong)
  | .forallE _ (.const world _) body _ => if isWorldClass env world then
      (killParts? env body).map fun (worlds, parts) => (#[world] ++ worlds, parts) else none
  | _ => none

def needsWitness (holes : NameSet) (headline : Expr) : MetaM Bool :=
  hypothesesOf headline fun binders =>
    binders.anyM fun binder => return (← inferType binder).getUsedConstants.any holes.contains

def vocabulary : Array Name :=
  #[``Eq, ``Ne, ``Not, ``And, ``Or, ``Iff, ``Exists, ``LE.le, ``LT.lt, ``GE.ge, ``GT.gt, ``Membership.mem]

def unsupported (env : Environment) (aboutHole : Expr → Bool) (sub : Expr) : Option String :=
  match sub, sub.getAppFn.constName?.bind env.find? with
  | .forallE _ type _ _, _ => if aboutHole type then some "a hypothesis about a hole inside its conclusion" else none
  | .letE .., _ => some "a `let` inside its conclusion"
  | _, some info =>
    let inputs := match info with
      | .inductInfo induct => sub.getAppArgs.extract 0 induct.numParams
      | _ => sub.getAppArgs
    if info.type.getForallBody.isProp && !vocabulary.contains info.name && inputs.any aboutHole then
      some s!"{info.name} of a hole inside its conclusion"
    else none
  | _, none => none

def nestsHypothesis (holes : NameSet) (headline : Expr) : MetaM (Option String) :=
  forallTelescopeReducing headline fun _ conclusion => do
    let aboutHole := fun (type : Expr) => type.getUsedConstants.any holes.contains
    let env ← getEnv
    return (conclusion.find? fun sub => (unsupported env aboutHole sub).isSome).bind (unsupported env aboutHole)

def doesIO (env : Environment) (type : Expr) : Bool := Id.run do
  let mut pending := type.getUsedConstants
  let mut seen : NameSet := {}
  while !pending.isEmpty do
    let name := pending.back!
    pending := pending.pop
    if name == ``IO.RealWorld then return true
    if seen.contains name then continue
    seen := seen.insert name
    let some info := env.find? name | continue
    pending := pending ++ info.type.getUsedConstants ++ match info with
      | .defnInfo info => info.value.getUsedConstants
      | .inductInfo info => info.ctors.toArray
      | _ => #[]
  return false

def killFix (headline hole : Name) : String :=
  s!"Add `theorem {headline.getString!}_rejects : kill {headline} ({hole} := …) := …`, with … a wrong implementation \
    that you prove the headline rejects"

def Challenge.read (plan : Plan) : MetaM Challenge := do
  let (externs, claims, worldProblems) ← worldOf plan
  let problem := problemAt plan
  let written ← writtenIn plan.challenge.module
  let holes := (written.filter isHole).map (·.name)
  let holeSet := NameSet.ofArray holes
  let isAboutHoles := fun (info : ConstantInfo) => info.isTheorem && info.type.getUsedConstants.any holeSet.contains
  let aboutHoles := written.filter isAboutHoles
  let shownBy := (← aboutHoles.filterMapM fun info => return (← witnessOf info.type).map (info.name, ·)).groupByKey (·.2)
  let witnesses := aboutHoles.filterMap fun info => (shownBy.get? info.type).map fun shown => (info.name, shown.map (·.1))
  let headlines := (aboutHoles.filter fun info => !shownBy.contains info.type).map (·.name)
  let lambdas := (← headlines.flatMapM fun headline => do
    let info ← getConstInfo headline
    let mentioned := info.type.getUsedConstants.filter holeSet.contains
    mentioned.filterMapM fun hole => return (← killLambda mentioned info hole).map (·, headline, hole)).groupByKey (·.1)
  let mut kills : Array (Name × Array (Name × Name)) := #[]
  let mut tests := #[]
  let mut problems := worldProblems
  for module in (← getEnv).header.moduleNames.filter plan.isAgent do
    problems := problems.push {
      rule := .statement, place := s!"{plan.challenge.file}:1", next := "lake lint"
      what := s!"{plan.challenge.module} imports {module}", why := "so the agent may change the statement it solves"
      fix := s!"Delete the import of {module}, or move {module} out of {plan.solution}" }
  for hole in holes do
    let type := (← getConstInfo hole).type
    if doesIO (← getEnv) type then
      problems := problems.push (← problem .statement hole s!"hole {hole} has type `{← shown type}`, whose values may \
        do IO" "so the program may do what no headline states, such as run other programs"
        s!"State {hole} as a function to data, and do the IO in Main")
  for info in written do
    if isHole info || isAboutHoles info then continue
    if let some (worlds, lambda, _) := (killParts? (← getEnv) info.type).filter fun _ => info.isTheorem then
      let refutes ← ((lambdas.getD lambda #[]).map (·.2)).filterM fun (headline, _) =>
        return worldsOf (← getEnv) (← getConstInfo headline).type == worlds
      if refutes.isEmpty then
        problems := problems.push (← problem .kill info.name s!"{info.name} is not `kill t (h := w)` of a headline t \
          and a hole h it mentions" "so it shows no headline rejecting a wrong implementation"
          s!"State it as `kill t (h := w)`, with t a headline of {plan.challenge.file}")
      else kills := kills.push (info.name, refutes)
    else if info.isTheorem && info.type.getUsedConstants.any externs.contains then
      match ← testOf claims info.type with
      | some claim => tests := tests.push (info.name, claim)
      | none => problems := problems.push (← problem .test info.name s!"{info.name} states an @[extern] opaque but is \
          not `∀ x ∈ l, ∀ y ∈ m, f x y = twin x y`, a world claim's statement over lists that Lean reduces to `a :: …`"
          "so it may not test what the world claim states"
          "State it as the claim's body under one `∀ x ∈ l` per bound variable, each l a list such as `[a, …]` or \
          `List.range 4096`, proved `by native_decide`")
    else if !info.isTheorem && info.value?.any (·.hasSorry) then
      problems := problems.push (← problem .statement info.name s!"{info.name} is only partly `sorry`"
        "so the statement fixes part of the code it asks for" "Make its whole body `sorry`, or move it to an owned module")
    else
      problems := problems.push (← problem .statement info.name s!"{info.name} is not a hole, a headline, a kill, a \
        witness or a test" s!"so {plan.challenge.file} holds code or facts that no check reads"
        s!"Move it to an owned module that {plan.challenge.module} imports")
  let covered := NameSet.ofArray (kills.flatMap (·.2.flatMap fun (headline, hole) => #[headline, hole]))
  for headline in headlines do
    unless covered.contains headline do
      let hole := (holes.filter (← getConstInfo headline).type.getUsedConstants.contains)[0]!
      problems := problems.push (← problem .kill headline s!"headline {headline} has no kill"
        "so nothing shows that it rejects a wrong implementation" (killFix headline hole))
  for hole in holes do
    unless covered.contains hole do
      let fix ← match ← headlines.findM? fun h => return (← getConstInfo h).type.getUsedConstants.contains hole with
        | some headline => pure (killFix headline hole)
        | none => pure s!"State a headline about {hole}, with a kill that replaces it"
      problems := problems.push (← problem .kill hole s!"no kill replaces hole {hole}"
        "so nothing shows that the headlines reject a wrong implementation of it" fix)
  let env ← getEnv
  for (refuted, _) in kills do
    if let some extra := (← collectAxioms refuted).find? fun a => !standardAxioms.contains a then
      problems := problems.push (← problem .kill refuted s!"kill {refuted} uses {extra}"
        "so nothing proves that its headline rejects the wrong implementation"
        "Prove it from the standard axioms alone")
    let some (_, _, wrong) := killParts? env (← getConstInfo refuted).type | continue
    if let some used := wrong.getUsedConstants.find? fun c => c == ``Classical.choice || isNoncomputable env c &&
        ((Compiler.CSimp.ext.getState env).map.find? c).all (isNoncomputable env ·.toDeclName) then
      problems := problems.push (← problem .kill refuted s!"kill {refuted} replaces a hole by code that uses {used}, \
        which Lean does not compile" "so it shows no program that the headline rejects"
        "Replace it by code that Lean compiles, or restate the headline so that such code breaks it")
  for headline in headlines do
    let type := (← getConstInfo headline).type
    if let some what ← nestsHypothesis holeSet type then
      problems := problems.push (← problem .witness headline s!"headline {headline} states {what}"
        "so no witness shows that its hypotheses about holes can hold"
        "State each hypothesis about a hole as `(h : …)` before the colon, in a headline of its own if need be, and \
        the conclusion with = ≠ ¬ ∧ ∨ ↔ ∃ ≤ < ≥ > ∈ and inductive predicates that take a hole only as an index")
    if (← needsWitness holeSet type) && !witnesses.any (·.2.contains headline) then
      problems := problems.push (← problem .witness headline s!"headline {headline} has no witness"
        "so nothing shows that its hypotheses about a hole can hold"
        s!"Add `theorem {headline.getString!}_applies : witness {headline} := by sorry`")
  for (test, _) in tests do
    if let some extra := (← collectAxioms test).find? fun a => !standardAxioms.contains a && !isOwnNativeAxiom test a then
      problems := problems.push (← problem .test test s!"test {test} uses {extra}"
        "so it may hold without running the native code" "Prove it `by native_decide` alone")
  for claim in claims do
    unless tests.any (·.2 == claim) do
      problems := problems.push (← problem .test claim s!"world claim {claim} has no test"
        "so nothing checks that the native code satisfies it"
        s!"Add `theorem … : ∀ x ∈ [a, …], … := by native_decide` to {plan.challenge.file}, over the statement of \
          {claim}")
  let stated ← (holes.map ("hole", ·) ++ headlines.map ("headline", ·) ++ witnesses.map ("witness", ·.1)).mapM
    fun (kind, name) => return { kind, name, place := ← plan.place name, statement := ← shown (← getConstInfo name).type }
  let classes ← headlines.mapM fun headline => return (headline, worldsOf env (← getConstInfo headline).type)
  for (headline, used) in classes do
    for world in used.filter fun world =>
        moduleOf env world != plan.world && !plan.worlds.any (·.1 == moduleOf env world) do
      problems := problems.push (← problem .world headline s!"headline {headline} assumes {world}, a class of \
        {moduleOf env world}" "so its kills and witnesses take it as given, while no test of World and no grade of a \
        required package checks it" s!"Assume only the class of {plan.world}, or of a World that the Challenge of a \
        required package with `lintDriver := \"software_challenge/lint\"` imports, or move {world} to a module whose \
        last component is not World")
  let assuming := (classes.filter (!·.2.isEmpty)).map (·.1)
  let assumed := (classes.flatMap (·.2)).toList.eraseDups.toArray.flatMap fun world =>
    (((getStructureInfo? env world).map (·.fieldNames)).getD #[]).map fun field =>
      (world ++ field, (plan.worlds.find? (·.1 == moduleOf env world)).map (·.2))
  return { holes, headlines, witnesses, tests, externs, claims, assuming, assumed, stated, problems }

def solverConfig (plan : Plan) (challenge : Challenge) : MetaM Json := do
  return Json.mkObj [("challenge_module", toJson plan.challenge.module), ("solution_module", toJson plan.main),
    ("theorem_names", toJson challenge.targets), ("definition_names", toJson challenge.holes),
    ("permitted_axioms", toJson standardAxioms)]

def readChallenge (plan : Plan) (env : Environment) : IO Challenge := do
  inEnv env do
    let challenge ← Challenge.read plan
    IO.FS.createDirAll plan.stepDir
    IO.FS.writeFile (System.FilePath.mk plan.stepDir / "solver.json") (← solverConfig plan challenge).pretty
    return challenge

end SoftwareChallenge
