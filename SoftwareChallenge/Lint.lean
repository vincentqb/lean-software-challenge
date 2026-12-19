import Lean
import SoftwareChallenge
import SoftwareChallenge.Contract

namespace SoftwareChallenge

open Lean Elab Meta

structure Source where
  module : Name
  file : String
  deriving FromJson

structure Plan where
  packageDir : String
  stepDir : String
  challenge : Source
  main : Name
  modules : Array Source
  worlds : Array (Name × Name)
  deriving FromJson

def Plan.load (file : System.FilePath) : IO Plan := do
  match Json.parse (← IO.FS.readFile file) >>= fromJson? with
  | .ok plan => return plan
  | .error problem => throw (.userError s!"{file}: {problem}")

def Plan.owns (plan : Plan) (module : Name) : Bool := plan.modules.any (·.module == module)

def Plan.world (plan : Plan) : Name := plan.challenge.module.getPrefix ++ `World

def Plan.solution (plan : Plan) : Name := plan.challenge.module.getPrefix ++ `Solution

def Plan.isAgent (plan : Plan) (module : Name) : Bool := plan.solution.isPrefixOf module

def Plan.agentFiles (plan : Plan) : String :=
  let file := fun (name : String) => ((System.FilePath.mk plan.challenge.file).withFileName name).toString
  s!"{file "Solution.lean"} or a module under {file "Solution"}/"

def Plan.fileOf (plan : Plan) (module : Name) : String :=
  ((plan.modules.find? (·.module == module)).map (·.file)).getD module.toString

def envOf (modules : Array Name) : IO Environment := do
  unsafe enableInitializersExecution
  importModules (modules.map ({ module := · })) {} (loadExts := true)

def inEnv {α : Type} (env : Environment) (action : MetaM α) : IO α := do
  let (value, _) ← (action.run' {} {}).toIO { fileName := "", fileMap := default } { env }
  return value

def lineOf (name : Name) : CoreM Nat := do
  return ((← findDeclarationRanges? name).map (·.range.pos.line)).getD 0

def Plan.place (plan : Plan) (name : Name) : CoreM String := do
  return s!"{plan.fileOf (moduleOf (← getEnv) name)}:{← lineOf name}"

def isWritten (name : Name) : CoreM Bool := do
  return (← findDeclarationRangesCore? name).any fun ranges => ranges.range != ranges.selectionRange

def declaredIn (module : Name) : CoreM (Array ConstantInfo) := do
  let env ← getEnv
  let some index := env.getModuleIdx? module | return #[]
  let found := env.header.moduleData[index.toNat]!.constNames.filterMap env.find?
  let lines ← found.mapM (lineOf ·.name)
  return ((found.zip lines).qsort (·.2 < ·.2)).map (·.1)

def writtenIn (module : Name) : CoreM (Array ConstantInfo) := do
  (← declaredIn module).filterM (isWritten ·.name)

def shown (expr : Expr) : MetaM String := do
  return (← ppExpr expr).pretty 10000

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

structure Program where
  env : Environment
  trusted : NameSet

def Program.load (module : Name) : IO Program := do
  let env ← envOf #[module]
  let lib ← IO.FS.realPath ((← findSysroot) / "lib" / "lean")
  let trusted ← env.header.moduleNames.foldlM (init := {}) fun trusted module => do
    let file ← IO.FS.realPath (← findOLean module)
    return if lib.components.isPrefixOf file.components then trusted.insert module else trusted
  return { env, trusted }

def Program.isTrusted (program : Program) (name : Name) : Bool :=
  program.env.getModuleIdxFor? name |>.any fun index => program.trusted.contains program.env.header.moduleNames[index.toNat]!

def Program.declared (program : Program) : Array ConstantInfo :=
  (program.env.header.moduleData.zip program.env.header.moduleNames).flatMap fun (data, module) =>
    if program.trusted.contains module then #[] else data.constNames.filterMap program.env.find?

def swapOf (info : ConstantInfo) : Option (Name × Name) := do
  let (_, lhs, rhs) ← info.type.eq?
  return (← lhs.constName?, ← rhs.constName?)

def Program.edges (program : Program) (swaps : Array (Name × Name)) (name : Name) : Array Name :=
  let env := program.env
  let unsafeRec := Compiler.mkUnsafeRecName name
  match env.find? name with
  | none | some (.thmInfo _) => #[]
  | some info => ((info.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[] ++
    (Compiler.getImplementedBy? env name).toArray ++ (if env.contains unsafeRec then #[unsafeRec] else #[]) ++
    (swaps.filter (·.1 == name)).map (·.2)

def Program.walk (program : Program) (swaps : Array (Name × Name)) (roots : Array Name) : NameSet := Id.run do
  let mut pending := roots
  let mut reached : NameSet := {}
  while !pending.isEmpty do
    let name := pending.back!
    pending := pending.pop
    if reached.contains name || program.isTrusted name then continue
    reached := reached.insert name
    pending := pending ++ program.edges swaps name
  return reached

def isPartial : Option ConstantInfo → Bool
  | some (.defnInfo info) => info.safety == .partial
  | _ => false

def leanMade (env : Environment) (name target : Name) : Bool :=
  (isCtorIdxCore? env name).isSome && target == name.str "_impl"

def Program.reachedProblems (program : Program) (plan : Plan) (challenge : Challenge) (rule : Rule) (runner : String)
    (reached : NameSet) : MetaM (Array Problem) := do
  let env := program.env
  let problem := problemAt plan rule
  let mut problems := #[]
  for name in reached.toArray do
    if isExtern env name && !(challenge.externs.contains name || plan.worlds.any (·.1 == moduleOf env name)) then
      problems := problems.push (← problem name s!"{privateToUserName name}, which {runner} runs, is @[extern] outside \
        {plan.world} and the World of each required LSC package" "so native code runs that no world claim describes and \
        no test checks" "Call an @[extern] opaque of one of those Worlds in its place, or compute it in Lean")
    if let some target := Compiler.getImplementedBy? env name then
      unless leanMade env name target do
        problems := problems.push (← problem name s!"{privateToUserName name}, which {runner} runs, is \
          @[implemented_by {target}]" "so the code that runs is not the definition that the proofs are about"
          s!"Define {privateToUserName name} in plain Lean, without @[implemented_by]")
    if let some base := Compiler.isUnsafeRecName? name then
      unless isPartial (env.find? name) do
        problems := problems.push (← problem name s!"{privateToUserName name} is declared by hand"
          s!"so Lean compiles {privateToUserName base} from it in place of the definition that the proofs are about"
          s!"Rename {privateToUserName name}")
  return problems

def Program.problems (program : Program) (plan : Plan) (challenge : Challenge) : MetaM (Array Problem) := do
  let env := program.env
  let problem := problemAt plan .runs
  let some (.defnInfo _) := env.find? `main | return #[{
    rule := .runs, place := s!"{plan.fileOf plan.main}:1", next := "lake lint"
    what := s!"{plan.main} declares no `public def main`", why := "so `lake build` links no program that runs the holes"
    fix := s!"Declare `public def main : IO Unit := …` in {plan.main}" }]
  let mut problems := #[]
  if isNoncomputable env `main then
    problems := problems.push (← problem `main s!"main of {plan.main} is noncomputable"
      "so Lean compiles no code for it, and the program runs another main"
      "Delete `noncomputable` from main, and compute only through definitions that Lean compiles")
  let declared := program.declared
  let swaps := declared.filterMap swapOf
  for info in declared do
    if let some symbol := getExportNameFor? env info.name then
      problems := problems.push (← problem info.name s!"{privateToUserName info.name} is @[export {symbol}]"
        "so C code may call it, or replace a symbol that native code calls" "Delete the @[export] attribute")
    if let some _ := swapOf info then
      if let some extra := (← collectAxioms info.name).find? (!standardAxioms.contains ·) then
        problems := problems.push (← problem info.name s!"{privateToUserName info.name} states `@f = @g` and uses {extra}"
          "so @[csimp] may swap code that runs for code that no standard proof equates"
          s!"Prove it from the standard axioms alone, or state it of applications, as `∀ x, f x = g x`")
  let reached := program.walk swaps #[`main]
  problems := problems ++ (← program.reachedProblems plan challenge .runs "main" reached)
  let implemented := challenge.holes.all fun hole => (env.find? hole).any (!isHole ·)
  for hole in challenge.holes do
    if implemented && !reached.contains hole then
      problems := problems.push (← problem `main s!"main of {plan.main} does not reach hole {hole}"
        "so the program does not run the code that is proved" s!"Make main compute through {hole}")
  return problems

def commands : Array Name := #[``Parser.Module.header, ``Parser.Command.declaration, ``Parser.Command.moduleDoc,
  ``Parser.Command.namespace, ``Parser.Command.section, ``Parser.Command.end, ``Parser.Command.open,
  ``Parser.Command.variable, ``Parser.Command.universe, ``Parser.Command.include, ``Parser.Command.attribute,
  ``Parser.Command.set_option]

def attributes : Array Name := #[`simp, `expose, `inline, `noinline, `specialize]

def options : Array Name := #[`maxRecDepth, `maxHeartbeats, `linter.unusedVariables]

def keywords : Array String := #["meta", "unsafe", "include_str", "by_elab", "run_tac", "native_decide"]

def tacticOptions : Array Name := #[`native, `config]

partial def keyword : Syntax → Option String
  | .atom _ value => some value
  | .node _ kind args => if [``Parser.Command.docComment, ``Parser.Term.attrKind].contains kind
    then none else args.findSome? keyword
  | _ => none

partial def unsupportedCommand (stx : Syntax) : Option Syntax :=
  if stx.isOfKind ``Parser.Command.in then #[stx[0], stx[2]].findSome? unsupportedCommand
  else if stx.isOfKind ``Parser.Command.mutual then stx[1].getArgs.findSome? unsupportedCommand
  else if commands.contains stx.getKind then none else some stx

def attributeOf (stx : Syntax) : Name :=
  (stx[1].getHead?.map fun head => if head.isIdent then head.getId else Name.mkSimple head.getAtomVal).getD .anonymous

def unbuilt (command : Syntax) : Option (Syntax × String × String) :=
  let listed := fun (names : Array Name) => ", ".intercalate (names.toList.map toString)
  if let some found := command.find? fun stx => keywords.any stx.isToken then
    some (found, s!"`{found.getAtomVal}` is a keyword", s!"write the solution without the keywords {", ".intercalate keywords.toList}")
  else if let some found := command.find? fun stx =>
      [``Parser.Tactic.posConfigItem, ``Parser.Tactic.valConfigItem].contains stx.getKind &&
        tacticOptions.contains stx[1].getId then
    some (found, s!"`{found[1].getId}` is a tactic option",
      s!"set only the tactic options other than {listed tacticOptions}")
  else if let some found := unsupportedCommand command then
    some (found, s!"`{(keyword found).getD ""}` is a command", "write the solution with declarations, module docs, \
      namespace, section, end, open, variable, universe, include, attribute, set_option, mutual and `in` alone")
  else if let some found := command.find? fun stx =>
      stx.isOfKind ``Parser.Term.attrInstance && !attributes.contains (attributeOf stx) then
    some (found, s!"`@[{attributeOf found}]` is an attribute", s!"use only the attributes {listed attributes}")
  else (command.find? fun stx => stx[0].isToken "set_option" && !options.contains stx[1].getId).map fun found =>
    (found, s!"`set_option {found[1].getId}` is an option", s!"set only the options {listed options}")

def scoping : Array Name := #[``Parser.Command.namespace, ``Parser.Command.end, ``Parser.Command.open]

partial def readCommands (input : Parser.InputContext) (parser : Parser.ModuleParserState) (state : Command.State)
    (read : Array (Syntax × Bool)) : IO (Array (Syntax × Bool)) := do
  let scope := state.scopes.head!
  let (command, parser, log) := Parser.parseCommand input {
    env := state.env, options := scope.opts, currNamespace := scope.currNamespace
    openDecls := scope.openDecls } parser {}
  if Parser.isTerminalCommand command then return read
  let elaborate := if scoping.contains command.getKind then Command.elabCommandTopLevel command else pure ()
  let elaborated ← ((elaborate {
    fileName := input.fileName, fileMap := input.fileMap, snap? := none, cancelTk? := none }).run state).toBaseIO
  readCommands input parser ((elaborated.toOption.map (·.2)).getD state) (read.push (command, log.hasErrors))

def builtProblems (plan : Plan) : IO (Array Problem) := do
  let mut owners : NameMap (Array Import) := {}
  let mut problems := #[]
  for source in plan.modules.filter (plan.isAgent ·.module) do
    let input := Parser.mkInputContext (← IO.FS.readFile source.file) source.file
    let ((header : HeaderSyntax), parser, messages) ← Parser.parseHeader input
    let imports := (header.imports.toList.flatMap fun i => (owners.getD i.module #[i]).toList).eraseDups.toArray
    owners := owners.insert source.module imports
    unsafe enableInitializersExecution
    let (env, messages) ← processHeaderCore header.startPos imports header.isModule {} messages input
    let read ← readCommands input parser (Command.mkState env) #[(header, messages.hasErrors)]
    problems := problems ++ read.filterMap fun (command, broken) => do
      let (found, what, why, fix) ← if broken then some (command, "LSC cannot read this command with the syntax of Lean \
        and of the owner's modules", "so it cannot tell whether code of the agent runs while Lean builds",
        "Write it in the syntax of Lean and of the owner's modules alone")
        else (unbuilt command).map fun (found, what, fix) => (found, s!"{what} that the agent's files may not use",
          "so the build may do what no check reads", s!"Delete it, and {fix}")
      let place := s!"{source.file}:{(input.fileMap.toPosition (found.getPos?.getD 0)).line}"
      return { rule := .builds, place, what, why, fix, next := "lake lint" }
  return problems

def erased (e : Expr) : MetaM Expr :=
  transform e (pre := fun e => do
    return if !e.hasLooseBVars && (← isProof e) then .done (mkConst `proof) else .continue)

def shapeOf (info : ConstantInfo) : MetaM (Expr × Option Expr) := do
  return (← erased info.type, ← (info.value? (allowOpaque := true)).mapM erased)

def mainProblems (plan : Plan) (program : Program) : IO (Array Problem) := do
  let file := plan.fileOf plan.main
  let input := Parser.mkInputContext (← IO.FS.readFile file) file
  let ((header : HeaderSyntax), parser, messages) ← Parser.parseHeader input
  let imports := header.imports.map fun i =>
    if plan.isAgent i.module then { i with module := plan.challenge.module } else i
  unsafe enableInitializersExecution
  let (env, messages) ← processHeaderCore header.startPos imports header.isModule {} messages input
    (mainModule := plan.main)
  let state ← IO.processCommands input parser (Command.mkState env messages)
  let problem := fun (line : Nat) (what fix : String) => #[{
    rule := .runs, place := s!"{file}:{line}", what, fix, next := "lake lint"
    why := "so the agent's modules change what the owner's main runs" : Problem }]
  if let some error := state.commandState.messages.toList.find? (·.severity == .error) then
    return problem error.pos.line s!"{plan.main} does not elaborate against {plan.challenge.module} alone: \
      {(← error.data.toString).trimAscii}" s!"Make {plan.main} use only the holes and the owner's modules"
  let reference := state.commandState.env
  let written := program.declared.filter fun info => !info.isTheorem && moduleOf program.env info.name == plan.main
  written.flatMapM fun info => do
    let expected ← (reference.find? info.name).mapM fun info => inEnv reference (shapeOf info)
    if expected == some (← inEnv program.env (shapeOf info)) then return #[]
    return problem (← inEnv program.env (lineOf info.name)) s!"{privateToUserName info.name} elaborates otherwise \
      against {plan.solution} than against {plan.challenge.module} alone"
      s!"Delete the instances and attributes of {plan.solution} that it picks up"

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

def errorsStep (problems : Array Problem) : IO UInt32 := do
  (listing "Errors" problems).forM IO.println
  return if problems.isEmpty then 0 else 1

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
  let errors := challenge.problems ++ runs ++ (← mainProblems plan program)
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

def runStep (args : List String) : IO UInt32 := do
  try match args with
    | ["statement", plan] => errorsStep (← readTested (← Plan.load plan)).problems
    | ["builds", plan] => errorsStep (← builtProblems (← Plan.load plan))
    | ["lint", plan] => lintStep (← Plan.load plan)
    | _ => usage
  catch error =>
    IO.eprintln s!"{args}: the step stopped on `{error}`, so it judged nothing. Fix what it reports, then run \
      `lake lint`"
    return 3
where
  usage : IO UInt32 := do
    IO.eprintln "usage: `software_challenge_lint (statement | builds | lint) <plan.json>`, as the \
      lakefile of software_challenge runs it from `lake lint`"
    return 3

end SoftwareChallenge

def main (args : List String) : IO UInt32 := do
  Lean.initSearchPath (← Lean.findSysroot)
  SoftwareChallenge.runStep args
