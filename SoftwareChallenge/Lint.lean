module

import Lean.Compiler.CSimpAttr
import Lean.Compiler.ExternAttr
import Lean.Compiler.ImplementedByAttr
import Lean.Compiler.InitAttr
import Lean.Compiler.NoncomputableAttr
import Lean.Meta.AppBuilder
import SoftwareChallenge.Basic
import SoftwareChallenge.Contract

namespace SoftwareChallenge

open Lean Elab Meta

structure Plan where
  challenge : Name
  main : Name
  files : Array (Name × String)
  packages : Array String
  deriving FromJson

def Plan.fileOf (plan : Plan) (module : Name) : String :=
  ((plan.files.find? (·.1 == module)).map (·.2)).getD module.toString

def Plan.solution (plan : Plan) : Name := plan.challenge.getPrefix ++ `Solution

def Plan.isAgent (plan : Plan) (module : Name) : Bool := plan.solution.isPrefixOf module

abbrev Checks := StateRefT (Array (Rule × String)) MetaM

def inModule {α : Type} (module : Name) (checks : Checks α) : IO (α × Array (Rule × String)) := do
  unsafe enableInitializersExecution
  let env ← importModules #[{ module }] {} (loadExts := true)
  return (← ((checks.run #[]).run' {} {}).toIO { fileName := "", fileMap := default } { env }).1

def writtenAs : Name → CoreM (Name × Nat)
  | .anonymous => return (.anonymous, 0)
  | name@(.str outer _) | name@(.num outer _) => do
    let ranges := (← findDeclarationRangesCore? name) <|> (← findDeclarationRangesCore? (privateToUserName name))
    if let some found := ranges then return (privateToUserName name, found.selectionRange.pos.line) else writtenAs outer

def declaredIn (module : Name) : CoreM (Array ConstantInfo) := do
  let env ← getEnv
  let some index := env.getModuleIdx? module | return #[]
  return env.header.moduleData[index.toNat]!.constNames.filterMap env.find?

def writtenIn (module : Name) : CoreM (Array ConstantInfo) := do
  (← declaredIn module).filterM fun info => do
    return (← findDeclarationRangesCore? info.name).any fun ranges => ranges.range != ranges.selectionRange

def Plan.place (plan : Plan) (name : Name) : CoreM String := do
  return s!"{plan.fileOf (moduleOf (← getEnv) name)}:{(← writtenAs name).2}"

def reportAt (rule : Rule) (place what why fix : String) : Checks Unit :=
  modify (·.push (rule, s!"{place}: {what}, {why}. {fix}, then run `lake lint`. [{nameOf rule}]"))

def Plan.report (plan : Plan) (rule : Rule) (name : Name) (what why fix : String) : Checks Unit := do
  reportAt rule (← plan.place name) what why fix

def usedBy (info : ConstantInfo) : Array Name :=
  info.type.getUsedConstants ++ ((info.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[]

def standardAxioms : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]

def axiomsOf (name : Name) : CoreM (Array Name) := do
  return (← collectAxioms name).filter (!standardAxioms.contains ·)

def twinned (externs : Array Name) (claim : Name) : MetaM (Option Name) := do
  forallTelescope (← getConstInfo claim).type fun bound body => do
    let some (_, lhs, rhs) := body.eq? | return none
    return lhs.getAppFn.constName?.filter fun extern =>
      externs.contains extern && lhs.getAppArgs == bound.extract 1 && !rhs.getUsedConstants.any externs.contains

def readWorld (plan : Plan) : Checks (Array Name × Array Name) := do
  let env ← getEnv
  let worlds := (plan.files.map (·.1)).filter (· matches .str _ "World")
  let written ← worlds.flatMapM (writtenIn ·)
  let externs := (written.filter fun info => info matches .opaqueInfo _ && isExtern env info.name).map (·.name)
  let claims := ((written.map (·.name)).filter (isWorldClass env)).flatMap fun name =>
    ((getStructureInfo? env name).map (·.fieldNames.map (name ++ ·))).getD #[]
  let twins ← claims.mapM fun claim => twinned externs claim
  let loose := (claims.zip twins).filterMap fun (claim, twin) => if twin.isNone then some claim else none
  let idle ← externs.filterM fun extern => do
    forallTelescope (← getConstInfo extern).type fun _ result =>
      return twins.count (some extern) != 1 || (← synthInstance? (← mkAppM ``Subsingleton #[result])).isSome
  for name in loose ++ idle do
    plan.report .world name s!"{name} breaks the one form of {moduleOf env name}" "so a claim may go untested, or \
      contradict another and prove anything" "Declare there, for each native function, `@[extern \"symbol\"] opaque f \
      : …` whose result type has several values, and one field `∀ x…, f x… = twin x…` of a `class World : Prop`, where \
      twin is Lean code that mentions no such opaque. Move what does IO to a required package"
  return (externs, claims)

def testOf (claims : Array Name) (info : ConstantInfo) : MetaM (Option Name) := do
  unless (← axiomsOf info.name).any (·.components.contains `_native) do return none
  forallTelescope info.type fun binders body => do
    let guards ← binders.filterM fun given => return (← isProof given) && !body.containsFVar given.fvarId!
    if ← guards.anyM fun guard => return !(← inferType guard).isAppOf ``Membership.mem then return none
    claims.findM? fun claim => do withReducible (isDefEq (← forallMetaTelescope (← getConstInfo claim).type).2.2 body)

def killOf? : Expr → Option (Name × Name)
  | .mdata data _ => return (← data.get? `kills, ← data.get? `replaces)
  | _ => none

def swapOf (natives : Array Name) (agents : Bool) (info : ConstantInfo) : CoreM (Option String) := do
  let env ← getEnv
  let name := info.name
  let leanMade := #[name.str "_impl", name.str "_override"]
  if (Compiler.getImplementedBy? env name).any (!leanMade.contains ·) then return "implemented_by"
  if isExtern env name && !natives.contains name then return "extern"
  if agents && natives.contains name then return "opaque"
  if agents && (usedBy info).contains ``Lean.Order.fix then return "partial_fixpoint"
  if isIOUnitInitFn env name || hasInitAttr env name then return "initialize"
  if !Compiler.hasCSimpAttribute env name then return none
  return if !agents && info.isTheorem && (← axiomsOf name).isEmpty then none else "csimp"

def instancesOf (env : Environment) (module : Name) : Array Name :=
  (((env.getModuleIdx? module).map (instanceExtension.ext.getModuleEntries env ·)).getD #[]).filterMap fun
    | .global entry | .scoped _ entry => entry.globalName?

def readModule (plan : Plan) (natives stated : Array Name) (module : Name) : Checks Unit := do
  let env ← getEnv
  let instances := (plan.files.filter (plan.isAgent ·.1)).flatMap (instancesOf env ·.1)
  let own := (env.header.moduleNames.zip env.header.moduleData).foldr (init := NameSet.empty.insert module)
    fun (name, data) own => if !own.contains name then own else
      ((data.imports.map (·.module)).filter (!plan.isAgent ·)).foldl (·.insert ·) own
  for info in ← declaredIn module do
    let name := (← writtenAs info.name).1.eraseMacroScopes
    if let some swap ← swapOf natives (plan.isAgent module) info then
      plan.report .runs info.name s!"{name} is marked `{swap}`" "so the program may run code that its proofs are not \
        about, or never return" s!"Write it in plain Lean, without `implemented_by`, `unsafe`, `extern`, `initialize` \
        or `partial_fixpoint`, and with `csimp` only in the owner's files, on theorems that use the standard axioms \
        alone, or have the owner declare it in a required package, which is then trusted, or a native in a World \
        module that {plan.challenge} and this file import"
    let unfinished := (usedBy info).contains ``sorryAx
    if plan.isAgent module then
      if unfinished && !stated.contains name then
        plan.report .pending info.name s!"{name} uses `sorry`" "so a target may rest on it, or the program stop at \
          it, even before main runs" s!"Finish it or delete it, or have the owner state it in {plan.challenge}"
      continue
    if unfinished then
      plan.report .statement info.name s!"{name} of {module} uses `sorry`" s!"so the program or a headline may rest on \
        code or a proof that nobody finishes, since the agent finishes only the holes and headlines of \
        {plan.challenge}" s!"Finish it, or state it in {plan.challenge} as a hole or a theorem about a hole"
    if info.isTheorem then continue
    for used in (usedBy info).filter (!stated.contains ·) do
      let source := moduleOf env used
      if plan.isAgent source || instances.contains used then
        plan.report .runs info.name s!"{name} uses {privateToUserName used} of {← plan.place used}, which \
          {plan.challenge} does not state" "so the program runs code that the agent chose and no headline is about"
          s!"If {privateToUserName used} is an instance, make it `local`, as `attribute [local instance]` does; \
          otherwise have {name} use a hole in its place"
      else if !own.contains source then
        plan.report .runs info.name s!"{name} uses {source}, which only the agent's files import" "so what it does \
          depends on their imports" s!"Import {source} in {module} too, or no longer import it in the agent's files"

def isHeadline (info : ConstantInfo) : Bool :=
  info.isTheorem && (info.value? (allowOpaque := true)).any (·.hasSorry) && (killOf? info.type).isNone

def keywordOf (env : Environment) : ConstantInfo → String
  | .defnInfo info => (if isNoncomputable env info.name then "noncomputable " else "") ++
    if isInstanceCore env info.name then "instance" else "def"
  | .thmInfo _ => "theorem"
  | _ => "opaque or partial def"

structure Challenge where
  env : Environment
  stated : Array ConstantInfo
  natives : Array Name
  assumptions : Array String

def Challenge.read (plan : Plan) : Checks Challenge := do
  let env ← getEnv
  let file := plan.fileOf plan.challenge
  let (natives, claims) ← readWorld plan
  let written ← writtenIn plan.challenge
  let stated := written.filter fun info => !isPrivateName info.name && (isHole info || isHeadline info)
  let targets := stated.map (·.name)
  let holes := (stated.filter isHole).map (·.name)
  for (module, _) in plan.files.filter (·.1 != plan.challenge) do
    if plan.isAgent module && (env.getModuleIdx? module).isSome then
      reportAt .statement s!"{file}:1" s!"{plan.challenge} imports {module}, directly or not" "so the agent may change \
        the statement that it solves" s!"Delete the import, or move what the challenge needs out of {plan.solution}"
    readModule plan natives #[] module
  let mut killed := #[]
  let mut tested := #[]
  for info in written do
    if targets.contains info.name then continue
    let proved := (← axiomsOf info.name).isEmpty
    if let some (headline, hole) := (killOf? info.type).filter fun _ => proved then
      killed := killed ++ #[headline, hole]
    else if let some claim ← testOf claims info then
      tested := tested.push claim
    else
      plan.report .statement info.name s!"{privateToUserName info.name} is no public hole `def f : T := sorry`, public \
        theorem with `sorry`, kill that uses only the standard axioms, or world claim on values or under `∀ x ∈ [a, \
        …]` by `native_decide`" s!"so {file} holds code or facts that no check reads" s!"State it as one of these \
        under `public section` without `private` or a `variable`, or finish it in a module outside {plan.solution} \
        that {plan.challenge} imports, with `@[expose]` if proofs unfold it and each hole it uses as an argument"
  for hole in holes do
    let type ← forallTelescopeReducing (← getConstInfo hole).type (mkForallFVars · ·)
    if let some part := type.getUsedConstants.find? (holes ++ #[``IO, ``IO.RealWorld]).contains then
      plan.report .statement hole s!"hole {hole} mentions {part}" "so no headline or kill can pin it down" s!"State \
        {hole} over data, with the IO done in {plan.main}, and what another hole states defined in a module outside \
        {plan.solution} that {plan.challenge} imports"
  for target in targets do
    unless killed.contains target do
      plan.report .kill target s!"no kill covers {target}" "so nothing shows that a wrong implementation fails" s!"Add \
        `theorem … : kill t (h := w) := …`, with {target} as the headline t or as a hole h that t mentions, or \
        a definition if t has no hole, and w a wrong implementation that you prove t rejects, whatever its other holes \
        are. If one of those can make up for any w, state t over a definition in its place, or join to t by `∧` what \
        fixes it. If the type of h already proves what it returns, give h a plain type and state that as a headline"
  for claim in claims do
    unless tested.contains claim do
      plan.report .world claim s!"world claim {claim} has no test" "so nothing checks that the native code satisfies it"
        s!"Add `theorem … : ∀ x ∈ [a, …], … := by native_decide` to {file}, over the statement of {claim}"
  let worlds := (stated.flatMap (worldsOf env ·.type)).toList.eraseDups.toArray
  let assumptions := worlds.map fun world =>
    s!"Assume {world}: {((stated.filter (·.type.getUsedConstants.contains world)).map (·.name)).toList}"
  return { env, stated, natives, assumptions }

def Challenge.solverConfig (challenge : Challenge) (plan : Plan) : Json :=
  let (headlines, holes) := challenge.stated.partition (·.isTheorem)
  Json.mkObj [("challenge_module", toJson plan.challenge), ("solution_module", toJson plan.main),
    ("theorem_names", toJson (headlines.map (·.name))), ("definition_names", toJson (holes.map (·.name))),
    ("permitted_axioms", toJson standardAxioms)]

def isDone (plan : Plan) (challenge : Environment) (run : NameSet) (target : ConstantInfo) : Checks Bool := do
  let name := target.name
  let env ← getEnv
  let keyword := keywordOf challenge target
  let found := env.find? name
  unless found.any fun info => keywordOf env info == keyword && info.type == target.type do
    let shown := fun (type : Expr) => return s!"`{(← ppExpr type).pretty 10000}`"
    let only := fun (one other : Expr) => (one.getUsedConstants.filter (!other.getUsedConstants.contains ·)).toList
    withEnv challenge do
      let stated ← shown target.type
      let here ← found.mapM fun info => do
        let text ← withEnv env (shown info.type)
        return s!"the {keywordOf env info} {text}" ++ if text != stated || info.type == target.type then "" else
          s!" with other implicit arguments, over {only info.type target.type} in place of {only target.type info.type}"
      plan.report .pending name s!"{name} is {here.getD "undeclared"} in what {plan.main} imports" s!"so what \
        {plan.challenge} states is not proved or computed yet" s!"Declare {keyword} {name} : {stated} in \
        {plan.solution} or a module under it that it imports, under `public section` if that file starts with \
        `module`, with the imports, `universe`s, `open`s and options of {plan.challenge}, or have the owner write \
        there each instance that the code needs, since Lean drops a `variable` that `sorry` does not use"
    return false
  unless target.isTheorem || run.contains name do
    plan.report .pending name s!"{plan.main} never runs {name}" "so what is proved of it says nothing about the \
      program" s!"Call it from code that {plan.main} runs, in place of any copy of it, or have the owner run it there"
    return false
  if let some extra := (← axiomsOf name)[0]? then
    plan.report .pending name s!"{name} uses {privateToUserName extra}" "so it is not proved or computed yet" "Finish \
      it and what it relies on with proofs and definitions that use only propext, Classical.choice and Quot.sound"
    return false
  return true

partial def reached (uses : NameMap (Array Name)) (seen : NameSet) (name : Name) : NameSet :=
  if seen.contains name then seen else ((uses.find? name).getD #[]).foldl (reached uses) (seen.insert name)

def Challenge.judge (challenge : Challenge) (plan : Plan) : Checks (Array Bool) := do
  let env ← getEnv
  let names := challenge.stated.map (·.name)
  let program := reportAt .runs s!"{plan.fileOf plan.main}:1"
  if (env.getModuleIdx? plan.challenge).isSome then
    program s!"{plan.main} imports {plan.challenge}, directly or not" "so the program runs its `sorry`" s!"Import \
      {plan.solution} in its place"
    return #[]
  unless env.contains `main do
    program s!"{plan.main} declares no `public def main`" "so `lake build` links another main in its place" "Declare \
      `public def main : IO Unit := …` there"
  for (module, _) in plan.files do readModule plan challenge.natives names module
  let uses := (← plan.files.flatMapM (declaredIn ·.1)).foldl (init := {}) fun uses info =>
    uses.insert info.name ((usedBy info).push (Compiler.mkUnsafeRecName info.name))
  challenge.stated.mapM (isDone plan challenge.env (reached uses {} `main))

def listing (title : String) (problems : Array (Rule × String)) : Array String :=
  let lines := ((problems.map ("  " ++ ·.2)).qsort (· < ·)).eraseReps
  if lines.isEmpty then #[] else #[s!"{title}: {lines.size}"] ++ lines

public def _root_.main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let dir : System.FilePath := args.headD ""
  let plan : Plan ← IO.ofExcept (Json.parse (← IO.FS.readFile (dir / "plan.json")) >>= fromJson?)
  let (challenge, stated) ← inModule plan.challenge (Challenge.read plan)
  IO.FS.writeFile (dir / "solver.json") (challenge.solverConfig plan).pretty
  let (done, found) ← inModule plan.main (challenge.judge plan)
  let (pending, errors) := (stated ++ found).partition (·.1 == .pending)
  IO.println ("\n".intercalate (listing "Errors" errors ++ listing "Pending" pending ++ #[s!"Done: {done.count true} \
    of {challenge.stated.size}"] ++ challenge.assumptions.push s!"Trusted: {plan.packages.toList}").toList)
  return if !errors.isEmpty then 1 else if !pending.isEmpty then 2 else 0

end SoftwareChallenge
