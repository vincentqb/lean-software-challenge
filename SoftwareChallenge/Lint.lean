module

import Lean.Compiler.CSimpAttr
import Lean.Compiler.ExternAttr
import Lean.Compiler.ImplementedByAttr
import Lean.Compiler.InitAttr
import Lean.Compiler.NoncomputableAttr
import Lean.LoadDynlib
import Lean.Meta.AppBuilder
import SoftwareChallenge.Basic
import SoftwareChallenge.Contract
import SoftwareChallenge.Shell

namespace SoftwareChallenge

open Lean Elab Meta

structure Plan where
  challenge : Name
  files : Array (Name × String)
  packages : Array String
  library : String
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

def returnsIn (monads : List Name) (info : ConstantInfo) : Bool := monads.any info.type.getForallBody.isAppOf

def callsOf (env : Environment) (part : Expr) (known : NameSet := {}) : List Name :=
  (reached env (fun _ => true) known part).toList.filter fun name => !known.contains name && (env.find? name).any
    fun info => if isLeans env name then (info matches .opaqueInfo _ || env.isProjectionFn name) &&
      returnsIn [``IO, ``BaseIO, ``ST] info else info matches .opaqueInfo _ && !info.type.isConstOf ``NonemptyType

def untestedIn (env : Environment) (type : Expr) : List Name :=
  let words := wordsOf env type
  let inline := words.filter fun info => info.type.isForall && info.type.getForallBody.isAppOf ``Outside
  let given := (type :: words.flatMap (partsOf env)).filterMap fun part => part.find? fun e =>
    e.isForall && !(callsOf env e.bindingDomain!).isEmpty
  inline.map (·.name) ++ given.flatMap (callsOf env ·.bindingDomain!)

partial def lawsIn (list : Expr) : MetaM (Option (List (Name × Array Expr))) := do
  match (← whnf list).getAppFnArgs with
  | (``List.nil, _) => return some []
  | (``List.cons, #[_, law, laws]) => do
    let (``Law.mk, parts) := (← whnf law).getAppFnArgs | return none
    return (← lawsIn laws).map ((law.getAppFn.constName, parts) :: ·)
  | _ => return none

def checksOf (outside : Name) : MetaM (List (List (IO Unit))) := do
  let env ← getEnv
  let value ← ofExcept (unsafe env.evalConst NonScalar {} outside (checkMeta := false))
  return unsafe (unsafeCast value : Outside NonScalar).checks

def Plan.runLaw (plan : Plan) (module outside : Name) (index : Nat) : IO Unit := do
  loadDynlib plan.library
  let (checks, _) ← inModule module (checksOf outside)
  let samples := checks[index]!
  let report := (← IO.currentDir) / ".." / "report"
  let tell := fun found => IO.FS.writeFile report (toJson (samples.length, found)).compress
  let mut found := #[]
  tell found
  for sample in samples do
    found := found.push (match ← sample.toBaseIO with
      | .ok () => ""
      | .error error => s!"fails: {error}")
    tell found

def reportOf (args : Array String) : IO (Array String) := IO.FS.withTempDir fun dir => do
  IO.FS.createDir (dir / Shell.place)
  for (file, text) in [("stdin", ""), ("stdout", ""), ("stderr", ""), ("report", "[1, []]")] do
    IO.FS.writeFile (dir / file) text
  let child ← IO.Process.spawn { cmd := "sh", cwd := dir / Shell.place, args := #["-c",
    "exec timeout -vs KILL 120 \"$0\" \"$@\" < ../stdin >> ../stdout 2>> ../stderr", (← IO.appPath).toString] ++ args }
  let code ← child.wait
  let (samples, found) : Nat × Array String ←
    IO.ofExcept (Json.parse (← IO.FS.readFile (dir / "report")) >>= fromJson?)
  if code == 0 && found.size == samples then return found
  let printed := (String.fromUTF8? (← IO.FS.readBinFile (dir / "stderr"))).getD ""
  return (found.take (samples - 1)).push s!"ends the process with code {code} and stderr {repr printed}"

def killOf? : Expr → Option (Name × Name)
  | .mdata data _ => return (← data.get? `kills, ← data.get? `replaces)
  | _ => none

def unseen : Name → Option String
  | ``Lean.Order.fix => "partial_fixpoint"
  | ``ST.Internal.Void => "fun world => …"
  | .str _ last => if last.endsWith "!" || ["panic", "dbg"].any (last.startsWith ·) then last else none
  | _ => none

def swapOf (natives : Array Name) (agents : Bool) (info : ConstantInfo) : CoreM (Option String) := do
  let env ← getEnv
  let name := info.name
  let leanMade := #[name.str "_impl", name.str "_override"]
  if (Compiler.getImplementedBy? env name).any (!leanMade.contains ·) then return "implemented_by` or `unsafe"
  if isExtern env name && !(natives.contains name && returnsIn [``IO, ``BaseIO] info) then return "extern"
  if agents && natives.contains name then return "opaque"
  let result := info.type.getForallBody
  if agents && info matches .defnInfo _ && !result.isProp && !result.getAppFn.isBVar then
    if let some word := (usedBy info).findSome? unseen then return word
  if isIOUnitInitFn env name || hasInitAttr env name then return "initialize"
  if !Compiler.hasCSimpAttribute env name then return none
  return if !agents && info.isTheorem && (← axiomsOf name).isEmpty then none else "csimp"

def readModule (plan : Plan) (natives stated : Array Name) (module : Name) : Checks Unit := do
  for info in ← declaredIn module do
    let name := (← writtenAs info.name).1.eraseMacroScopes
    if let some swap ← swapOf natives (plan.isAgent module) info then
      plan.report .runs info.name s!"{name} uses `{swap}`" "so the program may run code that its proofs are not \
        about, print what they do not see, or never return" "Write it in plain Lean, with `xs[i]?` for `xs[i]!`, or \
        have the owner declare it in a required package, which is then trusted, or as an `@[extern \"…\"] opaque` \
        in `IO` or `BaseIO` that a law of an `Outside` calls"
    if (usedBy info).contains ``sorryAx && !stated.contains name then
      plan.report (if plan.isAgent module then .pending else .statement) info.name s!"{name} of {module} uses `sorry`"
        "so a target may rest on it, or the program stop at it, even before main runs" s!"Finish it or delete it, or \
          have the owner state it in {plan.challenge}, as a hole or a theorem about a hole"

def isHeadline (info : ConstantInfo) : Bool :=
  info.isTheorem && (info.value? (allowOpaque := true)).any (·.hasSorry) && (killOf? info.type).isNone

def saysAllOf (name : Name) (type : Expr) : MetaM Bool := forallTelescope type fun given body => do
  let some (_, left, right) := body.eq? | return false
  return left.isAppOf name && left.getAppArgs == given && !right.getUsedConstants.contains name

def keywordOf (env : Environment) : ConstantInfo → String
  | .defnInfo info => if isNoncomputable env info.name then "noncomputable def" else "def"
  | .thmInfo _ => "theorem"
  | _ => "opaque or partial def"

structure Challenge where
  env : Environment
  stated : Array ConstantInfo
  natives : Array Name
  named : NameSet
  assumed : Array String

def testLaws (plan : Plan) (dir : String) (outside : Name) : Checks (List Name × List Name × List String) := do
  let env ← getEnv
  let failed := plan.report .outside outside
  let some laws ← lawsIn (← mkAppM ``Outside.laws #[.const outside []])
    | failed s!"{outside} computes its laws" "so `lake lint` cannot read what they call" "Write them as a list of laws"
      return ([], [], [])
  let calls := laws.map fun (_, law) => callsOf env law[3]!
  let natives := calls.flatten.filter (!isLeans env ·)
  let compared := laws.flatMap fun (_, law) => callsOf env law[4]!
  for native in natives.eraseDups do
    if natives.count native > 1 || compared.contains native then
      plan.report .outside native s!"{outside} assumes more than one thing of {native}" "so its laws may contradict \
        each other, and prove anything" s!"State all that it assumes of {native} in one law, whose `allows` is plain \
        Lean"
  let runs ← (List.range laws.length).mapM fun index =>
    IO.asTask (reportOf #[dir, toString (moduleOf env outside), toString outside, toString index])
  let tested ← (laws.zip (calls.zip runs)).mapM fun ((law, _), calls, run) => do
    let found ← ofExcept run.get
    if calls.isEmpty then
      failed s!"law {law} of {outside} calls nothing outside Lean" "so it assumes what you can prove" "State it as a \
        theorem"
    if found.isEmpty then
      failed s!"law {law} of {outside} has no sample" "so nothing tests it" "Add to its `samples` inputs, each with a \
        state before the call, and make in its `call` what only C can make"
    for (stops, sample) in found.toList.zipIdx 1 do
      unless stops.isEmpty do
        failed s!"sample {sample} of law {law} of {outside} {stops}" "so what headlines assume is false or untested"
          "Correct what the law calls, what it allows, the sample, `set`, `look`, the `default` of `own`, or what runs \
            at start"
    return s!"  {law} agrees on {found.count ""} of {found.size} samples"
  let named := laws.foldl (fun seen (_, law) => reached env (!isLeans env ·) seen law[3]!) {}
  return (callsOf env (← getConstInfo outside).value!, named.toList, tested)

def Challenge.read (plan : Plan) (dir : String) : Checks Challenge := do
  let env ← getEnv
  let file := plan.fileOf plan.challenge
  let written ← writtenIn plan.challenge
  let stated := written.filter fun info => !isPrivateName info.name && (isHole info || isHeadline info)
  let targets := stated.map (·.name)
  let holes := (stated.filter isHole).map (·.name)
  let outsides := (stated.flatMap (outsidesOf env ·.type |>.toArray)).toList.eraseDups
  let tested ← outsides.mapM (testLaws plan dir)
  let natives := (tested.flatMap (·.1)).toArray
  for (module, _) in plan.files.filter (·.1 != plan.challenge) do
    if plan.isAgent module && (env.getModuleIdx? module).isSome then
      reportAt .statement s!"{file}:1" s!"{plan.challenge} imports {module}, directly or not" "so the agent may change \
        the statement that it solves" s!"Delete the import, or move what the challenge needs out of {plan.solution}"
    readModule plan natives #[] module
  let mut killed := #[]
  for info in written do
    if targets.contains info.name then continue
    if let some (headline, hole) := killOf? info.type then
      if (← axiomsOf info.name).isEmpty then
        killed := killed ++ #[headline, hole]
        continue
    plan.report .statement info.name s!"{privateToUserName info.name} is no public hole `def f : T := sorry`, public \
      theorem with `sorry`, or kill that uses only the standard axioms" s!"so {file} holds code or facts that no check \
      reads" s!"State it as one of these under `public section` without `private` or a `variable`, or finish it in a \
      module outside {plan.solution} that {plan.challenge} imports, with `@[expose]` if proofs unfold it and each hole \
      it uses as an argument"
  unless holes.contains `main do
    reportAt .statement s!"{file}:1" s!"{plan.challenge} has no hole main" "so it promises nothing of the program"
      "State there `def main (args : List String) : IO UInt32 := sorry`, and theorems about it"
  for hole in holes do
    if let some part := (← getConstInfo hole).type.getUsedConstants.find? holes.contains then
      plan.report .statement hole s!"hole {hole} mentions {part}" "so no headline or kill can pin it down" s!"Define \
        {part} in a module outside {plan.solution} that {plan.challenge} imports"
  for info in stated do
    if ← saysAllOf `main info.type then killed := killed ++ #[info.name, `main]
    if let some loose := (untestedIn env info.type)[0]? then
      plan.report .outside info.name s!"{info.name} assumes something of {loose} by itself" "so nothing tests it"
        "Assume it as a `Law` with samples in the `laws` of a `def outside : Outside …` of an owner's module, and \
        state what `outside.Runs` or `outside.Ends`"
  for target in targets do
    unless killed.contains target do
      plan.report .kill target s!"no kill covers {target}" "so nothing shows that a wrong implementation fails" s!"Add \
        `theorem … : kill t (h := w) := …`, with {target} as the headline t or as a hole h that t mentions, or \
        a definition if t has no hole, and w a wrong implementation that you prove t rejects, whatever its other holes \
        are. If one of those can make up for any w, state t over a definition in its place, or join to t by `∧` what \
        fixes it. If the type of h already proves what it returns, give h a plain type and state that as a headline"
  let named := (stated.filter (·.isTheorem)).toList.map (·.type.getUsedConstants.toList.filter holes.contains)
  let ties := holes.foldl (fun ties _ => (ties ++ (named.filter (·.any ties.contains)).flatten).eraseDups) [`main]
  let assumed := (outsides.zip tested).flatMap fun (outside, _, _, laws) =>
    s!"Assume {outside}: {((stated.filter (outsidesOf env ·.type |>.contains outside)).map (·.name)).toList}" :: laws
  let apart := (holes.filter (!ties.contains ·)).toList
  let assumed := if apart.isEmpty then assumed else s!"Not tied to main by any headline: {apart}" :: assumed
  return { env, stated, natives, named := .ofList (tested.flatMap (·.2.1)), assumed := assumed.toArray }

def Challenge.solverConfig (challenge : Challenge) (plan : Plan) : Json :=
  let (headlines, holes) := challenge.stated.partition (·.isTheorem)
  Json.mkObj [("challenge_module", toJson plan.challenge), ("solution_module", toJson plan.solution),
    ("theorem_names", toJson (headlines.map (·.name))), ("definition_names", toJson (holes.map (·.name))),
    ("permitted_axioms", toJson standardAxioms)]

def isDone (plan : Plan) (challenge : Environment) (target : ConstantInfo) : Checks Bool := do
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
      plan.report .pending name s!"{name} is {here.getD "undeclared"} in {plan.solution}" s!"so what \
        {plan.challenge} states is not proved or computed yet" s!"Declare {keyword} {name} : {stated} in \
        {plan.solution} or a module under it that it imports, under `public section` if that file starts with \
        `module`, with the imports, `universe`s, `open`s and options of {plan.challenge}, or have the owner write \
        there each instance that the code needs, since Lean drops a `variable` that `sorry` does not use"
    return false
  if let some extra := (← axiomsOf name)[0]? then
    plan.report .pending name s!"{name} uses {privateToUserName extra}" "so it is not proved or computed yet" "Finish \
      it and what it relies on with proofs and definitions that use only propext, Classical.choice and Quot.sound"
    return false
  return true

def Challenge.readCalls (challenge : Challenge) (plan : Plan) : Checks Unit := do
  let env ← getEnv
  let named := challenge.named
  let runs := (challenge.stated.filter isHole).foldl (init := named) fun seen hole =>
    reached env (!isLeans env ·) seen (.const hole.name [])
  let (made, ours) := (runs.toList.filter (!named.contains ·)).partition fun name =>
    isLeans env name || isExtern env name
  let loose := made.filter fun name => !(callsOf env (.const name []) named).isEmpty
  for name in ours do
    let parts := ((env.find? name).map (partsOf env)).getD []
    let calls := loose.filter fun call => parts.any (·.getUsedConstants.contains call)
    unless calls.isEmpty do
      plan.report .outside name s!"{(← writtenAs name).1.eraseMacroScopes} runs {calls}, which no law calls" "so the \
        program may do what nothing states or tests" "Do it in plain Lean or through what a law of an `Outside` calls, \
        or have the owner add a law of it with samples"

def Challenge.judge (challenge : Challenge) (plan : Plan) : Checks (Array Bool) := do
  for (module, _) in plan.files do readModule plan challenge.natives (challenge.stated.map (·.name)) module
  challenge.readCalls plan
  challenge.stated.mapM (isDone plan challenge.env)

def listing (title : String) (problems : Array (Rule × String)) : Array String :=
  let lines := ((problems.map ("  " ++ ·.2)).qsort (· < ·)).eraseReps
  if lines.isEmpty then #[] else #[s!"{title}: {lines.size}"] ++ lines

public def _root_.main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let dir := args.headD ""
  let plan : Plan ← IO.ofExcept (Json.parse (← IO.FS.readFile s!"{dir}/plan.json") >>= fromJson?)
  if let [_, module, outside, law] := args then
    plan.runLaw module.toName outside.toName law.toNat!
    return 0
  let (challenge, stated) ← inModule plan.challenge (Challenge.read plan dir)
  IO.FS.writeFile s!"{dir}/solver.json" (challenge.solverConfig plan).pretty
  let (done, found) ← inModule plan.solution (challenge.judge plan)
  let (pending, errors) := (stated ++ found).partition (·.1 == .pending)
  IO.println ("\n".intercalate (listing "Errors" errors ++ listing "Pending" pending ++ #[s!"Done: {done.count true} \
    of {challenge.stated.size}"] ++ challenge.assumed.push s!"Trusted: {plan.packages.toList}").toList)
  return if !errors.isEmpty then 1 else if !pending.isEmpty then 2 else 0

end SoftwareChallenge
