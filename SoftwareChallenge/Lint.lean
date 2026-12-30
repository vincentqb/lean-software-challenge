module

import Lean.Compiler.CSimpAttr
import Lean.Compiler.ExportAttr
import Lean.Compiler.ExternAttr
import Lean.Compiler.ImplementedByAttr
import Lean.Compiler.InitAttr
import Lean.Compiler.NoncomputableAttr
import Lean.LoadDynlib
import Lean.Meta.AppBuilder
import Lean.Meta.Eval
import Lean.Meta.WHNF
import SoftwareChallenge.Contract
import SoftwareChallenge.Shell

namespace SoftwareChallenge

open Lean Elab Meta Package

structure Plan where
  challenge : Name
  files : Array (Name × String)
  packages : Array String
  library : String
  program : String
  deriving FromJson

def Plan.fileOf (plan : Plan) (module : Name) : String := (plan.files.toList.lookup module).getD module.toString

def Plan.solution (plan : Plan) : Name := plan.challenge.getPrefix ++ `Solution

def Plan.isAgent (plan : Plan) (module : Name) : Bool := plan.solution.isPrefixOf module

abbrev Checks := StateRefT (Array (Name × String)) MetaM

def inModule {α : Type} (module : Name) (checks : Checks α) : IO (α × Array (Name × String)) := do
  unsafe enableInitializersExecution
  let env ← importModules #[{ module }] {} (loadExts := true)
  return (← ((checks.run #[]).run' {} {}).toIO { fileName := "", fileMap := default } { env }).1

def moduleOf (env : Environment) (name : Name) : Name :=
  ((env.getModuleIdxFor? name).map (env.header.moduleNames[·.toNat]!)).getD env.mainModule

def writtenAs : Name → CoreM (Name × Nat)
  | .anonymous => return (.anonymous, 0)
  | name@(.str outer _) | name@(.num outer _) => do
    let ranges := (← findDeclarationRangesCore? name) <|> (← findDeclarationRangesCore? (privateToUserName name))
    if let some found := ranges then return (privateToUserName name, found.selectionRange.pos.line) else writtenAs outer

def declaredIn (module : Name) : CoreM (Array ConstantInfo) := do
  let env ← getEnv
  let some index := env.getModuleIdx? module | return #[]
  return env.header.moduleData[index.toNat]!.constNames.filterMap env.find?

def reportAt (breaks : Name) (place what why fix : String) : Checks Unit :=
  modify (·.push (breaks, s!"{place}: {what}, {why}. {fix}, then run `lake lint`. [{breaks.getString!}]"))

def Plan.report (plan : Plan) (breaks name : Name) (what why fix : String) : Checks Unit := do
  reportAt breaks s!"{plan.fileOf (moduleOf (← getEnv) name)}:{(← writtenAs name).2}" what why fix

def standardAxioms : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]

def axiomsOf (name : Name) : CoreM (Array Name) := do
  return (← collectAxioms name).filter (!standardAxioms.contains ·)

def isLeans (env : Environment) (name : Name) : Bool := [`Init, `Std, `Lean].contains (moduleOf env name).getRoot

def isOutside (info : ConstantInfo) : Bool := info.type.isAppOf ``Outside

def partsOf (env : Environment) (info : ConstantInfo) : List Expr :=
  match info with
  | .defnInfo { value, .. } => if isOutside info then [] else [value]
  | .opaqueInfo { value, .. } => value :: ((env.find? (info.name.str "_unsafe_rec")).bind (·.value?)).toList
  | .inductInfo { ctors, .. } => (ctors.filterMap env.find?).map (·.type)
  | _ => []

partial def reached (env : Environment) (part : Expr) (seen : NameSet := {}) : NameSet :=
  part.getUsedConstants.foldl (init := seen) fun seen name =>
    if seen.contains name then seen else
      (((env.find? name).map (partsOf env)).getD []).foldl (fun seen part => reached env part seen) (seen.insert name)

def returnsIn (monads : List Name) (info : ConstantInfo) : Bool := monads.any info.type.getForallBody.isAppOf

def nativesOf (env : Environment) (part : Expr) : List Name :=
  (reached env part).toList.filter fun name =>
    !env.contains (name.str "_unsafe_rec") && (env.find? name).any fun info => info matches .opaqueInfo _ &&
      if isLeans env name then returnsIn [``IO, ``BaseIO, ``ST] info
      else isExtern env name || (Compiler.getImplementedBy? env name).isSome

def promiseOf? (type : Expr) : Option (Expr × Expr) :=
  match type.getAppFnArgs with
  | (``Outside.Keeps, #[_, outside, promise, main]) =>
    if main.eta.isConstOf `main then some (outside, promise) else none
  | _ => none

def Plan.checksOf (plan : Plan) (name : Name) : MetaM (List (List (String × IO Unit))) := unsafe do
  let checks ← match promiseOf? (← getConstInfo name).type with
    | some (outside, promise) => mkAppM ``Outside.trials #[outside, promise, toExpr plan.program]
    | none => mkAppM ``Outside.checks #[.const name []]
  withOptions (·.setBool `interpreter.prefer_native true) do
    evalExpr (List (List (String × IO Unit))) (← inferType checks) checks (checkMeta := false)

def shownIn (dir : System.FilePath) : IO String := do
  let shown ← ["stdout", "stderr"].filterMapM fun (name : String) => do
    let text := (((String.fromUTF8? (← IO.FS.readBinFile (dir / name))).getD "").takeEnd 300).toString
    return if text.isEmpty then none else some s!"{name} {text.quote}"
  return if shown.isEmpty then "" else s!", with {" and ".intercalate shown}"

def Plan.runChecks (plan : Plan) (module name : Name) (index : Nat) : IO Unit := do
  loadDynlib plan.library
  let (checks, _) ← inModule module (plan.checksOf name)
  let (labels, checks) := checks[index]!.unzip
  let dir := (← IO.currentDir) / ".."
  let tell := fun found => IO.FS.writeFile (dir / "report") (toJson (labels, found)).compress
  let mut found := #[]
  tell found
  for check in checks do
    let stops ← match ← check.toBaseIO with
      | .ok () => pure ""
      | .error error => do pure s!"fails: {error}{← shownIn dir}"
    found := found.push stops
    tell found

def reportOf (args : Array String) : IO (List String × List String) := do
  let command := "ulimit -c 0; timeout -vs KILL 120 \"$0\" \"$@\" < ../stdin >> ../stdout 2>> ../stderr; code=$?; \
    chmod -R u+rwx .; exit $code"
  try IO.FS.withTempDir fun dir => do
    IO.FS.createDir (dir / Shell.place)
    for (file, text) in [("stdin", ""), ("report", "[[\"start\"], []]")] do IO.FS.writeFile (dir / file) text
    let child ← IO.Process.spawn { cmd := "sh", cwd := dir / Shell.place, args := #["-c", command,
      (← IO.appPath).toString] ++ args }
    let code ← child.wait
    let (labels, found) : List String × List String ←
      IO.ofExcept (Json.parse (← IO.FS.readFile (dir / "report")) >>= fromJson?)
    if code == 0 && found.length == labels.length then return (labels, found)
    return (labels, found.take (labels.length - 1) ++ [s!"ends the process with code {code} (137 after 120 s: what it \
      runs may never return, or all samples together are too slow, so take fewer or smaller ones, and make each \
      constant that they use a function of `Unit`, as the program computes constants at every start){← shownIn dir}"])
  catch error => return (["start"], [s!"stops `lake lint`: {error}"])

def unseen : Name → Option String
  | ``Lean.Order.fix => "partial_fixpoint"
  | .str _ last => if last.endsWith "!" || ["panic", "dbg"].any (last.startsWith ·) then last else none
  | _ => none

def swapOf (plan : Plan) (info : ConstantInfo) : CoreM (Option String) := do
  let env ← getEnv
  let name := info.name
  let agents := plan.isAgent (moduleOf env name)
  let leanMade := #[name.str "_impl", name.str "_override"]
  if (Compiler.getImplementedBy? env name).any (!leanMade.contains ·) then return "implemented_by` or `unsafe"
  let described := !agents && info matches .opaqueInfo _ && returnsIn [``IO, ``BaseIO] info
  if isExtern env name && !described then return "extern"
  if agents && (getExportNameFor? env name).isSome then return "export"
  let result := info.type.getForallBody
  let judged := agents && info matches .defnInfo _ && !result.isProp && !result.getAppFn.isBVar
  let others := info.getUsedConstantsAsSet.toList.filter fun used => !plan.files.any (·.1 == moduleOf env used)
  if let some word := (others.filterMap unseen).find? (judged || ·.startsWith "dbg") then return word
  if isIOUnitInitFn env name || hasInitAttr env name then return "initialize"
  if !Compiler.hasCSimpAttribute env name then return none
  return if !agents && info.isTheorem && (← axiomsOf name).isEmpty then none else "csimp"

def readModule (plan : Plan) (stated : Array Name) (module : Name) : Checks Unit := do
  for info in ← declaredIn module do
    let name := (← writtenAs info.name).1.eraseMacroScopes
    if let some swap ← swapOf plan info then
      plan.report ``Accepted.plain info.name s!"{name} uses `{swap}`" "so the program may run code that its proofs are \
        not about, print what they do not see, or never return" "Write it in plain Lean, with `xs[i]?` for `xs[i]!` \
        and by hand if it is derived, or have the owner declare it as an `@[extern \"…\"] opaque` in `IO` or `BaseIO` \
        that a law of an `Outside` calls"
    if info.getUsedConstantsAsSet.contains ``sorryAx && !stated.contains name then
      plan.report (if plan.isAgent module then ``Accepted.proved else ``Accepted.promised) info.name s!"{name} of \
        {module} uses `sorry`" "so a target may rest on it, or the program stop at it" s!"Finish it or delete it, or \
          have the owner state it in {plan.challenge}, as a public theorem or `def f : T := sorry`"

def isHole : ConstantInfo → Bool
  | .defnInfo info => info.value.getLambdaBody.isAppOf ``sorryAx
  | _ => false

def isHeadline (info : ConstantInfo) : Bool := info.isTheorem && (info.value? (allowOpaque := true)).any (·.hasSorry)

def keywordOf (env : Environment) : ConstantInfo → String
  | .defnInfo info => if isNoncomputable env info.name then "noncomputable def" else "def"
  | .thmInfo _ => "theorem"
  | _ => "opaque or partial def"

partial def lawsIn (list : Expr) : MetaM (Option (List (Name × Array Expr))) := do
  match (← whnf list).getAppFnArgs with
  | (``List.nil, _) => return some []
  | (``List.cons, #[_, law, laws]) => do
    let (``Law.mk, parts) := (← whnf law).getAppFnArgs | return none
    let parts ← parts.mapM whnfR
    return (← lawsIn laws).map ((law.getAppFn.constName, parts) :: ·)
  | _ => return none

partial def callsIn (call : Expr) : MetaM (List Expr) := do
  match (← whnfCore call).getAppFnArgs with
  | (``Bind.bind, #[_, _, _, _, opens, next]) => return (← callsIn (next.beta #[mkConst ``Unit.unit])) ++ [opens]
  | _ => return [call]

def Plan.judgeRun (plan : Plan) (breaks name : Name) (what : String) (run : List String × List String)
    (fix : String) : Checks String := do
  let (labels, found) := run
  if labels.isEmpty then
    plan.report breaks name s!"{what} has no sample" "so nothing tests it" "Add to its `samples` inputs, each with a \
      state before the call"
  for (sample, stops) in ((labels.zip found).filter (!·.2.isEmpty)).take 3 do
    plan.report breaks name s!"{sample} of {what} {stops}"
      "so what the challenge says is false of the program or untested" s!"Correct {fix}"
  return s!"  {what} holds at {found.count ""} of {labels.length} samples"

def testLaws (plan : Plan) (dir : String) (outside : Name) : Checks (List Name × List String) := do
  let env ← getEnv
  let failed := plan.report ``Accepted.tested outside
  let some laws ← lawsIn (← mkAppM ``Outside.laws #[.const outside []])
    | failed s!"{outside} computes its laws" "so `lake lint` cannot read what they call" "Write them as a list of laws"
      return ([], [])
  let calls ← laws.mapM fun (_, law) => callsIn law[3]!
  let nativesIn := fun calls : List Expr => (calls.flatMap (nativesOf env)).eraseDups.filter (!isLeans env ·)
  let natives := calls.flatMap (nativesIn <| ·.take 1) ++ nativesIn (calls.flatMap (·.drop 1))
  let described := natives.eraseDups
  for native in described do
    if natives.count native > 1 then
      plan.report ``Accepted.tested native s!"{outside} assumes more than one thing of {native}" "so its laws may \
        contradict each other, and prove anything" s!"State all that it assumes of {native} in one law"
  let runs ← (List.range laws.length).mapM fun index =>
    IO.asTask (reportOf #[dir, toString (moduleOf env outside), toString outside, toString index])
  return (described, ← (laws.zip runs).mapM fun ((law, parts), run) => do
    if (nativesOf env parts[3]!).isEmpty then
      failed s!"law {law} of {outside} calls nothing outside Lean" "so it assumes what you can prove" "State it as a \
        theorem"
    plan.judgeRun ``Accepted.tested outside s!"law {law} of {outside}" (← ofExcept run.get) s!"what the law calls or \
      opens first, what it allows, the sample, `set`, `look`, the `default` of `own`, or what runs at start, or import \
      {moduleOf env outside} in {plan.solution}")

structure Challenge where
  env : Environment
  stated : Array ConstantInfo
  described : List Name
  assumed : List String

def Challenge.read (plan : Plan) (dir : String) : Checks Challenge := do
  let env ← getEnv
  let file := plan.fileOf plan.challenge
  let stated := (← declaredIn plan.challenge).filter fun info =>
    !isPrivateName info.name && (isHole info || isHeadline info)
  for (module, _) in plan.files do
    if plan.isAgent module && (env.getModuleIdx? module).isSome then
      reportAt ``Accepted.promised s!"{file}:1" s!"{plan.challenge} imports {module}, directly or not" "so the agent \
        may change the statement that it solves" s!"Delete the import, or move what the challenge needs out of \
        {plan.solution}"
    readModule plan (stated.map (·.name)) module
  unless stated.any (promiseOf? ·.type |>.isSome) do
    reportAt ``Accepted.promised s!"{file}:1" s!"{plan.challenge} does not say how main ends for every input" "so the \
      program may do anything where it is silent" "State `def main (args : List String) : IO UInt32 := sorry` and \
      `theorem … : outside.Keeps promise main := by sorry` there, under `public section`, over a `def promise : \
      Promise …` of an owner's module"
  for info in stated do
    if let some native := (nativesOf env info.type)[0]? then
      plan.report ``Accepted.tested info.name s!"{info.name} assumes something of {native} by itself" "so nothing \
        tests it" "Assume it as a `Law` with samples in the `laws` of a `def outside : Outside …` of an owner's module"
  let outsidesOf := fun info : ConstantInfo =>
    ((reached env info.type).toList.filterMap env.find?).filter isOutside |>.map (·.name)
  let tested ← (stated.toList.flatMap outsidesOf).eraseDups.mapM fun outside => do
    let users := (stated.filter (outsidesOf · |>.contains outside)).map (·.name)
    return (← testLaws plan dir outside).map id (s!"Assume {outside}: {users.toList}" :: ·)
  return { env, stated, described := (tested.flatMap (·.1)).eraseDups, assumed := tested.flatMap (·.2) }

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
      plan.report ``Accepted.proved name s!"{name} is {here.getD "undeclared"} in {plan.solution}" s!"so what \
        {plan.challenge} states is not proved or computed yet" s!"Declare {keyword} {name} : {stated} in \
        {plan.solution} or a module under it that it imports, under `public section` if that file starts with \
        `module`, with the imports, `universe`s, `open`s and options of {plan.challenge}, or have the owner write \
        there each instance that the code needs, since Lean drops a `variable` that `sorry` does not use"
    return false
  if let some extra := (← axiomsOf name)[0]? then
    plan.report ``Accepted.proved name s!"{name} uses {privateToUserName extra}" "so it is not proved or computed yet"
      "Finish it and what it relies on with proofs and definitions over propext, Classical.choice and Quot.sound only"
    return false
  return true

def tryMain (plan : Plan) (dir : String) (headline : ConstantInfo) : Checks (Option String) := do
  let some (_, promise) := promiseOf? headline.type | return none
  let what := s!"promise {← ppExpr promise}"
  let ready := ((← getEnv).find? headline.name).any (·.type == headline.type)
  let runs := headline.type.getUsedConstants.allM fun name => return !(← axiomsOf name).contains ``sorryAx
  if !ready || !(← runs) then return s!"  {what} is not tried before main is done"
  return some (← plan.judgeRun ``Accepted.tried headline.name what
    (← reportOf #[dir, toString plan.solution, toString headline.name, "0"]) "main, or have the owner say in the \
      promise exactly how main ends and in `leaves` what it leaves open, or correct the sample, the law or the C that \
      main relies on")

def Challenge.judge (challenge : Challenge) (plan : Plan) (dir : String) : Checks (Array Bool × List String) := do
  let env ← getEnv
  for (module, _) in plan.files do readModule plan (challenge.stated.map (·.name)) module
  let done ← challenge.stated.mapM (isDone plan challenge.env)
  let tried ← challenge.stated.toList.filterMapM (tryMain plan dir)
  let runs := reached env (.const `main [])
  unless runs.contains ``sorryAx do
    for native in challenge.described.filter (!runs.contains ·) do
      plan.report ``Accepted.linked native s!"main never runs {native}" "so the program does without what a law of the \
        challenge describes" "Call it from main, or have the owner delete it with its law"
  let natives := (← plan.files.flatMapM (declaredIn ·.1)).filter (isExtern env ·.name)
  let apart := (challenge.stated.filter isHole ++ natives).filter (!runs.contains ·.name)
  return (done, tried ++ [s!"Not run by main: {(apart.map (·.name)).toList}"])

def listing (title : String) (problems : Array (Name × String)) : List String :=
  let lines := ((problems.map ("  " ++ ·.2)).qsort (· < ·)).eraseReps
  if lines.isEmpty then [] else s!"{title}: {lines.size}" :: lines.toList

public def _root_.main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let dir := args.headD ""
  let plan : Plan ← IO.ofExcept (Json.parse (← IO.FS.readFile s!"{dir}/plan.json") >>= fromJson?)
  if let [_, module, name, index] := args then
    plan.runChecks module.toName name.toName index.toNat!
    return 0
  let (challenge, stated) ← inModule plan.challenge (Challenge.read plan dir)
  IO.FS.writeFile s!"{dir}/solver.json" (challenge.solverConfig plan).pretty
  let ((done, tried), found) ← inModule plan.solution (challenge.judge plan dir)
  let (pending, errors) := (stated ++ found).partition (·.1 == ``Accepted.proved)
  IO.println ("\n".intercalate (listing "Errors" errors ++ listing "Pending" pending ++ [s!"Done: {done.count true} of \
    {challenge.stated.size}"] ++ challenge.assumed ++ tried ++ [s!"Trusted: {plan.packages.toList} and, of each run, \
    SoftwareChallenge.Package.Trusted"]))
  return if !errors.isEmpty then 1 else if !pending.isEmpty then 2 else 0

end SoftwareChallenge
