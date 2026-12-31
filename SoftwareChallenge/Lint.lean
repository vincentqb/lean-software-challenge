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
import SoftwareChallenge.Contract
import SoftwareChallenge.Shell

namespace SoftwareChallenge

open Lean Meta Package

structure Plan where
  challenge : Name
  solution : Name
  files : NameMap String
  packages : List String
  library : String
  program : String
  deriving FromJson

def Plan.isAgent (plan : Plan) (module : Name) : Bool := plan.solution.isPrefixOf module

def readJson {α : Type} [FromJson α] (file : System.FilePath) : IO α := do
  IO.ofExcept (Json.parse (← IO.FS.readFile file) >>= fromJson?)

def inModule {α : Type} (module : Name) (action : MetaM α) : IO (α × List Message) := do
  unsafe enableInitializersExecution
  let env ← importModules #[{ module }] {} (loadExts := true)
  let (result, state) ← (action.run' {} {}).toIO { fileName := "", fileMap := default } { env }
  return (result, state.messages.toList)

def moduleOf (env : Environment) (name : Name) : Name :=
  ((env.getModuleIdxFor? name).map (env.header.moduleNames[·.toNat]!)).getD env.mainModule

def writtenAs : Name → CoreM (Name × Nat)
  | .anonymous => return (.anonymous, 0)
  | name@(.str outer _) | name@(.num outer _) => do
    let ranges := (← findDeclarationRangesCore? name) <|> (← findDeclarationRangesCore? (privateToUserName name))
    if let some found := ranges then return (privateToUserName name, found.selectionRange.pos.line) else writtenAs outer

def Plan.declared (plan : Plan) (env : Environment) : List ConstantInfo :=
  (env.header.moduleNames.zip env.header.moduleData).toList.flatMap fun (module, data) =>
    if plan.files.contains module then data.constants.toList else []

def reportAt (breaks : Name) (place what why fix : String) : CoreM Unit :=
  log s!"{place}: {what}, {why}. {fix}, then run `lake lint`. [{breaks.getString!}]"
    (if breaks == ``Accepted.proved then .warning else .error)

def Plan.report (plan : Plan) (breaks name : Name) (what why fix : String) : CoreM Unit := do
  let module := moduleOf (← getEnv) name
  reportAt breaks s!"{plan.files.getD module module.toString}:{(← writtenAs name).2}" what why fix

def standardAxioms : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]

def axiomsOf (name : Name) : CoreM (Array Name) := do
  return (← collectAxioms name).filter (!standardAxioms.contains ·)

def isLeans (env : Environment) (name : Name) : Bool := [`Init, `Std, `Lean].contains (moduleOf env name).getRoot

def isOutside (info : ConstantInfo) : Bool := info.type.isAppOf ``Outside

def partsOf (env : Environment) (name : Name) : List Expr :=
  match env.find? name with
  | some info@(.defnInfo { value, .. }) => if isOutside info then [] else [value]
  | some (.opaqueInfo { value, .. }) => value :: ((env.find? (name.str "_unsafe_rec")).bind (·.value?)).toList
  | some (.inductInfo { ctors, .. }) => (ctors.filterMap env.find?).map (·.type)
  | _ => []

partial def reached (env : Environment) (seen : NameSet) (part : Expr) : NameSet :=
  part.getUsedConstants.foldl (init := seen) fun seen name =>
    if seen.contains name then seen else (partsOf env name).foldl (reached env) (seen.insert name)

def returnsIn (monads : List Name) (info : ConstantInfo) : Bool := monads.any info.type.getForallBody.isAppOf

def nativesOf (env : Environment) (part : Expr) : List Name :=
  (reached env {} part).toList.filter fun name =>
    !env.contains (name.str "_unsafe_rec") && (env.find? name).any fun info => info matches .opaqueInfo _ &&
      if isLeans env name then returnsIn [``IO, ``BaseIO, ``ST] info
      else isExtern env name || (Compiler.getImplementedBy? env name).isSome

def promiseOf? (type : Expr) : Option (Expr × Expr × Expr) :=
  match type.getAppFnArgs with
  | (kind, #[_, outside, promise, main]) =>
    if [``Outside.Keeps, ``Outside.Always].contains kind && main.eta.isConstOf `main then
      some (outside, promise, toExpr (kind == ``Outside.Always)) else none
  | _ => none

def checksOf (program : String) (name : Name) : MetaM (List (List (String × IO Unit))) := unsafe do
  let checks ← match promiseOf? (← getConstInfo name).type with
    | some (outside, promise, lasting) => mkAppM ``Outside.trials #[outside, promise, lasting, toExpr program]
    | none => mkAppM ``Outside.checks #[.const name []]
  evalExpr (List (List (String × IO Unit))) (← inferType checks) checks

structure Samples where
  labels : List String := ["start"]
  outcomes : List String := []
  deriving ToJson, FromJson

def shownIn (dir : System.FilePath) : IO String := do
  let shown ← ["stdout", "stderr"].filterMapM fun (name : String) => do
    let text := (((String.fromUTF8? (← IO.FS.readBinFile (dir / name))).getD "").takeEnd 300).toString
    return if text.isEmpty then none else some s!"{name} {text.quote}"
  return if shown.isEmpty then "" else s!", with {" and ".intercalate shown}"

def runAsChild (library program : String) (module name : Name) (index : Nat) : IO Unit := do
  loadDynlib library
  let (checks, _) ← inModule module (checksOf program name)
  let (labels, checks) := checks[index]!.unzip
  let dir := (← IO.currentDir) / ".."
  let tell := fun outcomes => IO.FS.writeFile (dir / "report") (toJson { labels, outcomes : Samples }).compress
  let mut outcomes := []
  tell outcomes
  for check in checks do
    outcomes := outcomes ++ [← try check; pure "" catch error => pure s!"fails: {error}{← shownIn dir}"]
    tell outcomes

def Plan.runInChild (plan : Plan) (module name : Name) (index : Nat) : IO Samples := do
  let command := "prlimit --core=1 --pid $$ 2>/dev/null; prlimit --fsize=1000000000 timeout -vs KILL 120 \"$0\" \"$@\" \
    < ../stdin >> ../stdout 2>> ../stderr; code=$?; chmod -R u+rwx .; exit $code"
  try IO.FS.withTempDir fun dir => do
    IO.FS.createDir (dir / Shell.place)
    IO.FS.writeFile (dir / "stdin") ""
    IO.FS.writeFile (dir / "report") (toJson ({} : Samples)).compress
    let child ← IO.Process.spawn { cmd := "sh", cwd := dir / Shell.place, args := #["-c", command,
      (← IO.appPath).toString, plan.library, plan.program, toString module, toString name, toString index] }
    let code ← child.wait
    let run : Samples ← readJson (dir / "report")
    if code == 0 && run.outcomes.length == run.labels.length then return run
    return { run with outcomes := run.outcomes.take (run.labels.length - 1) ++ [s!"ends the process with code {code} \
      (137 after 120 s: what it runs may never return, or all samples together are too slow, so take fewer or smaller \
      ones, and make each constant that they use a function of `Unit`, as the program computes constants at every \
      start){← shownIn dir}"] }
  catch error => return { outcomes := [s!"stops `lake lint`: {error}"] }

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
  let others := info.getUsedConstantsAsSet.toList.filter fun used => !plan.files.contains (moduleOf env used)
  if let some word := (others.filterMap unseen).find? (judged || ·.startsWith "dbg") then return word
  if isIOUnitInitFn env name || hasInitAttr env name then return "initialize"
  if !Compiler.hasCSimpAttribute env name then return none
  return if !agents && info.isTheorem && (← axiomsOf name).isEmpty then none else "csimp"

def judgeCode (plan : Plan) (stated : List ConstantInfo) : CoreM Unit := do
  let env ← getEnv
  for info in plan.declared env do
    let module := moduleOf env info.name
    let name := (← writtenAs info.name).1.eraseMacroScopes
    if let some swap ← swapOf plan info then
      plan.report ``Accepted.plain info.name s!"{name} uses `{swap}`" "so the program may run code that its proofs are \
        not about, print what they do not see, or never return" "Write it in plain Lean, with `xs[i]?` for `xs[i]!` \
        and by hand if it is derived, or have the owner declare it as an `@[extern \"…\"] opaque` in `IO` or `BaseIO` \
        that a law of an `Outside` calls"
    if info.getUsedConstantsAsSet.contains ``sorryAx && !stated.any (·.name == name) then
      plan.report (if plan.isAgent module then ``Accepted.proved else ``Accepted.promised) info.name s!"{name} of \
        {module} uses `sorry`" "so a target may rest on it, or the program stop at it" s!"Finish it or delete it, or \
          have the owner state it in {plan.challenge}, as a public theorem or `def f : T := sorry`"

partial def lawsIn (list : Expr) : MetaM (Option (List (Name × Expr))) := do
  match (← whnf list).getAppFnArgs with
  | (``List.nil, _) => return some []
  | (``List.cons, #[_, law, laws]) => do
    let (``Law.mk, #[_, _, _, call, _, _, _, _]) := (← whnf law).getAppFnArgs | return none
    return (← lawsIn laws).map ((law.getAppFn.constName, call) :: ·)
  | _ => return none

partial def callsIn (call : Expr) (opens : List Expr := []) : MetaM (List Expr × Expr) := do
  match (← whnfR call).getAppFnArgs with
  | (``Bind.bind, #[_, _, _, _, first, next]) => callsIn (next.beta #[mkConst ``Unit.unit]) (first :: opens)
  | _ => return (opens, call)

def judgeSamples (plan : Plan) (breaks name : Name) (what : String) (run : Samples) (fix : String) : CoreM Unit := do
  if run.labels.isEmpty then
    plan.report breaks name s!"{what} has no sample" "so nothing tests it" "Add to its `samples` inputs, each with a \
      state before the call"
  for (sample, stops) in ((run.labels.zip run.outcomes).filter (!·.2.isEmpty)).take 3 do
    plan.report breaks name s!"{sample} of {what} {stops}"
      "so what the challenge says is false of the program or untested" s!"Correct {fix}"
  logInfo s!"  {what} holds at {run.outcomes.count ""} of {run.labels.length} samples"

def testLaws (plan : Plan) (outside : Name) : MetaM (List Name) := do
  let env ← getEnv
  let some laws ← lawsIn (← mkAppM ``Outside.laws #[.const outside []])
    | plan.report ``Accepted.tested outside s!"{outside} computes its laws" "so `lake lint` cannot read what they call"
        "Write them as a list of laws"
      return []
  let (opens, calls) := (← laws.mapM (callsIn ·.2)).unzip
  let opened := (opens.flatten.flatMap (nativesOf env)).eraseDups
  let natives := (calls.flatMap (nativesOf env) ++ opened).filter (!isLeans env ·)
  for native in natives do
    if natives.count native > 1 then
      plan.report ``Accepted.tested native s!"{outside} assumes more than one thing of {native}" "so its laws may \
        contradict each other, and prove anything" s!"State all that it assumes of {native} in one law"
  let runs ← laws.mapIdxM fun index _ => IO.asTask (plan.runInChild (moduleOf env outside) outside index)
  for ((law, call), run) in laws.zip runs do
    if (nativesOf env call).isEmpty then
      plan.report ``Accepted.tested outside s!"law {law} of {outside} calls nothing outside Lean" "so it assumes what \
        you can prove" "State it as a theorem"
    judgeSamples plan ``Accepted.tested outside s!"law {law} of {outside}" (← ofExcept run.get) s!"what the law calls \
      or opens first, what it allows, the sample, `set`, `look`, the `default` of `own`, or what runs at start, or \
      import {moduleOf env outside} in {plan.solution}"
  return natives

structure Challenge where
  env : Environment
  stated : List ConstantInfo
  described : List Name

def isStated (info : ConstantInfo) : Bool := !isPrivateName info.name && match info with
  | .defnInfo { value, .. } => value.getLambdaBody.isAppOf ``sorryAx
  | .thmInfo { value, .. } => value.hasSorry
  | _ => false

def judgeChallenge (plan : Plan) : MetaM Challenge := do
  let env ← getEnv
  let top := s!"{plan.files.getD plan.challenge ""}:1"
  let stated := (plan.declared env).filter fun info => moduleOf env info.name == plan.challenge && isStated info
  judgeCode plan stated
  for module in env.header.moduleNames.filter plan.isAgent do
    reportAt ``Accepted.promised top s!"{plan.challenge} imports {module}, directly or not" "so the agent may change \
      the statement that it solves" s!"Delete the import, or move what the challenge needs out of {plan.solution}"
  unless stated.any (promiseOf? ·.type |>.isSome) do
    reportAt ``Accepted.promised top s!"{plan.challenge} does not say how main ends for every input" "so the program \
      may do anything where it is silent" "State `def main (args : List String) : IO UInt32 := sorry` and `theorem … : \
      outside.Keeps promise main := by sorry` there, or `outside.Always …` if main may never end, under `public \
      section`, over a `def promise : Promise …` of an owner's module"
  for info in stated do
    if let some native := (nativesOf env info.type).head? then
      plan.report ``Accepted.tested info.name s!"{info.name} assumes something of {native} by itself" "so nothing \
        tests it" "Assume it as a `Law` with samples in the `laws` of a `def outside : Outside …` of an owner's module"
  let outsidesOf := fun info : ConstantInfo =>
    (reached env {} info.type).toList.filter fun name => (env.find? name).any isOutside
  let described ← (stated.flatMap outsidesOf).eraseDups.flatMapM fun outside => do
    logInfo s!"Assume {outside}: {(stated.filter (outsidesOf · |>.contains outside)).map (·.name)}"
    testLaws plan outside
  return { env, stated, described }

def solverConfig (plan : Plan) (challenge : Challenge) : Json :=
  let (headlines, holes) := challenge.stated.partition (·.isTheorem)
  Json.mkObj [("challenge_module", toJson plan.challenge), ("solution_module", toJson plan.solution),
    ("theorem_names", toJson (headlines.map (·.name))), ("definition_names", toJson (holes.map (·.name))),
    ("permitted_axioms", toJson standardAxioms)]

def keywordOf (env : Environment) : ConstantInfo → String
  | .defnInfo info => if isNoncomputable env info.name then "noncomputable def" else "def"
  | .thmInfo _ => "theorem"
  | _ => "opaque or partial def"

def isDone (plan : Plan) (challenge : Environment) (target : ConstantInfo) : MetaM Bool := do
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

def tryMain (plan : Plan) (headline : ConstantInfo) : MetaM Unit := do
  let some (_, promise, _) := promiseOf? headline.type | return
  let what := s!"promise {← ppExpr promise}"
  let ready := ((← getEnv).find? headline.name).any (·.type == headline.type)
  if !ready || (← headline.type.getUsedConstants.flatMapM (axiomsOf ·)).contains ``sorryAx then
    logInfo s!"  {what} is not tried before main is done"
    return
  judgeSamples plan ``Accepted.tried headline.name what (← plan.runInChild plan.solution headline.name 0) "main, or \
    have the owner say in the promise exactly how main ends and in `leaves` what it leaves open, or correct the \
    sample, the law or the C that main relies on"

def judgeSolution (plan : Plan) (challenge : Challenge) : MetaM Nat := do
  let env ← getEnv
  judgeCode plan challenge.stated
  let done ← challenge.stated.filterM (isDone plan challenge.env)
  challenge.stated.forM (tryMain plan)
  let runs := reached env {} (.const `main [])
  unless runs.contains ``sorryAx do
    for native in challenge.described.filter (!runs.contains ·) do
      plan.report ``Accepted.linked native s!"main never runs {native}" "so the program does without what a law of the \
        challenge describes" "Call it from main, or have the owner delete it with its law"
  let holesAndNatives := challenge.stated.filter (!·.isTheorem) ++ (plan.declared env).filter (isExtern env ·.name)
  logInfo s!"Not run by main: {(holesAndNatives.filter (!runs.contains ·.name)).map (·.name)}"
  return done.length

def listing (title : String) (problems : List String) : List String :=
  let lines := (problems.map ("  " ++ ·)).mergeSort.eraseReps
  s!"{title}: {lines.length}" :: lines

public def _root_.main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  if let [library, program, module, name, index] := args then
    runAsChild library program module.toName name.toName index.toNat!
    return 0
  let dir := args.headD ""
  let plan : Plan ← readJson s!"{dir}/plan.json"
  let (challenge, said) ← inModule plan.challenge (judgeChallenge plan)
  IO.FS.writeFile s!"{dir}/solver.json" (solverConfig plan challenge).pretty
  let (done, found) ← inModule plan.solution (judgeSolution plan challenge)
  let texts := fun severity => ((said ++ found).filter (·.severity == severity)).mapM (·.data.toString)
  let (errors, pending, facts) := (← texts .error, ← texts .warning, ← texts .information)
  (listing "Errors" errors ++ listing "Pending" pending ++ s!"Done: {done} of {challenge.stated.length}" :: facts ++
    [s!"Trusted: {plan.packages} and, of each run, SoftwareChallenge.Package.Trusted"]).forM (IO.println ·)
  return if !errors.isEmpty then 1 else if !pending.isEmpty then 2 else 0

end SoftwareChallenge
