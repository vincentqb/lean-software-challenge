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
import Lean.Meta.Transform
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

def reportAt (breaks : Name) (place what fix : String) : CoreM Unit :=
  log s!"{place}: {what}. {fix}. [{breaks.getString!}]" (if breaks == ``Accepted.proved then .warning else .error)

def Plan.report (plan : Plan) (breaks name : Name) (what fix : String) : CoreM Unit := do
  let module := moduleOf (← getEnv) name
  reportAt breaks s!"{plan.files.getD module module.toString}:{(← writtenAs name).2}" what fix

def standardAxioms : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]

def axiomsOf (name : Name) : CoreM (Array Name) := do
  return (← collectAxioms name).filter (!standardAxioms.contains ·)

def isLeans (env : Environment) (name : Name) : Bool := [`Init, `Std, `Lean].contains (moduleOf env name).getRoot

def isOutside (info : ConstantInfo) : Bool := info.type.isAppOf ``Outside

def partsOf (env : Environment) (name : Name) : List Expr :=
  let swap := ((Compiler.CSimp.ext.getState env).map.find? name).map (mkConst ·.toDeclName)
  swap.toList ++ match env.find? name with
  | some info@(.defnInfo { value, .. }) => if isOutside info then [] else [value]
  | some (.opaqueInfo { value, .. }) => value :: ((env.find? (name.str "_unsafe_rec")).bind (·.value?)).toList
  | some (.inductInfo { ctors, .. }) => (ctors.filterMap env.find?).map (·.type)
  | _ => []

partial def reached (env : Environment) (seen : NameSet) (part : Expr) : NameSet :=
  part.getUsedConstants.foldl (init := seen) fun seen name =>
    if seen.contains name then seen else (partsOf env name).foldl (reached env) (seen.insert name)

def returnsIn (monads : List Name) (info : ConstantInfo) : Bool := monads.any info.type.getForallBody.isAppOf

def isSwapped (env : Environment) (name : Name) : Bool :=
  isExtern env name || (Compiler.getImplementedBy? env name).any (![name.str "_impl", name.str "_override"].contains ·)

def nativesOf (env : Environment) (part : Expr) : List Name :=
  (reached env {} part).toList.filter fun name => if !isLeans env name then isSwapped env name else
    (env.find? name).any fun info => info matches .opaqueInfo _ && returnsIn [``IO, ``BaseIO, ``ST] info

def promiseOf? (type : Expr) : Option (Expr × Expr × Expr) :=
  match type.getAppFnArgs with
  | (kind, #[_, outside, promise, main]) =>
    if [``Outside.Keeps, ``Outside.Always].contains kind && main.isConstOf `main then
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
  others : Nat := 0
  deriving ToJson, FromJson

def shownIn (dir : System.FilePath) : IO String := do
  let shown ← ["stdout", "stderr"].filterMapM fun (name : String) => do
    let text := (((String.fromUTF8? (← IO.FS.readBinFile (dir / name))).getD "").takeEnd 300).toString
    return if text.isEmpty then none else some s!"{name} {text.quote}"
  return if shown.isEmpty then "" else s!", with {" and ".intercalate shown}"

def runAsChild (library program : String) (module name : Name) (index : Nat) : IO Unit := do
  loadDynlib library
  let (checks, _) ← inModule module (checksOf program name)
  let others := checks.length - 1
  let (labels, checks) := checks[index]!.unzip
  let dir := (← IO.currentDir) / ".."
  let tell := fun outcomes => IO.FS.writeFile (dir / "report") (toJson { labels, outcomes, others : Samples }).compress
  let mut outcomes := []
  tell outcomes
  for check in checks do
    outcomes := outcomes ++ [← try check; pure "" catch error => pure s!"fails: {error}{← shownIn dir}"]
    tell outcomes

def Plan.runInChild (plan : Plan) (module name : Name) (index : Nat) : IO Samples := do
  let command := "LEAN_BACKTRACE=0 prlimit --fsize=1000000000 timeout -vs KILL 120 \"$0\" \"$@\" \
    < ../stdin >> ../stdout 2>> ../stderr; code=$?; chmod -R u+rwx .; exit $code"
  try IO.FS.withTempDir fun dir => do
    IO.FS.createDir (dir / Shell.place)
    IO.FS.writeFile (dir / "stdin") ""
    IO.FS.writeFile (dir / "report") (toJson ({} : Samples)).compress
    let args := [(← IO.appPath).toString, plan.library, plan.program, toString module, toString name, toString index]
    let child ← IO.Process.spawn { cmd := "unshare", args := Outside.alone command args, cwd := dir / Shell.place }
    let code ← child.wait
    let run : Samples ← readJson (dir / "report")
    if code == 0 && run.outcomes.length == run.labels.length then return run
    let ended := s!"ends the process with code {code}{← shownIn dir}"
    return { run with outcomes := run.outcomes.take (run.labels.length - 1) ++ [ended] }
  catch error => return { outcomes := [s!"stops `lake lint`: {error}"] }

def unseen : Name → Option String
  | ``Lean.Order.fix => "partial_fixpoint"
  | .str _ last => if last.endsWith "!" || ["panic", "dbg"].any (last.startsWith ·) then last else none
  | _ => none

def swapOf (plan : Plan) (info : ConstantInfo) : CoreM (Option String) := do
  let env ← getEnv
  let name := info.name
  let agents := plan.isAgent (moduleOf env name)
  let isNative := !agents && info matches .opaqueInfo _ && returnsIn [``IO, ``BaseIO] info
  if isSwapped env name && !isNative then return "extern`, `implemented_by` or `unsafe"
  if (getExportNameFor? env name).isSome then return "export"
  let result := info.type.getForallBody
  let judged := agents && info matches .defnInfo _ && !result.isProp
  let others := info.getUsedConstantsAsSet.toList.filter fun used => !plan.files.contains (moduleOf env used)
  if let some word := (others.filterMap unseen).find? (judged || ·.startsWith "dbg") then return word
  if isIOUnitInitFn env name || hasInitAttr env name then return "initialize"
  if !Compiler.hasCSimpAttribute env name then return none
  return if !agents && info.isTheorem && (← axiomsOf name).isEmpty then none else "csimp"

def judgeCode (plan : Plan) (stated : List ConstantInfo) : CoreM Unit := do
  let env ← getEnv
  let swaps := (Compiler.CSimp.ext.getState env).thmNames.toList.filter (!isLeans env ·)
  for info in plan.declared env ++ swaps.filterMap env.find? do
    let module := moduleOf env info.name
    let name := (← writtenAs info.name).1.eraseMacroScopes
    if let some swap ← swapOf plan info then
      plan.report ``Accepted.plain info.name s!"{name} uses `{swap}`"
        "Write it in plain, total Lean, or have the owner declare it in `IO` with a law"
    if info.getUsedConstantsAsSet.contains ``sorryAx && !stated.any (·.name == name) then
      plan.report (if plan.isAgent module then ``Accepted.proved else ``Accepted.promised) info.name
        s!"{name} uses `sorry`" s!"Finish it, delete it, or have the owner state it in {plan.challenge}"

partial def lawsIn (list : Expr) : MetaM (Option (List (Name × Expr))) := do
  match (← whnf list).getAppFnArgs with
  | (``List.nil, _) => return some []
  | (``List.cons, #[_, law, laws]) => do
    let (``Law.mk, #[_, _, _, call, _, _, _, _]) := (← whnf law).getAppFnArgs | return none
    let call ← transform call fun part => return .continue (← whnfR part)
    return (← lawsIn laws).map ((law.getAppFn.constName, call) :: ·)
  | _ => return none

partial def callsIn (call : Expr) (opens : List Expr := []) : MetaM (List Expr × Expr) := do
  match (← whnfR call).getAppFnArgs with
  | (``Bind.bind, #[_, _, _, _, first, next]) => callsIn (next.beta #[mkConst ``Unit.unit]) (first :: opens)
  | _ => return (opens, call)

def judgeSamples (plan : Plan) (breaks name : Name) (what : String) (runs : List Samples) (fix : String) :
    CoreM Unit := do
  let labels := runs.flatMap (·.labels)
  let (held, failed) := (runs.flatMap fun run => run.labels.zip run.outcomes).partition (·.2.isEmpty)
  if labels.isEmpty then plan.report breaks name s!"{what} has no sample" "Add one"
  for (sample, stops) in failed.take 3 do plan.report breaks name s!"{sample} of {what} {stops}" fix
  logInfo s!"  {what} holds at {held.length} of {labels.length} samples"

def testLaws (plan : Plan) (outside : Name) : MetaM (List Name) := do
  let env ← getEnv
  let some laws ← lawsIn (← mkAppM ``Outside.laws #[.const outside []])
    | plan.report ``Accepted.tested outside s!"{outside} computes its laws" "Write them as a list of laws"
      return []
  let (opens, calls) := (← laws.mapM (callsIn ·.2)).unzip
  let opened := (opens.flatten.flatMap (nativesOf env)).eraseDups
  let natives := (calls.flatMap (nativesOf env) ++ opened).filter (!isLeans env ·)
  for native in natives do
    if natives.count native > 1 then
      plan.report ``Accepted.tested native s!"{outside} has more than one law about {native}" "Make them one"
  let runs ← laws.mapIdxM fun index _ => IO.asTask (plan.runInChild (moduleOf env outside) outside index)
  for ((law, call), run) in laws.zip runs do
    if (nativesOf env call).isEmpty then
      plan.report ``Accepted.tested outside s!"law {law} of {outside} calls only Lean" "State it as a theorem"
    judgeSamples plan ``Accepted.tested outside s!"law {law} of {outside}" [← ofExcept run.get]
      "Correct the C, the law or the sample"
  return natives

structure Challenge where
  env : Environment
  stated : List ConstantInfo
  described : List Name

def isStated : ConstantInfo → Bool
  | .defnInfo { value, .. } => value.getLambdaBody.isAppOf ``sorryAx
  | .thmInfo { value, .. } => value.hasSorry
  | _ => false

def judgeChallenge (plan : Plan) : MetaM Challenge := do
  let env ← getEnv
  let top := s!"{plan.files.getD plan.challenge ""}:1"
  let stated := (plan.declared env).filter fun info => moduleOf env info.name == plan.challenge && isStated info
  judgeCode plan stated
  for module in env.header.moduleNames.filter plan.isAgent do
    reportAt ``Accepted.promised top s!"{plan.challenge} reaches {module}" "Import no file of the agent"
  unless stated.any (promiseOf? ·.type |>.isSome) do
    reportAt ``Accepted.promised top s!"{plan.challenge} does not say how main ends for every input"
      "State a public theorem `outside.Keeps promise main`, with `Always` if it may never end or must survive a kill"
  for info in stated do
    if let some native := (nativesOf env info.type).find? (env.find? · matches some (.opaqueInfo _)) then
      plan.report ``Accepted.tested info.name s!"{info.name} assumes something of {native} by itself"
        "Make it a law of a `def outside : Outside …`"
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
    let here ← found.mapM fun info => return s!"the {keywordOf env info} {← shown info.type}"
    withEnv challenge do
      plan.report ``Accepted.proved name s!"{name} is {here.getD "undeclared"} in {plan.solution}"
        s!"Declare {keyword} {name} : {← shown target.type}, public, with the imports, `open`s and options of \
          {plan.challenge}"
    return false
  if let some extra := (← axiomsOf name)[0]? then
    plan.report ``Accepted.proved name s!"{name} uses {privateToUserName extra}" s!"Use only {standardAxioms.toList}"
    return false
  return true

def tryMain (plan : Plan) (headline : ConstantInfo) : MetaM Unit := do
  let some (_, promise, _) := promiseOf? headline.type | return
  let what := s!"promise {← ppExpr promise}"
  let ready := ((← getEnv).find? headline.name).any (·.type == headline.type)
  if !ready || (← headline.type.getUsedConstants.flatMapM (axiomsOf ·)).contains ``sorryAx then
    logInfo s!"  {what} is tried once main is written"
    return
  let first ← plan.runInChild plan.solution headline.name 0
  let others ← (List.range first.others).mapM fun index =>
    IO.asTask (plan.runInChild plan.solution headline.name (index + 1))
  judgeSamples plan ``Accepted.tried headline.name what (first :: (← others.mapM fun run => IO.ofExcept run.get))
    "Correct main, or have the owner correct the promise, its `fails` or `leaves`, a sample, a law or the C"

def judgeSolution (plan : Plan) (challenge : Challenge) : MetaM Nat := do
  let env ← getEnv
  judgeCode plan challenge.stated
  let done ← challenge.stated.filterM (isDone plan challenge.env)
  challenge.stated.forM (tryMain plan)
  let runs := reached env {} (.const `main [])
  unless runs.contains ``sorryAx do
    for native in challenge.described.filter (!runs.contains ·) do
      plan.report ``Accepted.linked native s!"main never mentions {native}" "Call it, or have the owner delete it"
  for native in (nativesOf env (.const `main [])).filter (!isLeans env ·) do
    unless challenge.described.contains native do
      plan.report ``Accepted.plain native s!"main mentions {native}, which has no law" "Have the owner give it one"
  let holesAndNatives := challenge.stated.filter (!·.isTheorem) ++ (plan.declared env).filter (isExtern env ·.name)
  logInfo s!"Not mentioned by main: {(holesAndNatives.filter (!runs.contains ·.name)).map (·.name)}"
  return done.length

def listing (title : String) (problems : List String) : List String :=
  let lines := (problems.map ("  " ++ ·)).mergeSort.eraseReps
  s!"{title}: {lines.length}" :: lines

public def _root_.main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  if let [library, program, module, name, index] := args then
    runAsChild library program module.toName name.toName index.toNat!
    return 0
  let apart ← IO.Process.output { cmd := "unshare", args := Outside.alone "true" [] }
  unless apart.exitCode == 0 do
    throw (.userError s!"this machine does not let `lake lint` run a program apart: {apart.stderr}")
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
