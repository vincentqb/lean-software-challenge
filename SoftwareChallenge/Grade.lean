import Lean.Data.Json
import SoftwareChallenge.Contract

namespace SoftwareChallenge.Grade

open Lean System

inductive Verdict where
  | refuse | cannotJudge

def Verdict.code : Verdict → UInt32
  | .refuse => 1
  | .cannotJudge => 3

structure Observation where
  verdict : Verdict
  detail : String

def components (path : String) : List String := (path.splitOn "/").filter fun part => !part.isEmpty && part != "."

def run (cmd : String) (args : Array String) (cwd : FilePath) : IO UInt32 := do
  (← IO.Process.spawn { cmd, args, cwd := some cwd }).wait

def output (cmd : String) (args : Array String) (cwd : FilePath) : IO IO.Process.Output :=
  IO.Process.output { cmd, args, cwd := some cwd }

def firstLine (text : String) : String := ((text.splitOn "\n").headD "").trimAscii.toString

def quoted (word : String) : String := "'" ++ word.replace "'" "'\\''" ++ "'"

structure Context where
  lake : String
  base : FilePath
  candidate : String
  baseRef : String
  fixRef : String
  stamp : String

def Context.again (context : Context) : String := s!"then run `lake exe grade {context.candidate}`"

def Context.amended (context : Context) : String :=
  s!"commit the fix on {context.fixRef} (`git switch -C {context.fixRef} {context.candidate}`), then run \
    `lake exe grade {context.fixRef}`"

def Context.scratch (context : Context) : FilePath := context.base / ".lake" / "grade"

def Context.worktree (context : Context) : FilePath := context.scratch / context.stamp

def Context.configFile (context : Context) : FilePath := context.scratch / s!"{context.stamp}.json"

abbrev Judge := ExceptT Observation IO

def stop {α : Type} (verdict : Verdict) (detail : String) : Judge α :=
  throw { verdict, detail }

def guarded {α : Type} (context : Context) (command : String) (action : Judge α) : Judge α :=
  ExceptT.mk do
    try action.run
    catch error => return .error { verdict := .cannotJudge, detail := s!"cannot judge: grade's \
      `{command}` stage failed with `{error}`, so grade cannot tell whether {context.candidate} is right. Run \
      `{command}` in {context.base} to see the cause, fix it there, {context.again}." }

structure Dependency where
  name : String
  real : String
  override : Json

def Dependency.parse (entry : Json) : Except String Dependency := do
  let name ← entry.getObjValAs? String "name"
  let real ← entry.getObjValAs? String "real"
  let field := fun (key fallback : String) => (entry.getObjValAs? String key).toOption.getD fallback
  return { name, real
           override := Json.mkObj [("type", "path"), ("scope", field "scope" ""), ("name", name),
             ("manifestFile", field "manifestFile" "lake-manifest.json"), ("inherited", false),
             ("dir", s!".lake/packages/{name}"), ("copy", false), ("configFile", field "configFile" "lakefile.lean")] }

structure BaseFacts where
  solver : String
  challenge : String
  dependencies : Array Dependency

def BaseFacts.agent (facts : BaseFacts) (file : String) : String :=
  "/".intercalate ((components facts.challenge).dropLast ++ [file])

def commitStage (context : Context) : Judge Unit := do
  unless (← output "git" #["rev-parse", "--show-toplevel"] context.base).exitCode == 0 do
    stop .cannotJudge s!"cannot judge: {context.base} is not in a git repository, so grade cannot compare \
      the candidate's files with it. Run `lake exe grade {context.candidate}` from a git checkout of the base."
  unless (← output "git" #["rev-parse", "--verify", "--quiet", s!"{context.candidate}^\{commit}"] context.base).exitCode
      == 0 do
    stop .cannotJudge s!"cannot judge: {context.candidate} names no commit of the repository at \
      {context.base}, so grade cannot check it out. Pass a commit or branch of that repository, as in \
      `lake exe grade HEAD`."
  let status ← output "git" #["status", "--porcelain"] context.base
  unless status.exitCode == 0 && status.stdout.isEmpty do
    discard <| run "git" #["status", "--short"] context.base
    stop .cannotJudge s!"cannot judge: the checkout at {context.base} has the changes listed above that are not \
      committed, so no commit holds the statement grade would check. Commit or remove them, {context.again}."

def readJson (path : FilePath) : IO (Except String Json) := do
  unless ← path.pathExists do return .error s!"{path} is missing"
  return Json.parse (← IO.FS.readFile path)

def statementStage (context : Context) : Judge BaseFacts := do
  let base := context.base
  let steps := base / ".lake" / "build" / "softwareChallenge"
  for file in ["solver.json", "statement.json"] do
    if ← (steps / file).pathExists then IO.FS.removeFile (steps / file)
  unless (← run context.lake #["lint", "--", "statement"] base) == 0 do
    stop .cannotJudge s!"cannot judge: `lake lint -- statement` fails in {base}, as printed above, so it states \
      no challenge to grade {context.candidate} against. Fix each error there as it says until `lake lint -- statement` \
      passes in {base}, commit, {context.again}."
  let read ← (["solver.json", "statement.json"] : List String).mapM fun (file : String) => readJson (steps / file)
  let facts : Except String BaseFacts := do
    let [solver, described] ← read.mapM id | throw "a step file is missing"
    Except.mapError (s!"{steps} lacks what grade reads ({·})") do
      return { solver := solver.compress
               challenge := ← (← described.getObjVal? "challenge").getObjValAs? String "file"
               dependencies := ← (← described.getObjValAs? (Array Json) "packages").mapM Dependency.parse }
  match facts with
  | .ok facts => return facts
  | .error problem => stop .cannotJudge s!"cannot judge: {problem}, so grade has no statement to compare \
      {context.candidate} with. Set `lintDriver := \"software_challenge/lint\"` in lakefile.lean and run \
      `lake lint -- statement` in {base}, {context.again}."

def isSolution (agent : List String) (path : String) : Bool :=
  agent.isPrefixOf (components path) && match (components path).drop agent.length with
    | ["Solution.lean"] => true
    | "Solution" :: rest => rest.getLast?.any (·.endsWith ".lean")
    | _ => false

def unowned (context : Context) (agent : List String) (revisions : Array String) : Judge (Array String) := do
  let out ← output "git" (#["diff", "--name-only", "-z", "--no-renames"] ++ revisions) context.base
  unless out.exitCode == 0 do
    stop .cannotJudge s!"cannot judge: `git diff {" ".intercalate revisions.toList}` fails in {context.base}, as \
      printed above, so grade cannot tell which files {context.candidate} changes. Fix what git reports, {context.again}."
  return ((out.stdout.splitOn "\x00").filter fun path => !path.isEmpty && !isSolution agent path).toArray

def ownedStage (context : Context) (facts : BaseFacts) : Judge String := do
  let packagePrefix := firstLine (← output "git" #["rev-parse", "--show-prefix"] context.base).stdout
  let agent := components packagePrefix ++ (components facts.challenge).dropLast
  let files ← unowned context agent #["HEAD", context.candidate]
  if files.isEmpty then return packagePrefix
  let restore := " ".intercalate (files.toList.map fun file => quoted s!":(top,literal){file}")
  let changed : Problem := {
    rule := .owned, place := s!"{files[0]!}:1", next := s!"lake exe grade {context.fixRef}"
    what := s!"{context.candidate} differs from {context.baseRef} in {", ".intercalate files.toList}"
    why := s!"which only the owner may change, since the agent writes only {facts.agent "Solution.lean"} and the .lean \
      files under {facts.agent "Solution"}/, so {context.candidate} solves another challenge or runs other code"
    fix := s!"Take them from {context.baseRef} (`git switch -C {context.fixRef} {context.candidate} && git restore \
      --source={context.baseRef} --staged --worktree -- {restore} && git commit -m 'Take the owned files from \
      {context.baseRef}' && git checkout -`)" }
  stop .refuse ("refused: " ++ changed.render)

def worktreeStage (context : Context) (packagePrefix : String) (facts : BaseFacts) : Judge FilePath := do
  IO.FS.createDirAll context.scratch
  unless (← run "git" #["worktree", "add", "--detach", context.worktree.toString, context.candidate]
      context.base) == 0 do
    stop .cannotJudge s!"cannot judge: `git worktree add` cannot check out {context.candidate} at \
      {context.worktree}, as printed above. Run `git worktree prune` in {context.base}, {context.again}."
  let checkout := context.worktree / packagePrefix
  IO.FS.createDirAll (checkout / ".lake" / "packages")
  for dependency in facts.dependencies do
    unless (← run "cp" #["-a", "--reflink=auto", dependency.real, s!".lake/packages/{dependency.name}"] checkout) == 0 do
      stop .cannotJudge s!"cannot judge: `cp` cannot copy package {dependency.name} from {dependency.real} into \
        {checkout / ".lake" / "packages"}, as printed above, so `lake comparator` has no build of it to check \
        {context.candidate} with. Fix what `cp` reports, such as a full disk, {context.again}."
  let overrides := Json.mkObj [("version", "1.3.0"), ("packages", toJson (facts.dependencies.map (·.override)))]
  IO.FS.writeFile (checkout / ".lake" / "package-overrides.json") overrides.pretty
  return checkout

def lintStage (context : Context) (checkout : FilePath) : Judge Unit := do
  match ← run context.lake #["lint"] checkout with
  | 0 => return
  | 3 => stop .cannotJudge s!"cannot judge: `lake lint` stopped in {checkout} before judging, as printed \
      above, so grade cannot tell whether {context.candidate} is right. Run `lake lint` in a checkout of \
      {context.candidate} to see the cause, fix it there, {context.amended}."
  | _ => stop .refuse s!"refused: `lake lint` fails on {context.candidate}, as printed above. Fix each \
      problem it reports in {context.candidate} as it says, {context.amended}."

def refusedSteps : List String := ["build_solution", "compare_statements", "check_axioms"]

def stepOutput (step : Json) : String :=
  let field := fun (path : List String) => ((path.foldlM (fun (json : Json) key => json.getObjVal? key) step).bind
    (·.getStr?)).toOption.getD ""
  field ["output", "str", "string"] ++ field ["output", "proc", "stdout"] ++ field ["output", "proc", "stderr"]

def failedStep? (report : Json) : Option (String × String) :=
  let named := fun (json : Json) => ((json.getObj?).toOption.map (·.toList)).getD []
  let kernels := (named ((report.getObjVal? "kernel_reports").toOption.getD .null)).map fun (kernel, step) =>
    (s!"{kernel} kernel", step)
  ((named report ++ kernels).find? fun (_, step) => (step.getObjValAs? String "judgement").toOption == some "failure").map
    fun (name, step) => (name, stepOutput step)

def comparatorStage (context : Context) (checkout : FilePath) (facts : BaseFacts) : Judge Unit := do
  IO.FS.writeFile context.configFile facts.solver
  let out ← output context.lake #["comparator", "--json", "--config", context.configFile.toString] checkout
  if out.exitCode == 0 then return
  let report := (Json.parse out.stdout >>= (·.getObjVal? "report")).toOption
  let (step, text) := (report.bind failedStep?).getD ("start", out.stdout ++ out.stderr)
  IO.eprintln text
  if refusedSteps.contains step || step.endsWith " kernel" then
    stop .refuse s!"refused: `lake comparator` rejects {context.candidate} at its {step} step. Fix it in \
      {facts.agent "Solution.lean"} or a module under {facts.agent "Solution"}/, {context.amended}."
  stop .cannotJudge s!"cannot judge: `lake comparator` failed at its {step} step, so grade cannot tell whether \
    {context.candidate} is right. Run `lake comparator --config .lake/build/softwareChallenge/solver.json` in a \
    checkout of {context.candidate} to see the cause, such as `bwrap` permissions, fix it there, {context.again}."

def judge (context : Context) : Judge Unit := do
  guarded context "git status" (commitStage context)
  let facts ← guarded context "lake lint -- statement" (statementStage context)
  let packagePrefix ← guarded context "git diff" (ownedStage context facts)
  let checkout ← guarded context "git worktree add" (worktreeStage context packagePrefix facts)
  guarded context "lake comparator" (comparatorStage context checkout facts)
  guarded context "lake lint" (lintStage context checkout)

def clean (context : Context) : IO Unit := do
  discard <| output "git" #["worktree", "remove", "--force", context.worktree.toString] context.base
  if ← context.worktree.pathExists then IO.FS.removeDirAll context.worktree
  if ← context.configFile.pathExists then IO.FS.removeFile context.configFile

def grade (candidate : String) : IO UInt32 := do
  let base ← IO.currentDir
  let branch := firstLine (← output "git" #["rev-parse", "--abbrev-ref", "HEAD"] base).stdout
  let short := firstLine (← output "git" #["rev-parse", "--short", "HEAD"] base).stdout
  let shortCandidate := firstLine (← output "git" #["rev-parse", "--short", s!"{candidate}^\{commit}"] base).stdout
  let context : Context := {
    lake := (← IO.getEnv "LAKE").getD "lake", base, candidate, baseRef := if branch == "HEAD" then short else branch
    fixRef := s!"fix-{shortCandidate}", stamp := s!"{← IO.monoNanosNow}-{← IO.Process.getPID}" }
  match ← try (judge context).run finally clean context with
  | .ok () =>
    IO.println s!"accepted: {candidate} proves every target that {base} states, and passes `lake lint` and \
      `lake comparator`."
    return 0
  | .error stopped =>
    IO.eprintln stopped.detail
    return stopped.verdict.code

end SoftwareChallenge.Grade

def main : List String → IO UInt32
  | [candidate] => do
    try SoftwareChallenge.Grade.grade candidate
    catch error =>
      IO.eprintln s!"cannot judge: grade stopped on `{error}` while it set up or removed its checkout of {candidate}, \
        so it cannot tell whether {candidate} is right. Make `git` and `lake` run in this directory, then run `lake \
        exe grade {candidate}`."
      return 3
  | _ => do
    IO.eprintln "usage: `lake exe grade <commit>` judges the candidate commit against this checkout's statement, \
      and exits 0 to accept, 1 to refuse, and 3 when it cannot judge."
    return 3
