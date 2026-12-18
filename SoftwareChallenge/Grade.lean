import Lean.Data.Json
import SoftwareChallenge.Problem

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

def rejections : List (String × String × String) := [
  ("kernel rejected the solution", "Lean's kernel rejects a proof that the build accepted",
    "Prove it without `debug.skipKernelTC` or `Lean.addDecl`"),
  ("Challenge and solution theorem statement do not match", "the solution states a theorem otherwise than the challenge",
    "State it exactly as the challenge does"),
  ("Challenge and solution constant kind don't match", "the solution declares a target as another kind of constant",
    "Declare it as the challenge does"),
  ("Const not found in solution", "the solution does not declare a target of the challenge",
    "Declare it in the solution module or a module it imports"),
  ("Const does not match between challenge and target", "the solution defines a constant otherwise than the challenge",
    "Define it exactly as the challenge does"),
  ("Solution constant is not a definition", "the solution declares a hole as something other than a definition",
    "Declare the hole as a `def`"),
  ("Solution constant is not a theorem", "the solution declares a theorem target as something other than a theorem",
    "Declare it as a `theorem`"),
  ("Illegal axiom detected", "a proof uses an axiom other than the standard ones",
    "Prove it without that axiom")]

def rejection? (code : UInt32) (output : String) : Option (String × String) :=
  if code != 1 || output.contains "bwrap:" || output.contains "PANIC" then none
  else (rejections.find? (output.contains ·.1)).map (·.2)

def coveredRoots : List String := ["/home", "/root", "/run", "/tmp", "/var"]

def components (path : String) : List String := (path.splitOn "/").filter fun part => !part.isEmpty && part != "."

def within (path root : String) : Bool := (components root).isPrefixOf (components path)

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
  again : String
  amended : String
  baseRef : String
  fixRef : String
  checkoutFix : String
  merge : String
  stamp : String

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
  overridden : Bool
  override : Json

def Dependency.parse (entry : Json) : Except String Dependency := do
  let name ← entry.getObjValAs? String "name"
  let real ← entry.getObjValAs? String "real"
  let field := fun (key fallback : String) => (entry.getObjValAs? String key).toOption.getD fallback
  return { name, real, overridden := (entry.getObjValAs? Bool "overridden").toOption.getD false
           override := Json.mkObj [("type", "path"), ("scope", field "scope" ""), ("name", name),
             ("manifestFile", field "manifestFile" "lake-manifest.json"), ("inherited", false), ("dir", real),
             ("copy", false), ("configFile", field "configFile" "lakefile.lean")] }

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
      passes in {base}, commit, {context.merge}."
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
  let base := context.base
  let candidate := context.candidate
  let packagePrefix := firstLine (← output "git" #["rev-parse", "--show-prefix"] base).stdout
  let agent := components packagePrefix ++ (components facts.challenge).dropLast
  if (← unowned context agent #["HEAD", candidate]).isEmpty then return packagePrefix
  let mergeBase := firstLine (← output "git" #["merge-base", "HEAD", candidate] base).stdout
  let files ← unowned context agent #[mergeBase, candidate]
  if files.isEmpty then
    stop .refuse s!"refused: {context.baseRef} changed files other than {facts.agent "Solution.lean"} and \
      {facts.agent "Solution"}/ after \
      {candidate} branched from it, so {candidate} solves an older statement. To grade it against this one, \
      {context.merge}."
  let restore := " ".intercalate (files.toList.map fun file => quoted s!":(top,literal){file}")
  let changed : Problem := {
    rule := .owned, place := s!"{files[0]?.getD facts.challenge}:1", next := s!"lake exe grade {context.fixRef}"
    what := s!"{candidate} changes {", ".intercalate files.toList}"
    why := s!"which only the owner may change, since the agent writes only {facts.agent "Solution.lean"} and the .lean \
      files under {facts.agent "Solution"}/, so {candidate} solves another challenge or runs other code"
    fix := s!"Restore them on {context.fixRef} (`{context.checkoutFix} && git restore --source={context.baseRef} \
      --staged --worktree -- {restore} && git commit -m 'Restore the owned files' && git checkout {context.baseRef}`)" }
  stop .refuse ("refused: " ++ changed.render)

def dependenciesStage (context : Context) (facts : BaseFacts) : Judge Unit := do
  let hidden := facts.dependencies.filter fun dependency => coveredRoots.any (within dependency.real ·)
  if hidden.isEmpty then return
  let base ← IO.FS.realPath context.base
  stop .cannotJudge <| "\n".intercalate <| hidden.toList.map fun dependency =>
    let fix := if within dependency.real base.toString then
        s!"Clone the repository of {context.base} into a directory outside those, run `lake build` in the clone, \
          then run `lake exe grade {context.candidate}` there"
      else if dependency.overridden then
        s!"In {context.base / ".lake" / "package-overrides.json"}, set the `dir` of {dependency.name} to a directory \
          outside those, or delete its entry, run `lake build`, {context.again}"
      else s!"In lakefile.lean, require {dependency.name} from git or from a directory outside those, run \
        `lake build`, and commit, {context.again}"
    s!"cannot judge: the comparator's sandbox hides package {dependency.name} at {dependency.real}, because it \
      mounts empty directories over /home, /root, /run, /tmp, and /var, so `lake comparator` cannot build \
      {context.candidate}. {fix}."

def worktreeStage (context : Context) (packagePrefix : String) (facts : BaseFacts) : Judge FilePath := do
  IO.FS.createDirAll context.scratch
  unless (← run "git" #["worktree", "add", "--detach", context.worktree.toString, context.candidate]
      context.base) == 0 do
    stop .cannotJudge s!"cannot judge: `git worktree add` cannot check out {context.candidate} at \
      {context.worktree}, as printed above. Run `git worktree prune` in {context.base}, {context.again}."
  let checkout := context.worktree / packagePrefix
  IO.FS.createDirAll (checkout / ".lake")
  let overrides := Json.mkObj [("version", "1.3.0"), ("packages", toJson (facts.dependencies.map (·.override)))]
  IO.FS.writeFile (checkout / ".lake" / "package-overrides.json") overrides.pretty
  return checkout

def stepStage (context : Context) (checkout : FilePath) (step : String) : Judge Unit := do
  match ← run context.lake #[step] checkout with
  | 0 => return
  | 3 => stop .cannotJudge s!"cannot judge: `lake {step}` stopped in {checkout} before judging, as printed \
      above, so grade cannot tell whether {context.candidate} is right. Run `lake {step}` in a checkout of \
      {context.candidate} to see the cause, fix it there, {context.amended}."
  | _ => stop .refuse s!"refused: `lake {step}` fails on {context.candidate}, as printed above. Fix each \
      problem it reports in {context.candidate} as it says, {context.amended}."

def comparatorRun (context : Context) (config : String) (dir : FilePath) : IO IO.Process.Output := do
  IO.FS.createDirAll context.scratch
  IO.FS.writeFile context.configFile config
  let attempt := output context.lake #["comparator", "--config", context.configFile.toString] dir
  let mut out ← attempt
  for _ in [0:3] do
    unless out.exitCode != 0 && (out.stdout ++ out.stderr).contains "bwrap: Can't bind mount" do break
    IO.sleep 20000
    out ← attempt
  IO.print out.stdout
  (← IO.getStdout).flush
  IO.eprint out.stderr
  return out

def solverStage (context : Context) (checkout : FilePath) (facts : BaseFacts) : Judge Unit := do
  let out ← comparatorRun context facts.solver checkout
  if out.exitCode == 0 then return
  match rejection? out.exitCode (out.stdout ++ "\n" ++ out.stderr) with
  | some (reason, remedy) =>
    stop .refuse s!"refused: `lake comparator` rejects {context.candidate}, as printed above, because \
      {reason}. {remedy} in {facts.agent "Solution.lean"} or a module under {facts.agent "Solution"}/, \
      {context.amended}."
  | none =>
    stop .cannotJudge s!"cannot judge: `lake comparator` exited {out.exitCode} without a verdict, as \
      printed above, so grade cannot tell whether {context.candidate} is right. Run `lake comparator --config \
      .lake/build/softwareChallenge/solver.json` in a checkout of {context.candidate} to see the cause, such as \
      `bwrap` permissions or a build failure in its sandbox, fix it there, {context.again}."

def judge (context : Context) : Judge Unit := do
  guarded context "git status" (commitStage context)
  let facts ← guarded context "lake lint -- statement" (statementStage context)
  let packagePrefix ← guarded context "git diff" (ownedStage context facts)
  guarded context "lake lint -- statement" (dependenciesStage context facts)
  let checkout ← guarded context "git worktree add" (worktreeStage context packagePrefix facts)
  for step in ["build", "lint"] do
    guarded context s!"lake {step}" (stepStage context checkout step)
  guarded context "lake comparator" (solverStage context checkout facts)

def clean (context : Context) : IO Unit := do
  discard <| output "git" #["worktree", "remove", "--force", context.worktree.toString] context.base
  if ← context.worktree.pathExists then IO.FS.removeDirAll context.worktree
  if ← context.configFile.pathExists then IO.FS.removeFile context.configFile

def grade (candidate : String) : IO UInt32 := do
  let base ← IO.currentDir
  let branch := firstLine (← output "git" #["rev-parse", "--abbrev-ref", "HEAD"] base).stdout
  let short := firstLine (← output "git" #["rev-parse", "--short", "HEAD"] base).stdout
  let baseRef := if branch == "HEAD" then short else branch
  let isBranch := (← output "git" #["rev-parse", "--verify", "--quiet", s!"refs/heads/{candidate}"] base).exitCode == 0
  let shortCandidate := firstLine (← output "git" #["rev-parse", "--short", s!"{candidate}^\{commit}"] base).stdout
  let fixRef := if isBranch then candidate else s!"fix-{shortCandidate}"
  let checkoutFix := if isBranch then s!"git checkout {candidate}" else s!"git switch -c {fixRef} {candidate}"
  let again := s!"then run `lake exe grade {candidate}`"
  let context : Context := {
    lake := (← IO.getEnv "LAKE").getD "lake", base, candidate, again, baseRef, fixRef, checkoutFix
    amended := if isBranch then again
      else s!"commit the fix on a branch (`{checkoutFix}`), then run `lake exe grade {fixRef}`"
    merge := s!"merge {baseRef} into {fixRef} (`{checkoutFix} && git merge {baseRef} && git checkout {baseRef}`), \
      then run `lake exe grade {fixRef}`"
    stamp := s!"{← IO.monoNanosNow}-{← IO.Process.getPID}" }
  match ← try (judge context).run finally clean context with
  | .ok () =>
    IO.println s!"accepted: {candidate} proves every target that {base} states, and passes `lake build`, \
      `lake lint` and `lake comparator`."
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
