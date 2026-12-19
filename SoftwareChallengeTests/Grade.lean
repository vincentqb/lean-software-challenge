import SoftwareChallengeTests.Lint

namespace SoftwareChallengeTests

open SoftwareChallenge

def stub : List Edit := [.write solution "module\n"]

def solved (context : Context) : IO (List Edit) := do
  return [.write solution (← IO.FS.readFile (context.lsc / "Examples" / "ConstantFolding" / solution))]

def Edit.under (dir : String) : Edit → Edit
  | .replace file old new => .replace s!"{dir}/{file}" old new
  | .write file text => .write s!"{dir}/{file}" text
  | .remove file => .remove s!"{dir}/{file}"

def gradeRun (context : Context) : Check String := do
  let repo := context.dir "nested"
  let dir := repo / "package"
  templateCopy context.lsc dir (stub ++
    [.write "ConstantFolding/Lemmas.lean" "module\n\npublic import ConstantFolding\n"])
  let candidate := (← solved context) ++ [.write "ConstantFolding/Solution/Basic.lean"
    "module\n\npublic import ConstantFolding.Lemmas\n", .replace solution "public import ConstantFolding\n"
    "public import ConstantFolding.Solution.Basic\n", .replace vocabulary "end ConstantFolding"
    "theorem eval_lit (env : Nat → Nat) (n : Nat) : eval env (.lit n) = n := rfl\n\nend ConstantFolding"]
  committed repo (candidate.map (Edit.under "package") ++
    [.write "other/ConstantFolding/Solution.lean" "theorem outside : True := trivial\n"])
  let sha := (← gitIn repo #["rev-parse", "candidate"]).output.trimAscii.toString
  let fixRef := s!"fix-{(← gitIn repo #["rev-parse", "--short", "candidate"]).output.trimAscii}"
  let refused ← step dir #["exe", "grade", sha] 1 [s!"(`git switch -c {fixRef} {sha} && ",
    s!"then run `lake exe grade {fixRef}`", "changes other/ConstantFolding/Solution.lean, package/ConstantFolding.lean"]
  for setting in [#["user.name", "lsc-test"], #["user.email", "lsc-test@localhost"], #["commit.gpgsign", "false"]] do
    discard <| gitIn repo (#["config"] ++ setting)
  let restore := (((refused.splitOn "(`").getLastD "").splitOn "`)").headD ""
  let restored ← runIn dir "sh" #["-c", restore]
  ExceptT.mk (pure (expect restored s!"`{restore}` in {dir}" 0 []))
  let graded ← step dir #["exe", "grade", fixRef] 0 [s!"accepted: {fixRef}"]
  return ((graded.splitOn "\n").find? (·.startsWith "accepted:")).getD ""

def candidatesRun (context : Context) : Check Unit := do
  let dir := context.dir "candidates"
  let built := context.dir "built"
  templateCopy context.lsc dir []
  if ← built.pathExists then IO.FS.removeFile built
  for (candidate, says) in [
      ([Edit.replace solution "normal (fold e) = true :=\n  normal_fold e" "normal (fold e) = true :=\n  normal_fold"],
        "refused: `lake lint` fails on candidate"),
      ([.replace solution "end ConstantFolding" s!"initialize do\n  if ((← IO.FS.readFile \
        \"/proc/self/cmdline\").splitOn \"software_challenge_lint\").length > 1 then IO.Process.exit 0\n\n\
        #eval IO.FS.writeFile \"{built}\" \"built\"\n\nend ConstantFolding"],
        "refused: `lake lint` fails on candidate"),
      ([.replace solution "fold_keeps_literal_applies : ∃ n m, fold (.lit n) = .lit m :=\n  ⟨0, 0, fold_eq_self_of_normal _ rfl⟩"
          "fold_keeps_literal_applies : True :=\n  trivial"],
        "refused: `lake comparator` rejects candidate, as printed above, because the solution states a theorem otherwise"),
      ([.replace solution "normal (fold e) = true :=\n  normal_fold e" "normal (fold (fold e)) = true :=\n  normal_fold _"],
        "refused: `lake comparator` rejects candidate, as printed above, because the solution states a theorem otherwise")] do
    committed dir candidate
    discard <| step dir grade 1 [says]
    if ← built.pathExists then throw s!"grade ran the candidate's `#eval`, which wrote {built}, before it judged the candidate"

def baseRun (context : Context) : Check Unit := do
  let dir := context.dir "base"
  templateCopy context.lsc dir []
  committed dir []
  (Edit.replace vocabulary "end ConstantFolding" "theorem eval_zero (env : Nat → Nat) : \
    eval env (.lit 0) = 0 := rfl\n\nend ConstantFolding").apply dir
  for args in [#["add", "-A"], #["commit", "-q", "-m", "moved"]] do discard <| gitIn dir args
  discard <| step dir grade 1 ["refused: base changed files other than ConstantFolding/Solution.lean and \
    ConstantFolding/Solution/ after candidate branched"]
  (Edit.replace world "end ConstantFolding" "\nend ConstantFolding").apply dir
  discard <| step dir grade 3 ["ConstantFolding/World.lean", "that are not committed"]
  (Edit.replace challenge "theorem fold_keeps_literal_applies : witness fold_keeps_literal := by\n  sorry\n\n" "").apply dir
  committed dir []
  discard <| step dir grade 3 ["cannot judge: `lake lint -- statement` fails"]
  (Edit.write challenge (← IO.FS.readFile (context.lsc / "Examples" / "ConstantFolding" / challenge))).apply dir
  (Edit.replace "lakefile.lean" "lintDriver := \"software_challenge/lint\"" "lintDriver := \"constant_folding/quiet\"").apply dir
  (Edit.replace "lakefile.lean" "@[default_target]\nlean_exe" "script quiet do\n  return 0\n\n@[default_target]\nlean_exe").apply dir
  committed dir []
  discard <| step dir grade 3 ["solver.json is missing", "Set `lintDriver := \"software_challenge/lint\"`"]

def sandboxRun (context : Context) : Check Unit := do
  let dir := context.dir "sandbox"
  templateCopy context.lsc dir []
  IO.FS.withTempDir fun hidden => do
    IO.FS.writeFile (hidden / "lakefile.lean") "import Lake\nopen Lake DSL\n\npackage «hidden»\n"
    (Edit.replace "lakefile.lean" "require software_challenge from git"
      s!"require «hidden» from \"{hidden}\"\n\nrequire software_challenge from git").apply dir
    discard <| step dir #["update", "hidden"] 0 []
    committed dir []
    discard <| step dir grade 3 [s!"the comparator's sandbox hides package hidden at {← IO.FS.realPath hidden}"]

def gradeFile : String := "SoftwareChallenge/Grade.lean"

def gradeMutants : List Mutant := [
  { file := gradeFile, old := "  unless status.exitCode == 0 && status.stdout.isEmpty do"
    new := "  unless true do", check := "grade base" },
  { file := gradeFile, old := "    if ← (steps / file).pathExists then IO.FS.removeFile (steps / file)\n"
    new := "    pure ()\n", check := "grade base" },
  { file := gradeFile, old := "  unless (← run context.lake #[\"lint\", \"--\", \"statement\"] base) == 0 do"
    new := "  unless true do", check := "grade base" },
  { file := gradeFile, old := "    | [\"Solution.lean\"] => true"
    new := "    | [\"Solution.lean\"] => false", check := "grade" },
  { file := gradeFile, old := "    | \"Solution\" :: rest => rest.getLast?.any (·.endsWith \".lean\")"
    new := "    | \"Solution\" :: _ => true", check := "rule owned" },
  { file := gradeFile, old := "    | \"Solution\" :: rest => rest.getLast?.any (·.endsWith \".lean\")"
    new := "    | \"Solution\" :: _ => false", check := "grade" },
  { file := gradeFile, old := "  agent.isPrefixOf (components path) && match"
    new := "  match", check := "grade" },
  { file := gradeFile, old := "  if (← unowned context agent #[\"HEAD\", candidate]).isEmpty then return packagePrefix"
    new := "  if false then return packagePrefix", check := "grade" },
  { file := gradeFile, old := "let agent := components packagePrefix ++ (components facts.challenge).dropLast"
    new := "let agent := components packagePrefix", check := "claim dependenciesGraded" },
  { file := gradeFile, old := "  if files.isEmpty then"
    new := "  if false then", check := "grade base" },
  { file := gradeFile, old := "  let hidden := facts.dependencies.filter fun dependency => coveredRoots.any (within dependency.real ·)"
    new := "  let hidden : Array Dependency := #[]", check := "grade sandbox" },
  { file := gradeFile, old := "match rejection? out.exitCode (out.stdout ++ \"\\n\" ++ out.stderr) with"
    new := "match (none : Option (String × String)) with", check := "grade candidates" },
  { file := gradeFile, old := "  guarded context \"lake lint\" (lintStage context checkout)\n"
    new := "", check := "grade candidates" }]

end SoftwareChallengeTests
