import SoftwareChallengeTests.Fixtures

namespace SoftwareChallengeTests

structure Context where
  lsc : System.FilePath
  root : System.FilePath

def Context.dir (context : Context) (name : String) : System.FilePath := context.root / name

abbrev Check := ExceptT String IO

def step (dir : System.FilePath) (args : Array String) (code : UInt32) (says : List String) : Check String := do
  let ran ← lakeIn dir args
  ExceptT.mk (pure (expect ran s!"`lake {" ".intercalate args.toList}` in {dir}" code says))
  return ran.output

def committed (dir : System.FilePath) (candidate : List Edit) : Check Unit := do
  if !(← (dir / ".git").pathExists) then discard <| gitIn dir #["init", "-q"]
  for args in [#["checkout", "-q", "-B", "base"], #["add", "-A"], #["commit", "-q", "--allow-empty", "-m", "base"]] do
    discard <| gitIn dir args
  discard <| gitIn dir #["checkout", "-q", "-B", "candidate"]
  for edit in candidate do edit.apply dir
  for args in [#["add", "-A"], #["commit", "-q", "--allow-empty", "-m", "candidate"], #["checkout", "-q", "base"]] do
    discard <| gitIn dir args

def fixtureRun (context : Context) (fixture : Fixture) (name : String) : Check Unit := do
  let dir := context.dir name
  templateCopy context.lsc dir fixture.edits
  unless fixture.candidate.isEmpty do committed dir fixture.candidate
  discard <| step dir fixture.command fixture.code fixture.says

def comparatorIn (dir : System.FilePath) : Check String := do
  let mut ran ← lakeIn dir #["comparator"]
  for _ in [0:3] do
    unless ran.code != 0 && ran.output.contains "bwrap: Can't bind mount" do break
    IO.sleep 20000
    ran ← lakeIn dir #["comparator"]
  ExceptT.mk (pure (expect ran s!"`lake comparator` in {dir}" 0 ["Your solution is okay!"]))
  return ran.output

def lastLines (output : String) (count : Nat) : String :=
  "\n".intercalate (((output.splitOn "\n").filter (!·.isEmpty)).reverse.take count).reverse

def templateRun (context : Context) : Check String := do
  let dir := context.dir "template"
  templateCopy context.lsc dir []
  discard <| step dir #["build"] 0 []
  let linted ← step dir #["lint"] 0
    ["Proved: 6 of 6 headlines, 6 of 6 kills, 1 of 1 witnesses, 1 of 1 consistency theorems",
      "Assumed: ConstantFolding.addAgrees, tested by ConstantFolding.addAgrees_beyond_64_bits, ConstantFolding.addAgrees_grid"]
  let tested ← step dir #["test"] 0 ["ConstantFolding/Checks.lean:11: ConstantFolding.addAgrees_beyond_64_bits passed", "Tests: 2 of 2 passed"]
  let compared ← comparatorIn dir
  let program ← step dir #["exe", "constant_folding"] 0 ["5"]
  (Edit.replace "ConstantFolding/Native.lean" "lean_nat_add" "lean_nat_sub").apply dir
  discard <| step dir #["test"] 1 ["addAgrees (2 ^ 70) (2 ^ 70) does not hold", "Tests: 0 of 2 passed"]
  (Edit.replace "ConstantFolding/Native.lean" "axiom addAgrees : ∀ a b, nativeAdd a b = a + b\n\n" "").apply dir
  (Edit.replace challenge "theorem addAgrees_consistent :\n    ∃ (nativeAdd : Nat → Nat → Nat), ∀ (a b : Nat), \
    nativeAdd a b = a + b := by\n  sorry\n\n" "").apply dir
  (Edit.replace account "axioms = [\"ConstantFolding.addAgrees\"]" "axioms = []").apply dir
  (Edit.replace account consistencyEntry "").apply dir
  discard <| step dir statement 0 []
  let written ← IO.FS.readFile (dir / account)
  IO.FS.removeFile (dir / account)
  discard <| step dir statement 1 ["alignment.statements in formalization.toml does not list ConstantFolding.fold,"]
  IO.FS.writeFile (dir / account) written
  (Edit.replace "ConstantFolding/Expr.lean" "end ConstantFolding"
    "axiom closedLit : closed (.lit 0) = true\n\nend ConstantFolding").apply dir
  discard <| step dir statement 1
    ["no theorem of Challenge states `ConstantFolding.closed (ConstantFolding.Expr.lit 0) = true`"]
  (Edit.replace "lakefile.lean" "  lintDriver := \"software_challenge/lint\"\n" "").apply dir
  discard <| step dir statement 1 ["has lintDriver \"\"", "Set `lintDriver := \"software_challenge/lint\"`"]
  return "\n".intercalate [lastLines linted 1, lastLines tested 3, lastLines compared 1, lastLines program 1]

def gradeRun (context : Context) : Check String := do
  let dir := context.dir "grade"
  templateCopy context.lsc dir []
  committed dir [.replace "ConstantFolding/Fold.lean" "end ConstantFolding"
      "theorem fold_lit (n : Nat) : fold (.lit n) = .lit n := fold_eq_self_of_normal _ rfl\n\nend ConstantFolding",
    .replace "ConstantFolding/Expr.lean" "end ConstantFolding"
      "theorem eval_lit (env : Nat → Nat) (n : Nat) : eval env (.lit n) = n := rfl\n\nend ConstantFolding"]
  let sha := (← gitIn dir #["rev-parse", "candidate"]).output.trimAscii.toString
  let fixRef := s!"fix-{(← gitIn dir #["rev-parse", "--short", "candidate"]).output.trimAscii}"
  let refused ← step dir #["exe", "grade", sha] 1
    [s!"(`git switch -c {fixRef} {sha} && ", s!"then run `lake exe grade {fixRef}`"]
  for setting in [#["user.name", "lsc-test"], #["user.email", "lsc-test@localhost"], #["commit.gpgsign", "false"]] do
    discard <| gitIn dir (#["config"] ++ setting)
  let restore := (((refused.splitOn "(`").getLastD "").splitOn "`)").headD ""
  let restored ← runIn dir "sh" #["-c", restore]
  ExceptT.mk (pure (expect restored s!"`{restore}` in {dir}" 0 []))
  let graded ← step dir #["exe", "grade", fixRef] 0 [s!"accepted: {fixRef}"]
  return ((graded.splitOn "\n").find? (·.startsWith "accepted:")).getD ""

def stagesRun (context : Context) : Check Unit := do
  let dir := context.dir "stages"
  templateCopy context.lsc dir []
  for (stage, candidate) in stages do
    committed dir candidate
    discard <| step dir #["exe", "grade", "candidate"] 1 [s!"refused: `lake {stage}` fails on candidate"]
  (Edit.replace "comparator.json" "\n  \"ConstantFolding.output_correct\"," "").apply dir
  committed dir []
  discard <| step dir #["exe", "grade", "candidate"] 3 ["comparator.json", "that are not committed"]

def builtinLintRun (context : Context) : Check Unit := do
  let dir := context.dir "builtinLint"
  templateCopy context.lsc dir [.replace "lakefile.lean" "  testDriver := \"tests\"\n"
      "  testDriver := \"tests\"\n  builtinLint := true\n",
    .replace solution "fold (fold e) = fold e :=\n  fold_eq_self_of_normal (fold e) (normal_fold e)"
      "fold (fold e) = fold e := by\n  sorry",
    .replace "ConstantFolding/Fold.lean" "end ConstantFolding" "def unusedArgument (n : Nat) : Nat := 0\n\nend ConstantFolding"]
  discard <| step dir #["lint"] 1 ["Variable name `n` is not explicitly referenced", "Pending: 1"]

def coverageRun (context : Context) : Check Unit := do
  let dir := context.dir "coverage"
  templateCopy context.lsc dir coverage
  discard <| step dir #["build"] 0 []
  discard <| step dir #["lint"] 1 coverageSays

end SoftwareChallengeTests
