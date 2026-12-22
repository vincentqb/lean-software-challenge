import SoftwareChallengeTests.Contract

namespace SoftwareChallengeTests

open SoftwareChallenge

def stub : List Edit := [.write solution "module\n"]

def solved (context : Context) : IO (List Edit) := do
  return [.write solution (← IO.FS.readFile (context.lsc / "Examples" / "ConstantFolding" / solution))]

def Edit.under (dir : String) : Edit → Edit
  | .replace file old new => .replace s!"{dir}/{file}" old new
  | .write file text => .write s!"{dir}/{file}" text
  | .copy file target => .copy s!"{dir}/{file}" s!"{dir}/{target}"
  | .remove file => .remove s!"{dir}/{file}"

def restoredBy (repo dir : System.FilePath) (refused : String) : Check Unit := do
  for setting in [#["user.name", "lsc-test"], #["user.email", "lsc-test@localhost"], #["commit.gpgsign", "false"]] do
    discard <| gitIn repo (#["config"] ++ setting)
  let restore := (((refused.splitOn "(`").getLastD "").splitOn "`)").headD ""
  let restored ← runIn dir "sh" #["-c", restore]
  ExceptT.mk (pure (expect restored s!"`{restore}` in {dir}" 0 []))

def shortOf (repo : System.FilePath) (revision : String) : IO String := do
  return (← gitIn repo #["rev-parse", "--short", revision]).output.trimAscii.toString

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
  let fixRef := s!"fix-{← shortOf repo "candidate"}"
  IO.FS.createDirAll (dir / ".beam")
  IO.FS.writeFile (dir / ".beam" / "session") ""
  let refused ← step dir #["exe", "grade", sha] 1 [s!"(`git switch -C {fixRef} {sha} && ",
    s!"then run `lake exe grade {fixRef}`", s!"{sha} differs from base in other/ConstantFolding/Solution.lean, \
      package/ConstantFolding.lean"]
  restoredBy repo dir refused
  let graded ← step dir #["exe", "grade", fixRef] 0 [s!"accepted: {fixRef}"]
  return ((graded.splitOn "\n").find? (·.startsWith "accepted:")).getD ""

def candidatesRun (context : Context) : Check Unit := do
  let dir := context.dir "candidates"
  let built := context.dir "built"
  templateCopy context.lsc dir []
  if ← built.pathExists then IO.FS.removeFile built
  for (candidate, says) in [
      ([Edit.replace solution "end ConstantFolding" s!"#eval IO.FS.writeFile \"{built}\" \"built\"\n\nend ConstantFolding"],
        "refused: `lake comparator` rejects candidate at its build_solution step"),
      ([.replace solution "fold_keeps_literal_applies : ∃ n m, fold (.lit n) = .lit m :=\n  ⟨0, 0, fold_eq_self_of_normal _ rfl⟩"
          "fold_keeps_literal_applies : True :=\n  trivial"],
        "refused: `lake comparator` rejects candidate at its compare_statements step"),
      ([.replace solution "normal (fold e) = true :=\n  normal_fold e" "normal (fold e) = true :=\n  sorry"],
        "refused: `lake comparator` rejects candidate at its check_axioms step"),
      (bypassed, "refused: `lake comparator` rejects candidate at its Lean default kernel step"),
      ([.replace solution "end ConstantFolding" "initialize pure ()\n\nend ConstantFolding"],
        "refused: `lake lint` fails on candidate")] do
    committed dir candidate
    discard <| step dir grade 1 [says]
    if ← built.pathExists then throw s!"grade ran the candidate's `#eval`, which wrote {built}, outside the sandbox"

def baseRun (context : Context) : Check Unit := do
  let dir := context.dir "base"
  templateCopy context.lsc dir []
  committed dir []
  (Edit.replace vocabulary "end ConstantFolding" "theorem eval_zero (env : Nat → Nat) : \
    eval env (.lit 0) = 0 := rfl\n\nend ConstantFolding").apply dir
  for args in [#["add", "-A"], #["commit", "-q", "-m", "moved"]] do discard <| gitIn dir args
  let fixRef := s!"fix-{← shortOf dir "candidate"}"
  let refused ← step dir grade 1 ["refused: ConstantFolding.lean:1: candidate differs from base in ConstantFolding.lean"]
  restoredBy dir dir refused
  discard <| step dir #["exe", "grade", fixRef] 0 [s!"accepted: {fixRef}"]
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
  let cached := #[("LAKE_CACHE_DIR", some (context.dir "sandboxCache").toString)]
  templateCopy context.lsc dir [.replace "lakefile.lean" "  leanOptions := #[⟨`autoImplicit, false⟩]"
    "  leanOptions := #[⟨`autoImplicit, false⟩]\n  enableArtifactCache := true"]
  IO.FS.withTempDir fun hidden => do
    IO.FS.writeFile (hidden / "lakefile.lean") "import Lake\nopen Lake DSL\n\npackage «hidden»\n"
    (Edit.replace "lakefile.lean" "require software_challenge from git"
      s!"require «hidden» from \"{hidden}\"\n\nrequire software_challenge from git").apply dir
    discard <| step dir #["update", "hidden"] 0 [] cached
    committed dir []
    discard <| step dir grade 0 ["accepted: candidate"] cached
    IO.FS.writeFile (hidden / "unreadable") ""
    IO.setAccessRights (hidden / "unreadable") {}
    discard <| step dir grade 3 [s!"cannot judge: `cp` cannot copy package hidden from {← IO.FS.realPath hidden}"] cached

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
  { file := gradeFile, old := "let agent := components packagePrefix ++ (components facts.challenge).dropLast"
    new := "let agent := components packagePrefix", check := "claim dependenciesGraded" },
  { file := gradeFile, old := "  if files.isEmpty then"
    new := "  if false then", check := "grade base" },
  { file := gradeFile, old := "--source={context.baseRef}"
    new := "--source={context.candidate}", check := "grade base" },
  { file := gradeFile, old := "  for dependency in facts.dependencies do\n    unless (← run \"cp\""
    new := "  for dependency in (#[] : Array Dependency) do\n    unless (← run \"cp\"", check := "grade sandbox" },
  { file := gradeFile, old := "{dependency.name}\"] checkout) == 0 do"
    new := "{dependency.name}\"] checkout) == 0 || true do", check := "grade sandbox" },
  { file := gradeFile, old := "(\"dir\", s!\".lake/packages/{name}\")"
    new := "(\"dir\", real)", check := "grade sandbox" },
  { file := gradeFile, old := "  if out.exitCode == 0 then return"
    new := "  if true then return", check := "grade candidates" },
  { file := gradeFile, old := "[\"build_solution\", \"compare_statements\", \"check_axioms\"]"
    new := "[\"compare_statements\", \"check_axioms\"]", check := "grade candidates" },
  { file := gradeFile, old := "[\"build_solution\", \"compare_statements\", \"check_axioms\"]"
    new := "[\"build_solution\", \"check_axioms\"]", check := "grade candidates" },
  { file := gradeFile, old := "[\"build_solution\", \"compare_statements\", \"check_axioms\"]"
    new := "[\"build_solution\", \"compare_statements\"]", check := "grade candidates" },
  { file := gradeFile, old := " || step.endsWith \" kernel\""
    new := "", check := "grade candidates" },
  { file := gradeFile
    old := "(comparatorStage context checkout facts)\n  guarded context \"lake lint\" (lintStage context checkout)"
    new := "(lintStage context checkout)\n  guarded context \"lake lint\" (comparatorStage context checkout facts)"
    check := "grade candidates" },
  { file := gradeFile, old := "  guarded context \"lake lint\" (lintStage context checkout)\n"
    new := "", check := "grade candidates" }]

end SoftwareChallengeTests
