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

def comparatorIn (dir : System.FilePath) (config : String) (code : UInt32 := 0)
    (says : List String := ["Your solution is okay!"]) : Check String := do
  let args := #["comparator", "--config", s!".lake/build/softwareChallenge/{config}.json"]
  let mut ran ← lakeIn dir args
  for _ in [0:3] do
    unless ran.code != 0 && ran.output.contains "bwrap: Can't bind mount" do break
    IO.sleep 20000
    ran ← lakeIn dir args
  ExceptT.mk (pure (expect ran s!"`lake comparator` with {config}.json in {dir}" code says))
  return ran.output

def lastLines (output : String) (count : Nat) : String :=
  "\n".intercalate (((output.splitOn "\n").filter (!·.isEmpty)).reverse.take count).reverse

def Edit.undo : Edit → Edit
  | .replace file old new => .replace file new old
  | edit => edit

def routed : List Edit := [.replace "lakefile.lean" "  moreLinkObjs := #[nativeO]\n\nlean_lib «ConstantFolding» where\n  \
    roots := #[`ConstantFolding.Expr]\n" "  moreLinkObjs := #[nativeO]\n  moreLinkArgs := #[\"-lm\"]\n\n\
    target fakeLib : Lake.Dynlib := return Job.pure { path := \"fake.so\", name := \"fake\" }\n\n\
    extern_lib «extra» := nativeO.fetch\n\nlean_lib «ConstantFolding» where\n  roots := #[`ConstantFolding.Expr]\n  \
    moreLinkObjs := #[nativeO]\n  moreLinkLibs := #[fakeLib]\n  moreLinkArgs := #[\"-lm\"]\n  weakLinkArgs := #[\"-lm\"]\n  \
    dynlibs := #[fakeLib]\n  plugins := #[fakeLib]\n  moreLeanArgs := #[\"-q\"]\n  weakLeanArgs := #[\"-q\"]\n  \
    moreLeancArgs := #[\"-O2\"]\n  weakLeancArgs := #[\"-O2\"]\n  precompileImports := true\n  precompileModules := true\n",
  .replace "lakefile.lean" "  root := `Main" "  root := `Main\n  moreLinkArgs := #[\"-lm\"]",
  .replace "lakefile.lean" "  leanOptions := #[⟨`autoImplicit, false⟩]\n" "  leanOptions := #[⟨`autoImplicit, false⟩]\n  \
    moreLinkArgs := #[\"-lm\"]\n"]

def refusedInTemplate : List (List Edit × List String) := [
  ([.replace challenge "kill fold_normalizes (fold := id)" "kill fold_normalizes (normal := id)",
      .replace challenge "witness fold_keeps_literal :=" "witness Nat.zero :="],
    ["ConstantFolding.normal is not a hole that ConstantFolding.fold_normalizes mentions", "Nat.zero has no hypothesis"]),
  ([.replace "Solution/Fold.lean" "end ConstantFolding" "instance (priority := high) : ToString String := \
      ⟨fun _ => \"6\"⟩\n\nend ConstantFolding"],
    ["Main.lean:5: main elaborates otherwise against Solution than against Challenge alone, so the agent's modules change \
      what the owner's main runs. Delete the instances and attributes of Solution that it picks up, then run `lake lint`."]),
  ([.replace "Main.lean" "ConstantFolding.output (.add (.lit 2) (.lit 3))" "ConstantFolding.evalNative (fun _ => 0) (.lit 5)",
      .replace "Main.lean" "public def main" "def main"],
    ["Main.lean:5: Main does not elaborate against Challenge alone: Unknown identifier `ConstantFolding.evalNative`",
      "Main.lean:1: Main declares no `public def main`"]),
  (routed, ["lakefile.lean: lean_lib World sets moreLinkArgs, lean_lib ConstantFolding sets moreLinkObjs, lean_lib \
      ConstantFolding sets moreLinkLibs, lean_lib ConstantFolding sets moreLinkArgs, lean_lib ConstantFolding sets \
      weakLinkArgs, lean_lib ConstantFolding sets dynlibs, lean_lib ConstantFolding sets plugins, lean_lib ConstantFolding \
      sets moreLeanArgs, lean_lib ConstantFolding sets weakLeanArgs, lean_lib ConstantFolding sets moreLeancArgs, lean_lib \
      ConstantFolding sets weakLeancArgs, lean_lib ConstantFolding sets precompileImports, lean_lib ConstantFolding sets \
      precompileModules, lean_exe constant_folding sets moreLinkArgs, package constant_folding sets moreLinkArgs, \
      extern_lib extra links a library, so native code enters the build or the program outside World"]),
  ([.replace "lakefile.lean" "lean_lib «Challenge» where\n" "lean_lib «Challenge» where\n  srcDir := \"spec\"\n",
      .replace "lakefile.lean" "  root := `Main" "  root := `Main\n  srcDir := \"spec\""],
    ["lakefile.lean: lean_lib Challenge sets srcDir, lean_exe constant_folding sets srcDir, so the files of their modules"]),
  ([.replace "lakefile.lean" "  leanOptions := #[⟨`autoImplicit, false⟩]\n" "  leanOptions := #[⟨`autoImplicit, false⟩]\n  \
      enableArtifactCache := true\n"],
    ["lakefile.lean: Lake writes its artifact cache for constant_folding, software_challenge, so the comparator's \
      sandbox cannot build them and grade cannot judge the solution. Delete `enableArtifactCache := true` from \
      lakefile.lean, unset LAKE_ARTIFACT_CACHE, and require dependencies that do not set it, then run `lake lint`."]),
  ([.replace "lakefile.lean" "root := `Main" "root := `Solution"],
    ["lean_exe constant_folding has root Solution", "Set `root := `Main`"]),
  ([.replace "lakefile.lean" "root := `Main" "root := `Main\n\nlean_exe «extra» where\n  root := `Solution"],
    ["package constant_folding has 2 lean_exe targets"])]

def templateRun (context : Context) : Check String := do
  let dir := context.dir "template"
  templateCopy context.lsc dir []
  let linted ← step dir lint 0 ["Done: 2 of 2 holes, 6 of 6 headlines, 1 of 1 witnesses",
    "Assumed by ConstantFolding.output_correct: ConstantFolding.World.addAgrees, tested by \
      ConstantFolding.addAgrees_beyond_64_bits, ConstantFolding.addAgrees_grid, ConstantFolding.addAgrees_carry"]
  for (edits, says) in refusedInTemplate do
    for edit in edits do edit.apply dir
    discard <| step dir lint 1 says
    for edit in edits.reverse do edit.undo.apply dir
  let compared ← comparatorIn dir "solver"
  discard <| step dir #["build"] 0 []
  let program ← step dir #["exe", "constant_folding"] 0 ["5"]
  return "\n".intercalate [lastLines linted 2, lastLines compared 1, lastLines program 1]

def stub : List Edit := [.write solution "module\n", .remove "Solution/Fold.lean", .remove "Solution/Output.lean"]

def solved (context : Context) : IO (List Edit) :=
  [solution, "Solution/Fold.lean", "Solution/Output.lean"].mapM fun (file : String) => do
    return .write file (← IO.FS.readFile (context.lsc / "Examples" / "ConstantFolding" / file))

def Edit.under (dir : String) : Edit → Edit
  | .replace file old new => .replace s!"{dir}/{file}" old new
  | .write file text => .write s!"{dir}/{file}" text
  | .remove file => .remove s!"{dir}/{file}"

def gradeRun (context : Context) : Check String := do
  let repo := context.dir "nested"
  let dir := repo / "package"
  templateCopy context.lsc dir (stub ++ [.write "ConstantFolding/Lemmas.lean" "module\n\npublic import ConstantFolding.Expr\n",
    .replace "lakefile.lean" "roots := #[`ConstantFolding.Expr]" "roots := #[`ConstantFolding.Expr, `ConstantFolding.Lemmas]"])
  let candidate := (← solved context) ++ [.replace "Solution/Fold.lean" "public import ConstantFolding.Expr"
    "public import ConstantFolding.Lemmas", .replace "ConstantFolding/Expr.lean" "end ConstantFolding"
    "theorem eval_lit (env : Nat → Nat) (n : Nat) : eval env (.lit n) = n := rfl\n\nend ConstantFolding"]
  committed repo (candidate.map (Edit.under "package") ++ [.write "other/Solution.lean" "theorem outside : True := trivial\n"])
  let sha := (← gitIn repo #["rev-parse", "candidate"]).output.trimAscii.toString
  let fixRef := s!"fix-{(← gitIn repo #["rev-parse", "--short", "candidate"]).output.trimAscii}"
  let refused ← step dir #["exe", "grade", sha] 1 [s!"(`git switch -c {fixRef} {sha} && ",
    s!"then run `lake exe grade {fixRef}`", "changes other/Solution.lean, package/ConstantFolding/Expr.lean"]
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
      ([.replace "Solution/Output.lean" "end ConstantFolding" s!"initialize do\n  if ((← IO.FS.readFile \
        \"/proc/self/cmdline\").splitOn \"software_challenge_step\").length > 1 then IO.Process.exit 0\n\n\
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
  (Edit.replace "ConstantFolding/Expr.lean" "end ConstantFolding" "theorem eval_zero (env : Nat → Nat) : \
    eval env (.lit 0) = 0 := rfl\n\nend ConstantFolding").apply dir
  for args in [#["add", "-A"], #["commit", "-q", "-m", "moved"]] do discard <| gitIn dir args
  discard <| step dir grade 1 ["refused: base changed files other than Solution.lean and Solution/ after candidate branched"]
  (Edit.replace "World.lean" "end ConstantFolding" "\nend ConstantFolding").apply dir
  discard <| step dir grade 3 ["World.lean", "that are not committed"]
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

def helpers : String := "module

public section

namespace Helpers

inductive Tree where
  | leaf
  | node (children : List Tree)
  deriving Repr, BEq

structure Box where
  value : Nat
  deriving Repr, DecidableEq, Hashable

instance : Inhabited Box := ⟨⟨0⟩⟩

abbrev Count := Nat

def structural : Nat → Count
  | 0 => 0
  | n + 1 => structural n

theorem structural_eta : structural = fun n => structural n := rfl

theorem structural_same : @structural = @structural := rfl

def wellFounded (n : Nat) : Nat := if h : n ≤ 1 then n else wellFounded (n / 2)
termination_by n
decreasing_by omega

def withWhere (n : Nat) : Nat := go n
where go (m : Nat) : Nat := m

def matching : Nat → Bool
  | 0 => true
  | _ => false

theorem matching_zero : matching 0 = true := by simp [matching]

mutual
def isEven : Nat → Bool
  | 0 => true
  | n + 1 => isOdd n
def isOdd : Nat → Bool
  | 0 => false
  | n + 1 => isEven n
end

class Sized (α : Type) where
  size : α → Nat

instance : Sized Box := ⟨Box.value⟩

def withLetRec (n : Nat) : Nat :=
  let rec go : Nat → Nat
    | 0 => 0
    | k + 1 => go k
  go n

partial def looping (n : Nat) : Nat := if n > 100 then n else looping (n * 2 + 1)

def descends (n : Nat) : Prop := n = 0 ∨ descends (n - 1)
inductive_fixpoint

def countDown (n : Nat) : Nat := Id.run do
  let mut k := n
  while k > 0 do
    k := k - 1
  return k

def everything (n : Nat) : Nat :=
  structural n + wellFounded n + withWhere n + (if matching n then 1 else 0) + looping n +
    (default : Box).value + (if Tree.leaf == Tree.node [] then 1 else 0) + (hash (Box.mk n)).toNat +
    (if decide (Box.mk n = Box.mk 0) then 1 else 0) + (toString (repr Tree.leaf ++ repr (Box.mk n))).length +
    (if isEven n then 1 else 0) + Sized.size (Box.mk n) + withLetRec n + countDown n

end Helpers
"

def scopedUse : String := "module

public import Solution.Output

/-!
The forms that the agent's files may use.
-/

public section

universe u

namespace Other

variable {α : Type u}

@[inline] def first (default : α) : List α → α
  | [] => default
  | a :: _ => a

@[noinline] def second (default : α) (xs : List α) : α := first default (xs.drop 1)

@[specialize] def twice (f : α → α) (a : α) : α := f (f a)

section Included

variable (bound : Nat) (positive : bound > 0)

include positive in
theorem bound_ne_zero : bound ≠ 0 := by omega

end Included

set_option maxRecDepth 1000 in
set_option maxHeartbeats 400000 in
set_option linter.unusedVariables false in
def ignores (n : Nat) : Nat := 0

end Other

namespace ConstantFolding

section

end

@[simp ↓ high] theorem spec_two_lt : spec 2 < (List.range 5).length := by simp [spec]

theorem spec_zero : spec 0 = 1 := rfl

attribute [scoped simp] spec_zero

theorem eval_brackets : ⟦.lit 1⟧ = 1 := rfl

end ConstantFolding

namespace Elsewhere

open ConstantFolding

theorem eval_brackets_open : ⟦.lit 2⟧ = 2 := rfl

end Elsewhere
"

def succSolution : String := "module

public import Succ.World

public section

namespace Succ

def succ (n : Nat) : Nat := nativeSucc n

theorem succ_correct [World] (n : Nat) : succ n = n + 1 :=
  World.succAgrees n

end Succ
"

def succPackage : List Edit := [
  .write "lakefile.lean" "import Lake
open Lean Lake DSL

package «succ» where
  lintDriver := \"software_challenge/lint\"
  leanOptions := #[⟨`autoImplicit, false⟩]

require software_challenge from git \"https://github.com/vincentqb/lean-software-challenge\" @ \"main\"

input_file nativeC where
  path := \"Succ/World/native.c\"
  text := true

target nativeO pkg : System.FilePath := do
  buildLeanO (pkg.buildDir / \"native\" / \"native.o\") (← nativeC.fetch)

lean_lib «SuccWorld» where
  roots := #[`Succ.World]
  precompileModules := true
  moreLinkObjs := #[nativeO]

@[default_target]
lean_lib «Challenge» where
  roots := #[`Succ.Challenge]
  leanOptions := #[⟨`warn.sorry, false⟩]

lean_lib «Solution» where
  roots := #[`Succ.Solution]
  globs := #[.andSubmodules `Succ.Solution]

@[default_target]
lean_exe «succ» where
  root := `Succ.Main
",
  .write ".gitignore" "/.lake\n",
  .write "Succ/World.lean" "module

public section

namespace Succ

@[extern \"lsc_succ\"] opaque nativeSucc : @& Nat → Nat

class World : Prop where
  succAgrees : ∀ n, nativeSucc n = n + 1

end Succ
",
  .write "Succ/World/native.c" "#include <lean/lean.h>\n\n\
    lean_obj_res lsc_succ(b_lean_obj_arg n) { return lean_nat_add(n, lean_box(1)); }\n",
  .write "Succ/Challenge.lean" "module

public import Succ.World
meta import Succ.World
meta import SoftwareChallenge

public section

namespace Succ

def succ : Nat → Nat := sorry

theorem succ_correct [World] (n : Nat) : succ n = n + 1 := by
  sorry

theorem succ_correct_rejects_identity : kill succ_correct (succ := id) := by
  intro _ h
  exact absurd (h 0) (by decide)

theorem succAgrees_range : ∀ n ∈ List.range 64, nativeSucc n = n + 1 := by
  native_decide

end Succ
",
  .write "Succ/Solution.lean" succSolution,
  .write "Succ/Main.lean" "module\n\nimport Succ.Solution\n\npublic def main : IO Unit := IO.println (Succ.succ 41)\n"]

def succCopy (lsc dir : System.FilePath) (edits : List Edit) : IO Unit := do
  cleared dir
  for file in ["lean-toolchain", "lake-manifest.json"] do
    let text ← IO.FS.readFile (lsc / "Examples" / "ConstantFolding" / file)
    IO.FS.writeFile (dir / file) (text.replace "\"constant_folding\"" "\"succ\"")
  IO.FS.createDirAll (dir / ".lake")
  IO.FS.writeFile (dir / ".lake" / "package-overrides.json") (overrides lsc)
  for edit in succPackage ++ edits do edit.apply dir

def coverage : List Edit := [
  .replace challenge "meta import SoftwareChallenge" "meta import SoftwareChallenge\npublic import Ffi\n\
    public import Succ.Solution\nmeta import Succ.World",
  .replace "World.lean" "module\n\npublic section" "module\n\npublic import Succ.World\n\npublic section",
  .replace "World.lean" "class World : Prop where\n  addAgrees : ∀ a b, nativeAdd a b = a + b\n"
    "@[extern \"lsc_succ_add\"] opaque nativeSuccAdd : @& Nat → @& Nat → Nat\n\nclass World : Prop where\n  \
    addAgrees : ∀ a b, nativeAdd a b = a + b\n  succAddAgrees : ∀ a b, nativeSuccAdd a b = Succ.nativeSucc (a + b)\n",
  .replace "World/native.c" nativeAdd (nativeAdd ++ "\n\nlean_obj_res lsc_succ_add(b_lean_obj_arg a, b_lean_obj_arg b) { \
    lean_object * sum = lean_nat_add(a, b); lean_object * next = lean_nat_add(sum, lean_box(1)); lean_dec(sum); \
    return next; }"),
  .write "Solution/Helpers.lean" helpers,
  .replace "Solution/Fold.lean" "public import ConstantFolding.Expr" "public import ConstantFolding.Expr\npublic import Solution.Helpers",
  .replace "Solution/Fold.lean" "  | .lit n => .lit n\n" "  | .lit n => let _ := Helpers.everything n; .lit n\n",
  .replace "Main.lean" "public def main : IO Unit := IO.println (ConstantFolding.output (.add (.lit 2) (.lit 3)))"
    "def index : Fin 6 := ⟨5, by decide⟩\n\npublic def main : IO Unit := do\n  \
    IO.println (ConstantFolding.output (.add (.lit 2) (.lit 3)))\n  IO.println index\n  \
    IO.println ((List.range 5)[3]'(by simp))\n  IO.println (Fin.mk 2 (by omega : 2 < 5))\n  \
    IO.println ((List.range 5)[ConstantFolding.spec 2]'(by simp [ConstantFolding.spec]))\n  IO.println (Succ.succ 41)",
  .write "Solution/Scoped.lean" scopedUse,
  .replace solution "public import Solution.Output" "public import Solution.Output\npublic import Solution.Scoped\n\
    public import Succ.Solution",
  .replace "ConstantFolding/Expr.lean" "end ConstantFolding" "inductive Literal : Expr → Prop where
  | lit (n : Nat) : Literal (.lit n)

@[expose] def keepsLiterals (f : Expr → Expr) : Prop := ∀ {n m}, f (.lit n) = .lit m → m = n

class Small (n : Nat) : Prop where
  small : n < 10

class Fine : Prop where
  fine : True

instance : Fine := ⟨trivial⟩

initialize ownerCount : IO.Ref Nat ← IO.mkRef 0

@[expose] def spec (n : Nat) : Nat := n + 1

scoped notation \"⟦\" e \"⟧\" => eval (fun _ => 0) e

end ConstantFolding",
  .replace challenge "theorem fold_keeps_literal_applies" "theorem fold_normal_everywhere (e : Expr) :
    normal (fold e) = true ∧ ∀ (env : Nat → Nat), eval env (fold e) = eval env e := by
  sorry

theorem fold_normal_everywhere_rejects_constant : kill fold_normal_everywhere (fold := fun _ => Expr.lit 0) := by
  intro h
  exact absurd ((h (.lit 1)).2 (fun _ => 0)) (by decide)

theorem fold_agrees (f : Expr → Expr)
    (h : ∀ e, eval (fun _ => 0) (f e) = eval (fun _ => 0) e) (e : Expr) :
    eval (fun _ => 0) (f (fold e)) = eval (fun _ => 0) e := by
  sorry

theorem fold_agrees_rejects_constant : kill fold_agrees (fold := fun _ => Expr.lit 1) := by
  intro h
  exact absurd (h id (fun _ => rfl) (.lit 0)) (by decide)

theorem fold_leaves_no_literal_sum (e : Expr) (a b : Nat) (h : fold e = .add (.lit a) (.lit b)) : False := by
  sorry

theorem fold_leaves_no_literal_sum_rejects_identity : kill fold_leaves_no_literal_sum (fold := id) := by
  intro h
  exact h (.add (.lit 0) (.lit 0)) 0 0 rfl

theorem fold_vocabulary (e : Expr) (h : closed e = true) :
    Literal (fold e) ∧ (∃ n, fold e = .lit n) ∧ (fold e = fold e ↔ fold e ∈ [fold e]) ∧
      (¬ fold e ≠ fold e ∨ fold e = e) ∧ eval (fun _ => 0) (fold e) ≤ eval (fun _ => 0) e ∧
      eval (fun _ => 0) (fold e) ≥ eval (fun _ => 0) e ∧ eval (fun _ => 0) (fold e) < eval (fun _ => 0) e + 1 ∧
      eval (fun _ => 0) e + 1 > eval (fun _ => 0) (fold e) ∧ Literal (.lit 0) := by
  sorry

theorem fold_vocabulary_rejects_identity : kill fold_vocabulary (fold := id) := by
  intro h
  exact nomatch (h (.add (.lit 0) (.lit 0)) rfl).1

theorem fold_keeps_literals : keepsLiterals fold := by
  sorry

theorem fold_keeps_literals_rejects_zero : kill fold_keeps_literals (fold := fun _ => Expr.lit 0) := by
  intro h
  exact absurd (@h 1 0 rfl) (by decide)

theorem fold_keeps_literals_applies : witness fold_keeps_literals := by
  sorry

theorem fold_preserves_meaning_rejects_length :
    kill fold_preserves_meaning (fold := fun e => Expr.lit (List.length [e])) := by
  intro h
  exact absurd (h (fun _ => 0) (.lit 0)) (by decide)

theorem fold_native [World] (e : Expr) : eval (fun _ => 0) (fold e) = nativeAdd 0 (eval (fun _ => 0) e) := by
  sorry

theorem fold_native_rejects_one : kill fold_native (fold := fun _ => Expr.lit 1) := by
  intro _ h
  have := h (.lit 0)
  rw [World.addAgrees] at this
  exact absurd this (by decide)

theorem fold_native_keeps [World] (n m : Nat) (h : fold (.lit (nativeAdd n 0)) = .lit m) : m = n := by
  sorry

theorem fold_native_keeps_rejects_zero : kill fold_native_keeps (fold := fun _ => Expr.lit 0) := by
  intro _ h
  exact absurd (h 1 0 rfl) (by decide)

theorem fold_native_keeps_applies : witness fold_native_keeps := by
  sorry

theorem fold_small (n : Nat) [Small n] : fold (.lit n) = .lit n := by
  sorry

theorem fold_small_rejects_zero : kill fold_small (fold := fun _ => Expr.lit 0) := by
  intro h
  cases @h 1 ⟨by decide⟩

theorem fold_output [World] (e : Expr) : output (fold e) = toString (eval (fun _ => 0) e) := by
  sorry

theorem fold_output_rejects_empty : kill fold_output (output := fun _ => \"\") := by
  intro _ ⟨_, h⟩
  exact Nat.repr_ne_empty (h (.lit 0)).symm

theorem fold_output_rejects_seven : kill fold_output (fold := fun _ => Expr.lit 7) := by
  intro _ ⟨_, h⟩
  have := congrArg String.length ((h (.lit 0)).symm.trans (h (.lit 10)))
  have := (Nat.length_repr_le_iff (n := 10) Nat.one_pos).1 (this ▸ (Nat.length_repr_le_iff Nat.one_pos).2 (by decide))
  simp at this

theorem addAgrees_typed : ∀ a ∈ ([0] : List Nat), ∀ b ∈ [1], nativeAdd a b = a + b := by
  native_decide

theorem addAgrees_sweep : ∀ a ∈ List.range 4096, ∀ b ∈ [1, 2 ^ 64 - 1], nativeAdd a b = a + b := by
  native_decide

theorem fold_succ [World] [Succ.World] (n : Nat) : fold (.lit (Succ.succ (nativeAdd n 0))) = .lit (n + 1) := by
  sorry

theorem fold_succ_rejects_zero : kill fold_succ (fold := fun _ => Expr.lit 0) := by
  intro _ _ h
  exact absurd (Expr.lit.inj (h 0)) (by decide)

theorem fold_fine [Fine] (e : Expr) : normal (fold e) = true := by
  sorry

theorem fold_fine_rejects_identity : kill fold_fine (fold := id) := by
  intro h
  exact absurd (h (.add (.lit 1) (.lit 2))) (by decide)

theorem fold_succ_keeps [Succ.World] (n m : Nat) (h : fold (.lit (Succ.succ n)) = .lit m) : m = n + 1 := by
  sorry

theorem fold_succ_keeps_rejects_zero : kill fold_succ_keeps (fold := fun _ => Expr.lit 0) := by
  intro _ h
  exact absurd (h 1 0 rfl) (by decide)

theorem fold_succ_keeps_applies : witness fold_succ_keeps := by
  sorry

theorem succAddAgrees_carry : ∀ a ∈ [0, 2 ^ 64 - 1], ∀ b ∈ [0, 1, 2 ^ 63],
    nativeSuccAdd a b = Succ.nativeSucc (a + b) := by
  native_decide

theorem fold_keeps_literal_applies",
  .replace solution "end ConstantFolding" "theorem fold_normal_everywhere (e : Expr) :
    normal (fold e) = true ∧ ∀ (env : Nat → Nat), eval env (fold e) = eval env e :=
  ⟨normal_fold e, fun env => fold_preserves_meaning env e⟩

theorem fold_agrees (f : Expr → Expr)
    (h : ∀ e, eval (fun _ => 0) (f e) = eval (fun _ => 0) e) (e : Expr) :
    eval (fun _ => 0) (f (fold e)) = eval (fun _ => 0) e := by
  rw [h, fold_preserves_meaning]

theorem fold_leaves_no_literal_sum (e : Expr) (a b : Nat) (h : fold e = .add (.lit a) (.lit b)) : False := by
  simpa [h, normal, Expr.isLit] using normal_fold e

theorem fold_vocabulary (e : Expr) (h : closed e = true) :
    Literal (fold e) ∧ (∃ n, fold e = .lit n) ∧ (fold e = fold e ↔ fold e ∈ [fold e]) ∧
      (¬ fold e ≠ fold e ∨ fold e = e) ∧ eval (fun _ => 0) (fold e) ≤ eval (fun _ => 0) e ∧
      eval (fun _ => 0) (fold e) ≥ eval (fun _ => 0) e ∧ eval (fun _ => 0) (fold e) < eval (fun _ => 0) e + 1 ∧
      eval (fun _ => 0) e + 1 > eval (fun _ => 0) (fold e) ∧ Literal (.lit 0) := by
  have meaning := fold_preserves_meaning (fun _ => 0) e
  obtain ⟨n, folded⟩ := fold_eq_lit_of_closed e h
  refine ⟨folded ▸ .lit n, ⟨n, folded⟩, ⟨fun _ => List.mem_singleton_self _, fun _ => rfl⟩, .inl (· rfl), ?_, ?_, ?_, ?_,
    .lit 0⟩ <;> omega

theorem fold_keeps_literals : keepsLiterals fold := fun h => fold_keeps_literal _ _ h

theorem fold_native [World] (e : Expr) : eval (fun _ => 0) (fold e) = nativeAdd 0 (eval (fun _ => 0) e) := by
  rw [World.addAgrees, Nat.zero_add, fold_preserves_meaning]

theorem fold_native_keeps [World] (n m : Nat) (h : fold (.lit (nativeAdd n 0)) = .lit m) : m = n := by
  rw [World.addAgrees, Nat.add_zero] at h
  exact fold_keeps_literal _ _ h

theorem fold_native_keeps_applies [World] : ∃ n m, fold (.lit (nativeAdd n 0)) = .lit m :=
  ⟨0, nativeAdd 0 0, fold_eq_self_of_normal _ rfl⟩

theorem fold_small (n : Nat) [Small n] : fold (.lit n) = .lit n :=
  fold_eq_self_of_normal _ rfl

theorem fold_keeps_literals_applies : ∃ n m, fold (.lit n) = .lit m :=
  ⟨0, 0, fold_eq_self_of_normal _ rfl⟩

theorem fold_output [World] (e : Expr) : output (fold e) = toString (eval (fun _ => 0) e) := by
  rw [output_correct, fold_preserves_meaning]

theorem fold_succ [World] [Succ.World] (n : Nat) : fold (.lit (Succ.succ (nativeAdd n 0))) = .lit (n + 1) := by
  rw [World.addAgrees, Nat.add_zero, Succ.succ_correct]
  exact fold_eq_self_of_normal _ rfl

theorem fold_fine [Fine] (e : Expr) : normal (fold e) = true :=
  normal_fold e

theorem fold_succ_keeps [Succ.World] (n m : Nat) (h : fold (.lit (Succ.succ n)) = .lit m) : m = n + 1 := by
  rw [Succ.succ_correct] at h
  exact fold_keeps_literal _ _ h

theorem fold_succ_keeps_applies [Succ.World] : ∃ n m, fold (.lit (Succ.succ n)) = .lit m :=
  ⟨0, Succ.succ 0, fold_eq_self_of_normal _ rfl⟩

end ConstantFolding"]

def ffiLakefile : String := "import Lake\nopen Lake DSL\n\npackage «ffi»\n\nlean_lib «Ffi»\n"

def extraWorld : List Edit := [
  .replace "lakefile.lean" "  roots := #[`ConstantFolding.Expr]" "  roots := #[`ConstantFolding.Expr, `Extra.World]",
  .write "Extra/World.lean" "module\n\npublic section\n\nnamespace ConstantFolding\n\nclass Extra : Prop where\n  \
    extra : True\n\nend ConstantFolding\n",
  .replace challenge "public import Succ.Solution" "public import Succ.Solution\npublic import Extra.World",
  .replace challenge "theorem fold_keeps_literal_applies" "theorem fold_extra [Extra] (e : Expr) : normal (fold e) = true \
    := by\n  sorry\n\ntheorem fold_extra_rejects_identity : kill fold_extra (fold := id) := by\n  intro _ h\n  \
    exact absurd (h (.add (.lit 1) (.lit 2))) (by decide)\n\ntheorem fold_keeps_literal_applies"]

def unlisted : List String := ["headline ConstantFolding.fold_succ assumes Succ.World, a class of Succ.World",
  "Succ.nativeSucc, which main runs, is @[extern] outside World and the World of each required LSC package"]

def coverageRun (context : Context) : Check Unit := do
  let dir := context.dir "coverage"
  let ffi := context.dir "ffi"
  let succ := context.dir "succ"
  (Edit.write "lakefile.lean" ffiLakefile).apply ffi
  (Edit.write "Ffi.lean" "module\n\npublic section\n\n@[extern \"ffi_twin\"] opaque ffiTwin : Nat → Nat\n\n\
    axiom ffiAssumed : True\n").apply ffi
  succCopy context.lsc succ []
  templateCopy context.lsc dir (coverage ++ [.replace "lakefile.lean" "require software_challenge from git"
    s!"require «ffi» from \"{ffi}\"\n\nrequire «succ» from \"{succ}\"\n\nrequire software_challenge from git"])
  discard <| step dir #["update", "ffi", "succ"] 0 []
  discard <| step dir lint 0 ["Done: 2 of 2 holes, 18 of 18 headlines, 4 of 4 witnesses",
    ": ConstantFolding.World.addAgrees, tested by ConstantFolding.addAgrees_typed, ConstantFolding.addAgrees_sweep, \
      ConstantFolding.addAgrees_beyond_64_bits, ConstantFolding.addAgrees_grid, ConstantFolding.addAgrees_carry; \
      ConstantFolding.World.succAddAgrees, tested by ConstantFolding.succAddAgrees_carry; Succ.World.succAgrees, by \
      succ's grade"]
  (Edit.write "Succ/Solution/Plant.lean" "module\n\npublic def planted : Nat := 1\n").apply succ
  for (place, edits, says) in [
      (succ, [Edit.replace "lakefile.lean" "lintDriver := \"software_challenge/lint\"" "lintDriver := \"succ/quiet\""],
        unlisted),
      (succ, [.replace "Succ/Challenge.lean" "public import Succ.World\nmeta import Succ.World\n" "public import Init\n"],
        unlisted),
      (dir, [.replace solution "public import Succ.Solution" "public import Succ.Solution\npublic import Succ.Solution.Plant"],
        ["lakefile.lean: constant_folding imports Succ.Solution.Plant of package succ, which neither Succ.Challenge nor \
          Succ.Main imports"])] do
    for edit in edits do edit.apply place
    discard <| step dir lint 1 says
    for edit in edits.reverse do edit.undo.apply place
  for (target, says) in [("lean_exe «clash» where\n  root := `Main\n", "package ffi also provides module Main, so"),
      ("lean_lib «Challenge»\n", "package ffi also provides module Challenge"),
      ("lean_lib «Other» where\n  roots := #[`World]\n", "package ffi also provides module World"),
      ("lean_lib «World» where\n  roots := #[`FfiWorld]\n", "packages constant_folding and ffi both have a lean_lib named World"),
      ("lean_lib «SuccWorld» where\n  roots := #[`FfiWorld]\n", "packages succ and ffi both have a lean_lib named SuccWorld")] do
    (Edit.write "lakefile.lean" (ffiLakefile ++ "\n" ++ target)).apply ffi
    discard <| step dir lint 1 [s!"lakefile.lean: {says}"]
  (Edit.write "lakefile.lean" ffiLakefile).apply ffi
  discard <| comparatorIn dir "solver"
  discard <| step dir #["exe", "constant_folding"] 0 ["\n42\n"]
  for edit in extraWorld ++ [.replace "Solution/Fold.lean" "public import Solution.Helpers"
      "public import Solution.Helpers\npublic import Ffi", .replace "Solution/Fold.lean" "Helpers.everything n;"
      "Helpers.everything n + ffiTwin n;"] do
    edit.apply dir
  discard <| step dir lint 1 ["headline ConstantFolding.fold_extra assumes ConstantFolding.Extra, a class of \
    Extra.World", "ffiTwin, which main runs, is @[extern] outside World and the World of each required"]
  (Edit.write "lakefile.lean" (ffiLakefile ++ "\nlean_exe «clash» where\n  root := `Succ.Main\n")).apply ffi
  (Edit.replace "lakefile.lean" "require software_challenge from git"
    s!"require «ffi» from \"{ffi}\"\n\nrequire software_challenge from git").apply succ
  discard <| step succ #["update", "ffi"] 0 []
  discard <| step succ lint 1 ["lakefile.lean: package ffi also provides module Succ.Main"]

def scaleRun (context : Context) : Check Unit := do
  let dir := context.dir "scale"
  let tests := "theorem addAgrees_beyond_64_bits"
  let text ← IO.FS.readFile (context.lsc / "Examples" / "ConstantFolding" / challenge)
  let block := "def fold : Expr" ++ ((((text.splitOn "def fold : Expr").getD 1 "").splitOn tests).headD "")
  templateCopy context.lsc dir [.replace challenge tests (String.join ((List.range 299).map fun index =>
    s!"namespace Copy{index}\n\n{block}end Copy{index}\n\n") ++ tests)]
  discard <| step dir lint 2 ["Done: 2 of 600 holes, 6 of 1800 headlines, 1 of 300 witnesses"]

end SoftwareChallengeTests
