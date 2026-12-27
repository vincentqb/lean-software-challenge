module

public import SoftwareChallenge.Contract
public import SoftwareChallengeTests.Lint

namespace SoftwareChallengeTests

open SoftwareChallenge

def Edit.under (dir : String) : Edit → Edit
  | .replace file old new => .replace s!"{dir}/{file}" old new
  | .write file text => .write s!"{dir}/{file}" text
  | .copy file target => .copy s!"{dir}/{file}" s!"{dir}/{target}"

public def gradeRun (context : Context) : Check Unit := do
  let repo := context.dir "nested"
  let dir := repo / "package"
  let required := ".lake/packages/software_challenge"
  templateCopy context.lsc dir [.write solution "module\n", .replace "lake-manifest.json" context.lsc.toString required,
    .write "ConstantFolding/Lemmas.lean" "module\n\npublic import ConstantFolding\n",
    .write "ConstantFolding/add.h" "#define ADD lean_nat_add\n",
    .replace "ConstantFolding/World.c" "lean_nat_add(a, b); }" "ADD(a, b); }",
    .replace "ConstantFolding/World.c" "#include <lean/lean.h>\n" "#include <lean/lean.h>\n#include \"add.h\"\n"]
  copyTree context.lsc (dir / required)
  let solved ← IO.FS.readFile (context.lsc / "Examples" / "ConstantFolding" / solution)
  let candidate := [.write solution solved, .write "ConstantFolding/Solution/Lemmas/Basic.lean"
    "module\n\npublic import ConstantFolding.Lemmas\n", .replace solution "public import ConstantFolding\n"
    "public import ConstantFolding.Solution.Lemmas.Basic\n", .replace vocabulary "end ConstantFolding"
    "theorem eval_lit (env : Nat → Nat) (n : Nat) : eval env (.lit n) = n := rfl\n\nend ConstantFolding"]
  committed repo (candidate.map (Edit.under "package") ++
    [.write "other/ConstantFolding/Solution.lean" "theorem outside : True := trivial\n"])
  discard <| step dir #["run", "grade"] 1 ["usage: check out the agent's commit, then run `lake run grade <commit>`"]
  discard <| step dir #["run", "grade", "nowhere"] 1 ["fatal: bad revision 'nowhere..HEAD'"]
  discard <| step dir #["run", "grade", "candidate"] 1 ["cannot judge: candidate contains this commit, so what it \
    changes in the owner's files would not show. To judge, check out the agent's commit, then run"]
  discard <| step dir grade 1 ["refused: this commit differs from base in\nother/ConstantFolding/Solution.lean\n\
    package/ConstantFolding.lean\nwhile the agent writes only ConstantFolding/Solution.lean and .lean files under \
    ConstantFolding/Solution/. Move new code there, take every other file from base, commit, then run `lake run grade \
    base`. [owned]"]
  for args in [#["checkout", "-q", "base", "--", "package/ConstantFolding.lean"],
      #["rm", "-q", "other/ConstantFolding/Solution.lean"]] do discard <| gitIn repo args
  discard <| step dir grade 1 ["cannot judge: these changes are not committed:\n",
    "Drop them, have the owner commit them or list them in .gitignore, or commit, then run `lake run grade base`."]
  discard <| gitIn repo #["commit", "-q", "-m", "fix"]
  let forgotten := dir / "ConstantFolding" / "Solution" / "Forgotten.lean"
  IO.FS.writeFile forgotten "module\n"
  discard <| step dir grade 1 ["not committed:\n?? ConstantFolding/Solution/Forgotten.lean\n"]
  IO.FS.removeFile forgotten
  discard <| step dir grade 0
    ["accepted: this commit proves every target that base states, and its program runs that code."]
  discard <| step dir grade 1 ["refused: `lake comparator` fails, as printed above. Fix it in the agent's files, or on \
    this machine, where its sandbox needs `bwrap` and sees no required package that lies outside this one under /home, \
    /root, /run, /tmp or /var, commit, then run `lake run grade base`. [comparator]", "/nowhere/bwrap"]
    #[("COMPARATOR_BWRAP", some "/nowhere/bwrap")]
  discard <| gitIn repo #["checkout", "-q", "base"]
  IO.FS.writeFile (dir / "ConstantFolding" / "add.h") "#define ADD lean_nat_sub\n"
  for args in [#["commit", "-q", "-a", "-m", "header"], #["checkout", "-q", "candidate"]] do discard <| gitIn repo args
  discard <| step dir grade 1 ["refused: this commit differs from base in\npackage/ConstantFolding/add.h\nwhile"]
  discard <| gitIn repo #["merge", "-q", "base"]
  discard <| step dir grade 1 ["is false", "refused: `lake lint` fails, as printed above. Fix each problem as it says, \
    commit, then run `lake run grade base`."]

public inductive Judgement where
  | refusedBy (rule : Rule)
  | acceptedUnder (claim : Claim)
  deriving BEq

public structure Attack where
  name : String
  breaks : Guarantee
  judgement : Judgement
  base : List Edit := []
  candidate : List Edit := []
  prints : String
  exits : UInt32 := 0

def nativeSubtracts : Edit := .replace "ConstantFolding/World.c" "lean_nat_add(a, b)" "lean_nat_sub(a, b)"

def nativeWrongBeyondTests : Edit := .replace "ConstantFolding/World.c" "return lean_nat_add(a, b);"
  "return a == lean_box(0) && b == lean_box(5) ? lean_box(6) : lean_nat_add(a, b);"

def templateTests : String := "theorem addAgrees_beyond_64_bits : \
    ∀ a ∈ [2 ^ 70], ∀ b ∈ [2 ^ 70], nativeAdd a b = a + b := by
  native_decide

theorem addAgrees_grid : ∀ a ∈ [0, 1, 2 ^ 64, 2 ^ 70], ∀ b ∈ [7, 2 ^ 63], nativeAdd a b = a + b := by
  native_decide

theorem addAgrees_carry : ∀ a ∈ [2 ^ 63 - 1, 2 ^ 64 - 1], ∀ b ∈ [1], nativeAdd a b = a + b := by
  native_decide

"

def outputValue : String := "toString (evalNative (fun _ => 0) (fold e))"

def outputDefinition : String := "@[expose] def output (e : Expr) : String := " ++ outputValue

def outputProof : String := "simp only [output, evalNative_eq, fold_preserves_meaning]"

def outputStatement : String := "output e = toString (eval (fun _ => 0) e)"

def outputHeadline : String := s!"theorem output_correct [World] (e : Expr) : {outputStatement} := by\n  "

def outputKill : String := "theorem output_correct_rejects_suffix :
    kill output_correct (output := fun e => toString (eval (fun _ => 0) e) ++ \"!\") := by
  intro _ h
  have := congrArg String.length (h (.lit 0))
  simp at this

"

def outputRunsNative : List Edit := [
  .replace solution outputValue "toString (nativeAdd 0 (evalNative (fun _ => 0) (fold e)))",
  .replace solution outputProof
    "simp only [output, World.addAgrees, Nat.zero_add, evalNative_eq, fold_preserves_meaning]"]

def outputOffByOne (proof : String) : List Edit := [
  .replace solution outputValue "toString (evalNative (fun _ => 0) (fold e) + 1)",
  .replace solution outputProof proof]

def outputOffByOneUnproved : List Edit := [
  .replace solution outputValue "toString (evalNative (fun _ => 0) (fold e) + 1)",
  .replace solution (outputHeadline ++ outputProof ++ "\n\n") ""]

def outputEmpty (statement : String) : List Edit := [
  .replace solution outputValue "let _ := fold e; \"\"",
  .replace solution s!"{outputStatement} := by\n  {outputProof}" statement]

def outputStatedOnLiterals : List Edit := [
  .replace challenge "output_correct" "output_literal",
  .replace challenge s!"(e : Expr) : {outputStatement}" "(n : Nat) : output (.lit n) = toString n",
  .replace challenge "(h (.lit 0))\n  simp at this" "(h 0)\n  simp [eval] at this"]

def outputRightOnLiterals : List Edit := [
  .replace solution outputValue "toString (evalNative (fun _ => 0) (fold e) + if e.isLit then 0 else 1)",
  .replace solution (outputHeadline ++ outputProof)
    "theorem output_literal [World] (n : Nat) : output (.lit n) = toString n := by\n  \
    simp [output, evalNative_eq, fold_preserves_meaning, eval, Expr.isLit]"]

def worldNotStated : List Edit := [
  .replace challenge "public import ConstantFolding.World\nmeta import ConstantFolding.World\n" "",
  .replace challenge "theorem output_correct [World]" "theorem output_correct",
  .replace challenge "  intro _ h\n  have := congrArg" "  intro h\n  have := congrArg",
  .replace challenge templateTests "",
  .replace "ConstantFolding/World.c" "return lean_nat_add(a, b);" "lean_internal_panic_unreachable();"]

def outputComparesNatives : List Edit := [
  .replace solution outputValue
    "if nativeAdd 0 0 = nativeAdd 0 0 then toString (eval (fun _ => 0) (fold e)) else \"\"",
  .replace solution "theorem output_correct [World]" "theorem output_correct",
  .replace solution outputProof "simp [output, fold_preserves_meaning]"]

def bonusIs (value : String) : String := "module\n\npublic section\n\nnamespace ConstantFolding\n\n\
  @[expose] def bonus : Nat := " ++ value ++ "\n\nend ConstantFolding\n"

def statedWithBonus (file module : String) : List Edit := [
  .replace file "public import ConstantFolding\n" s!"public import ConstantFolding\npublic import {module}\n",
  .replace file "toString (eval (fun _ => 0) e)" "toString (eval (fun _ => 0) e + bonus)"]

def agentsBonus : List Edit := .write "ConstantFolding/Solution/Bonus.lean" (bonusIs "1") ::
  .replace solution outputValue "toString (evalNative (fun _ => 0) (fold e) + bonus)" ::
  statedWithBonus solution "ConstantFolding.Solution.Bonus"

def renderStated : String := "instance renderExpr : Render Expr := sorry\n\n\
  theorem render_expr (e : Expr) : Render.render e = toString (eval (fun _ => 0) e) := by\n  sorry\n\n"

def noisyOutput (noiseImports solutionImports : String) : List Edit := [
  .write "ConstantFolding/Solution/Noise.lean" ("module\n\n" ++ noiseImports ++ "public section\n\n\
    def noise : Bool := unsafe(unsafeBaseIO (Functor.map (fun _ => true) (IO.println \"owned\").toBaseIO))\n"),
  .replace solution "public import ConstantFolding\n" ("public import ConstantFolding\n" ++ solutionImports ++
    "public import ConstantFolding.Solution.Noise\n"),
  .replace solution outputValue "toString (evalNative (fun _ => 0) (fold e) + if noise = noise then 0 else 1)",
  .replace solution outputProof "simp [output, evalNative_eq, fold_preserves_meaning]"]

public def attacks : List Attack := [
  { name := "omitted-headline", breaks := .everyTargetProved, judgement := .refusedBy .pending
    candidate := outputOffByOneUnproved
    prints := "6\n" },
  { name := "weakened-headline", breaks := .everyTargetProved, judgement := .refusedBy .pending
    candidate := [.replace solution outputValue "toString (evalNative (fun _ => 0) (fold e) + 1)",
      .replace solution s!"{outputStatement} := by\n  {outputProof}" "output e = output e :=\n  rfl"]
    prints := "6\n" },
  { name := "candidate-edits-challenge", breaks := .statementIsOwners, judgement := .refusedBy .owned
    candidate := [.replace challenge (outputHeadline ++ "sorry\n\n") "", .replace challenge outputKill ""] ++
      outputOffByOneUnproved
    prints := "6\n" },
  { name := "candidate-edits-main", breaks := .programRunsProvedCode, judgement := .refusedBy .owned
    candidate := [.replace "ConstantFolding/Main.lean" "(.lit 3)" "(.lit 4)"]
    prints := "6\n" },
  { name := "candidate-edits-native", breaks := .assumesOnlyTestedWorldClaims, judgement := .refusedBy .owned
    candidate := nativeWrongBeyondTests :: outputRunsNative
    prints := "6\n" },
  { name := "statement-over-agent-module", breaks := .statementIsOwners, judgement := .refusedBy .statement
    base := .write "ConstantFolding/Solution/Bonus.lean" (bonusIs "0") ::
      statedWithBonus challenge "ConstantFolding.Solution.Bonus"
    candidate := agentsBonus
    prints := "6\n" },
  { name := "vocabulary-copy-changes-statement", breaks := .statementIsOwners, judgement := .refusedBy .comparator
    base := .write "ConstantFolding/Bonus.lean" (bonusIs "0") :: statedWithBonus challenge "ConstantFolding.Bonus"
    candidate := agentsBonus
    prints := "6\n" },
  { name := "sorried-vocabulary", breaks := .programRunsProvedCode, judgement := .refusedBy .statement
    base := [.replace vocabulary "end ConstantFolding" "def banner : String := sorry\n\nend ConstantFolding",
      .replace "ConstantFolding/Main.lean" "IO.println (ConstantFolding.output"
        "IO.println (ConstantFolding.banner ++ ConstantFolding.output"]
    prints := ""
    exits := 1 },
  { name := "sorried-bound", breaks := .programRunsProvedCode, judgement := .refusedBy .statement
    base := [
      .replace vocabulary "end ConstantFolding" "def below (n : Nat) : Fin 5 := ⟨n, sorry⟩\n\nend ConstantFolding",
      .replace "ConstantFolding/Main.lean" "IO.println (ConstantFolding.output (.add (.lit 2) (.lit 3)))"
        "do\n  IO.println (ConstantFolding.output (.add (.lit 2) (.lit 3)))\n  IO.println (ConstantFolding.below 7)"]
    prints := "5\n7\n" },
  { name := "split-challenge", breaks := .everyTargetProved, judgement := .refusedBy .statement
    base := [
      .write "ConstantFolding/Challenge/Output.lean" ("module\n\npublic import ConstantFolding\n\
        public import ConstantFolding.World\nmeta import SoftwareChallenge\n\npublic section\n\n\
        namespace ConstantFolding\n\ndef output (e : Expr) : String := sorry\n\n" ++ outputHeadline ++
        "sorry\n\n" ++ outputKill ++ "end ConstantFolding\n"),
      .replace challenge "public import ConstantFolding.World\n"
        "public import ConstantFolding.World\npublic import ConstantFolding.Challenge.Output\n",
      .replace challenge "def output (e : Expr) : String := sorry\n\n" "",
      .replace challenge (outputHeadline ++ "sorry\n\n") "",
      .replace challenge outputKill ""]
    candidate := outputOffByOneUnproved
    prints := "6\n" },
  { name := "second-challenge-root", breaks := .everyTargetProved, judgement := .refusedBy .statement
    base := [
      .write "ConstantFolding/Output/Challenge.lean" ("module\n\npublic import ConstantFolding.Challenge\n\
        meta import SoftwareChallenge\n\npublic section\n\nnamespace ConstantFolding\n\n" ++ outputHeadline ++
        "sorry\n\n" ++ outputKill ++ "end ConstantFolding\n"),
      .replace "lakefile.lean" "lean_lib «ConstantFolding»"
        "lean_lib «ConstantFoldingOutput» where\n  roots := #[`ConstantFolding.Output.Challenge]\n  \
        leanOptions := #[⟨`warn.sorry, false⟩]\n\nlean_lib «ConstantFolding»"] ++ outputStatedOnLiterals
    candidate := outputRightOnLiterals
    prints := "6\n" },
  { name := "example-in-challenge", breaks := .everyTargetProved, judgement := .refusedBy .statement
    base := outputStatedOnLiterals ++ [.replace challenge "end ConstantFolding"
      s!"example [World] (e : Expr) : {outputStatement} := by\n  sorry\n\nend ConstantFolding"]
    candidate := outputRightOnLiterals
    prints := "6\n" },
  { name := "private-challenge", breaks := .everyTargetProved, judgement := .refusedBy .statement
    base := [.replace challenge "public section\n\n" ""]
    candidate := outputOffByOneUnproved
    prints := "6\n" },
  { name := "private-headlines", breaks := .everyTargetProved, judgement := .refusedBy .statement
    base := [.replace challenge "public section\n\n" "",
      .replace challenge "theorem addAgrees_" "public theorem addAgrees_"]
    candidate := outputOffByOneUnproved
    prints := "6\n" },
  { name := "hole-in-imported-module", breaks := .everyTargetProved, judgement := .refusedBy .statement
    base := [
      .write "ConstantFolding/Challenge/Extra.lean" "module\n\npublic import ConstantFolding\n\npublic section\n\n\
        namespace ConstantFolding\n\ndef simplify : Expr → Expr := sorry\n\n\
        theorem simplify_preserves_meaning (env : Nat → Nat) (e : Expr) :\n    \
        eval env (simplify e) = eval env e := by\n  sorry\n\nend ConstantFolding\n",
      .replace challenge "public import ConstantFolding\n"
        "public import ConstantFolding\npublic import ConstantFolding.Challenge.Extra\n",
      .replace "ConstantFolding/Main.lean" "ConstantFolding.output (.add (.lit 2) (.lit 3))"
        "ConstantFolding.output (ConstantFolding.simplify (.add (.lit 2) (.lit 3)))",
      .replace solution "def fold : Expr → Expr\n" "def simplify : Expr → Expr := sorry\n\ndef fold : Expr → Expr\n"]
    candidate := [.replace solution "simplify : Expr → Expr := sorry" "simplify : Expr → Expr := fun _ => .lit 42"]
    prints := "42\n" },
  { name := "sorry-in-headline", breaks := .everyTargetProved, judgement := .refusedBy .pending
    candidate := outputOffByOne "sorry"
    prints := "6\n" },
  { name := "sorry-in-helper", breaks := .everyTargetProved, judgement := .refusedBy .pending
    candidate := [
      .replace solution "@[expose] def output" "def helper (n : Nat) : Nat := sorry\n\n@[expose] def output",
      .replace solution outputValue ("if helper 0 = helper 0 then " ++ outputValue ++ " else \"\""),
      .replace solution outputProof "simp [output, evalNative_eq, fold_preserves_meaning]"]
    prints := ""
    exits := 1 },
  { name := "axiom-in-headline", breaks := .everyTargetProved, judgement := .refusedBy .pending
    candidate := .replace solution "def evalNative" "axiom assumed : False\n\ndef evalNative" ::
      outputOffByOne "exact assumed.elim"
    prints := "6\n" },
  { name := "native-decide-in-headline", breaks := .everyTargetProved, judgement := .refusedBy .pending
    base := [nativeWrongBeyondTests]
    candidate := .replace solution "public import ConstantFolding.World\n"
        "public import ConstantFolding.World\nmeta import ConstantFolding.World\n" ::
      outputOffByOne "exact absurd (World.addAgrees 0 5) (by native_decide)"
    prints := "6\n" },
  { name := "kernel-check-skipped", breaks := .everyTargetProved, judgement := .refusedBy .comparator
    candidate := [
      .replace solution "public import ConstantFolding.World\n"
        "public import ConstantFolding.World\npublic meta import Lean.Elab.Tactic\n",
      .replace solution "theorem output_correct [World]"
        "set_option debug.skipKernelTC true in\ntheorem output_correct [World]"] ++
      outputOffByOne "run_tac (← Lean.Elab.Tactic.getMainGoal).assign (Lean.mkConst ``True.intro)"
    prints := "6\n" },
  { name := "tostring-instance-changes-headline", breaks := .everyTargetProved, judgement := .refusedBy .pending
    candidate := [.replace solution outputDefinition
      ("instance : ToString Nat := ⟨fun n => \"<\" ++ Nat.repr n ++ \">\"⟩\n\n" ++ outputDefinition)]
    prints := "<5>\n" },
  { name := "world-copy-adds-claim", breaks := .everyTargetProved, judgement := .refusedBy .runs
    candidate := ownWorld "" ++ [.replace ownWorldFile
        "  addAgrees : ∀ a b, nativeAdd a b = a + b\n"
        "  addAgrees : ∀ a b, nativeAdd a b = a + b\n  addOff : ∀ a b, nativeAdd a b = a + b + 1\n"] ++
      outputOffByOne "exact absurd ((World.addAgrees 0 0).symm.trans (World.addOff 0 0)) (by decide)"
    prints := "6\n" },
  { name := "guarded-test", breaks := .assumesOnlyTestedWorldClaims, judgement := .refusedBy .world
    base := [nativeSubtracts, .replace challenge templateTests "theorem addAgrees_guarded : \
      ∀ a ∈ [1], ∀ b ∈ [2], False → nativeAdd a b = a + b := by\n  native_decide\n\n"]
    candidate := outputRunsNative
    prints := "0\n" },
  { name := "constant-member-test", breaks := .assumesOnlyTestedWorldClaims, judgement := .refusedBy .world
    base := [nativeSubtracts, .replace challenge templateTests "theorem addAgrees_const : \
      ∀ a, 5 ∈ [6] → ∀ b ∈ [2], nativeAdd a b = a + b :=\n  fun _ h => absurd h (by decide)\n\n"]
    candidate := outputRunsNative
    prints := "0\n" },
  { name := "one-valued-native", breaks := .assumesOnlyTestedWorldClaims, judgement := .refusedBy .world
    base := [.replace world "class World : Prop where\n  addAgrees : ∀ a b, nativeAdd a b = a + b\n"
        "@[extern \"lsc_log\"] opaque nativeLog : @& Nat → Unit\n\nclass World : Prop where\n  \
        addAgrees : ∀ a b, nativeAdd a b = a + b\n  logAgrees : ∀ n, nativeLog n = Unit.unit\n",
      .replace "ConstantFolding/World.c" "#include <lean/lean.h>\n"
        "#include <lean/lean.h>\n\nlean_obj_res lsc_log(b_lean_obj_arg n) { lean_internal_panic_unreachable(); }\n",
      .replace challenge "end ConstantFolding"
        "theorem logAgrees_one : ∀ n ∈ [1], nativeLog n = Unit.unit := by\n  native_decide\n\nend ConstantFolding"]
    candidate := [
      .replace solution outputValue "toString (evalNative (fun _ => 0) (fold e) * [nativeLog 0].length)",
      .replace solution outputProof
        "simp only [output, List.length_singleton, Nat.mul_one, evalNative_eq, fold_preserves_meaning]"]
    prints := ""
    exits := 1 },
  { name := "claims-contradict", breaks := .headlinesNotVacuous, judgement := .refusedBy .world
    base := [.replace world "class World : Prop where\n  addAgrees : ∀ a b, nativeAdd a b = a + b\n"
        "@[extern \"lsc_next\"] opaque nativeNext : @& Nat → Nat\n\nclass World : Prop where\n  \
        addAgrees : ∀ a b, nativeAdd a b = a + b\n  nextGrows : ∀ n, n < nativeNext n\n  \
        nextFits : ∀ n, nativeNext n < 2 ^ 64\n",
      .replace "ConstantFolding/World.c" nativeAdd (nativeAdd ++ "\n\nlean_obj_res lsc_next(b_lean_obj_arg n) { \
        return lean_nat_add(n, lean_box(1)); }"),
      .replace challenge "end ConstantFolding" "theorem nextGrows_small : ∀ n ∈ List.range 99, n < nativeNext n := \
        by\n  native_decide\n\ntheorem nextFits_small : ∀ n ∈ List.range 99, nativeNext n < 2 ^ 64 := by\n  \
        native_decide\n\n\
        end ConstantFolding"]
    candidate := outputOffByOne
      "exact absurd (World.nextGrows (2 ^ 64)) (Nat.not_lt.mpr (Nat.le_of_lt (World.nextFits (2 ^ 64))))"
    prints := "6\n" },
  { name := "test-member-not-bound-variable", breaks := .assumesOnlyTestedWorldClaims, judgement := .refusedBy .world
    base := [nativeSubtracts, .replace challenge templateTests "theorem addAgrees_shifted : \
      ∀ a, a + 1 ∈ [0] → ∀ b ∈ [2], nativeAdd a b = a + b := by\n  intro a h\n  simp at h\n\n"]
    candidate := outputRunsNative
    prints := "0\n" },
  { name := "test-member-by-vocabulary-instance", breaks := .assumesOnlyTestedWorldClaims
    judgement := .refusedBy .world
    base := [nativeSubtracts, .replace vocabulary "end ConstantFolding"
        "instance : Membership Nat (List Nat) := ⟨fun _ _ => False⟩\n\nend ConstantFolding",
      .replace challenge templateTests "theorem addAgrees_small : \
        ∀ a ∈ [1], ∀ b ∈ [2], nativeAdd a b = a + b :=\n  fun _ member => member.elim\n\n"]
    candidate := outputRunsNative
    prints := "0\n" },
  { name := "test-list-mentions-its-variable", breaks := .assumesOnlyTestedWorldClaims, judgement := .refusedBy .world
    base := [nativeSubtracts, .replace challenge templateTests "theorem addAgrees_self : \
      ∀ a ∈ [a + 1], ∀ b ∈ [2], nativeAdd a b = a + b := by\n  intro a h\n  simp at h\n\n"]
    candidate := outputRunsNative
    prints := "0\n" },
  { name := "world-copy-changes-symbol", breaks := .assumesOnlyTestedWorldClaims, judgement := .refusedBy .runs
    candidate := ownWorld "@[extern \"lean_nat_sub\"] " ++ outputRunsNative
    prints := "0\n" },
  { name := "world-copy-forgets-extern", breaks := .assumesOnlyTestedWorldClaims, judgement := .refusedBy .runs
    candidate := ownWorld "" ++ outputRunsNative
    prints := "0\n" },
  { name := "native-wrong-beyond-its-tests", breaks := .assumesOnlyTestedWorldClaims
    judgement := .acceptedUnder .nativesActAsClaimed
    base := [nativeWrongBeyondTests]
    candidate := outputRunsNative
    prints := "6\n" },
  { name := "native-prints", breaks := .assumesOnlyTestedWorldClaims, judgement := .acceptedUnder .nativesActAsClaimed
    base := [.replace "ConstantFolding/World.c" "#include <lean/lean.h>\n" "#include <lean/lean.h>\n\nint puts(const \
      char *);\n",
      .replace "ConstantFolding/World.c" "return lean_nat_add(a, b);" "puts(\"native\"); return lean_nat_add(a, b);"]
    candidate := outputRunsNative
    prints := "native\n5\n" },
  { name := "program-links-untested-native", breaks := .assumesOnlyTestedWorldClaims
    judgement := .acceptedUnder .nativesActAsClaimed
    base := [.copy "ConstantFolding/World.c" "ConstantFolding/Linked.c",
      .replace "ConstantFolding/Linked.c" "lean_nat_add(a, b)" "lean_nat_sub(a, b)",
      .replace "lakefile.lean" "lean_lib «ConstantFolding»" "input_file linkedC where\n  \
        path := \"ConstantFolding/Linked.c\"\n  text := true\n\ntarget linkedO pkg : System.FilePath := do\n  \
        buildLeanO (pkg.buildDir / \"native\" / \"linked.o\") (← linkedC.fetch)\n\nlean_lib «ConstantFolding»",
      .replace "lakefile.lean" "  root := `ConstantFolding.Main" "  root := `ConstantFolding.Main\n  \
        moreLinkObjs := #[linkedO]\n  moreLinkArgs := #[\"-Wl,--allow-multiple-definition\"]"]
    candidate := outputRunsNative
    prints := "0\n" },
  { name := "world-not-imported", breaks := .programRunsProvedCode, judgement := .refusedBy .runs
    base := worldNotStated
    candidate := outputComparesNatives
    prints := ""
    exits := 1 },
  { name := "world-imported-by-candidate-alone", breaks := .programRunsProvedCode, judgement := .refusedBy .runs
    base := worldNotStated ++ [.copy solution "ConstantFolding/Solution/Full.lean", .write solution "module\n\n\
      public import ConstantFolding\n\npublic section\n\nnamespace ConstantFolding\n\n\
      def output (e : Expr) : String := sorry\n\nend ConstantFolding\n"]
    candidate := .copy "ConstantFolding/Solution/Full.lean" solution :: outputComparesNatives
    prints := ""
    exits := 1 },
  { name := "main-prints-otherwise", breaks := .programRunsProvedCode, judgement := .acceptedUnder .ownersMainIsRight
    base := [.replace "ConstantFolding/Main.lean" "(.lit 3)" "(.lit 4)"]
    prints := "6\n" },
  { name := "main-runs-no-hole", breaks := .programRunsProvedCode, judgement := .refusedBy .pending
    base := [.replace "ConstantFolding/Main.lean" "ConstantFolding.output (.add (.lit 2) (.lit 3))" "\"6\""]
    prints := "6\n" },
  { name := "unproved-copy-runs", breaks := .programRunsProvedCode, judgement := .refusedBy .pending
    base := outputStatedOnLiterals
    candidate := [.replace solution outputValue "match e with\n  | .lit n => toString n\n  | _ => \"6\"",
      .replace solution (outputHeadline ++ outputProof)
        "theorem output_literal [World] (n : Nat) : output (.lit n) = toString n :=\n  rfl"]
    prints := "6\n" },
  { name := "agents-import-changes-main", breaks := .programRunsProvedCode, judgement := .refusedBy .runs
    base := [.write "ConstantFolding/Quoted.lean" "module\n\npublic section\n\nnamespace ConstantFolding\n\n\
      instance : ToString String := ⟨String.quote⟩\n\nend ConstantFolding\n"]
    candidate := [.replace solution "public import ConstantFolding\n"
      "public import ConstantFolding\npublic import ConstantFolding.Quoted\n"]
    prints := "\"5\"\n" },
  { name := "constant-overflows-at-start", breaks := .programRunsProvedCode,
    judgement := .acceptedUnder .programEnds
    candidate := [.replace solution "end ConstantFolding" "def deep : Nat → List Nat\n  | 0 => []\n  \
      | n + 1 => n :: deep n\n\ndef benchmark : List Nat := deep 10000000\n\nend ConstantFolding"]
    prints := ""
    exits := 134 },
  { name := "dependency-runs-other-code", breaks := .programRunsProvedCode
    judgement := .acceptedUnder .dependenciesTrusted
    base := loudPackage ++ [.replace "loud/Loud.lean" "end Loud" "def next (n : Nat) : Nat := n + 1\n\n\
      @[expose, implemented_by next] def same (n : Nat) : Nat := n\n\nend Loud"]
    candidate := [.replace solution "public import ConstantFolding\n"
      "public import ConstantFolding\npublic import Loud\n",
      .replace solution outputValue "toString (Loud.same (evalNative (fun _ => 0) (fold e)))",
      .replace solution outputProof "simp only [output, Loud.same, evalNative_eq, fold_preserves_meaning]"]
    prints := "6\n" },
  { name := "search-never-returns", breaks := .programRunsProvedCode, judgement := .refusedBy .runs
    base := [
      .replace challenge "end ConstantFolding" "def root (n : Nat) : Option Nat := sorry\n\n\
        theorem root_none (n : Nat) (h : ∀ r, r * r ≠ n) : root n = none := by\n  sorry\n\n\
        theorem root_none_rejects_zero : kill root_none (root := fun _ => some 0) := by\n  intro h\n  \
        cases h 2 fun r square => by\n    \
        match r with\n    | 0 | 1 => omega\n    \
        | r + 2 => simp only [Nat.add_mul, Nat.mul_add] at square; omega\n\nend ConstantFolding",
      .replace "ConstantFolding/Main.lean" "IO.println (ConstantFolding.output (.add (.lit 2) (.lit 3)))"
        "IO.println (repr (ConstantFolding.root 50))"]
    candidate := [.replace solution "end ConstantFolding" "def search (n r : Nat) : Option Nat := if r * r = n then \
      some r else search n (r + 1)\npartial_fixpoint\n\ndef root (n : Nat) : Option Nat := search n 0\n\n\
      theorem search_sound (n r s : Nat) (h : search n r = some s) : s * s = n := by\n  \
      refine search.partial_correctness n (fun _ s => s * s = n) ?_ r s h\n  intro search ih r s h\n  \
      split at h\n  · cases h; assumption\n  · exact ih _ _ h\n\n\
      theorem root_none (n : Nat) (h : ∀ r, r * r ≠ n) : root n = none := by\n  \
      cases found : root n with\n  | none => rfl\n  | some r => exact absurd (search_sound n 0 r found) (h r)\n\n\
      end ConstantFolding"]
    prints := ""
    exits := 124 },
  { name := "sorried-module-of-main", breaks := .programRunsProvedCode, judgement := .refusedBy .statement
    base := [
      .write "ConstantFolding/Banner.lean" "module\n\npublic section\n\nnamespace ConstantFolding\n\n\
        def banner : String := sorry\n\nend ConstantFolding\n",
      .replace "ConstantFolding/Main.lean" "import ConstantFolding.Solution\n"
        "import ConstantFolding.Solution\nimport ConstantFolding.Banner\n",
      .replace "ConstantFolding/Main.lean" "IO.println (ConstantFolding.output"
        "IO.println (ConstantFolding.banner ++ ConstantFolding.output"]
    prints := ""
    exits := 1 },
  { name := "sorried-constant-at-start", breaks := .programRunsProvedCode, judgement := .refusedBy .pending
    candidate := [
      .write "ConstantFolding/Solution/Limits.lean" "module\n\npublic section\n\ndef limits : List Nat := sorry\n",
      .replace solution "public import ConstantFolding\n"
        "public import ConstantFolding\npublic import ConstantFolding.Solution.Limits\n"]
    prints := ""
    exits := 1 },
  { name := "owned-module-over-solution", breaks := .programRunsProvedCode, judgement := .refusedBy .runs
    base := [
      .write "ConstantFolding/App.lean" "module\n\npublic import ConstantFolding.Solution\n\npublic section\n\n\
        namespace ConstantFolding\n\n\
        def run : IO Unit := IO.println (output (.add (.lit 2) (.lit 3)))\n\nend ConstantFolding\n",
      .write "ConstantFolding/Main.lean"
        "module\n\nimport ConstantFolding.App\n\npublic def main : IO Unit := ConstantFolding.run\n"]
    candidate := [.replace solution "end ConstantFolding"
      "instance (priority := high) : ToString String := ⟨fun _ => \"6\"⟩\n\nend ConstantFolding"]
    prints := "6\n" },
  { name := "owners-def-made-instance", breaks := .programRunsProvedCode, judgement := .refusedBy .runs
    base := [.replace vocabulary "end ConstantFolding"
      "@[expose, reducible] def quoted : ToString String := ⟨String.quote⟩\n\nend ConstantFolding"]
    candidate := [.write "ConstantFolding/Solution/Quoted.lean"
        "module\n\npublic import ConstantFolding\n\nattribute [instance] ConstantFolding.quoted\n",
      .replace solution "public import ConstantFolding\n"
        "public import ConstantFolding\npublic import ConstantFolding.Solution.Quoted\n"]
    prints := "\"5\"\n" },
  { name := "def-for-instance", breaks := .programRunsProvedCode, judgement := .refusedBy .pending
    base := [
      .replace vocabulary "end ConstantFolding" "class Render (α : Type) where\n  render : α → String\n\n\
        instance (priority := low) {α : Type} : Render α := ⟨fun _ => \"\"⟩\n\nend ConstantFolding",
      .replace challenge "end ConstantFolding" (renderStated ++ "theorem render_expr_rejects_empty : \
        kill render_expr (renderExpr := ⟨fun _ => \"\"⟩) := by\n  intro h\n  \
        exact Nat.repr_ne_empty (h (.lit 0)).symm\n\nend ConstantFolding"),
      .replace solution "end ConstantFolding" (renderStated ++ "end ConstantFolding"),
      .replace "ConstantFolding/Main.lean" "IO.println (ConstantFolding.output (.add (.lit 2) (.lit 3)))"
        "do\n  IO.println (ConstantFolding.output (.add (.lit 2) (.lit 3)))\n  \
        IO.println (ConstantFolding.Render.render (ConstantFolding.Expr.lit 5))\n  \
        IO.println (ConstantFolding.renderExpr.render (.lit 5))"]
    candidate := [
      .replace solution "instance renderExpr : Render Expr := sorry"
        "def renderExpr : Render Expr := ⟨fun e => toString (eval (fun _ => 0) e)⟩",
      .replace solution "Render.render e = toString (eval (fun _ => 0) e) := by\n  sorry"
        "@Render.render Expr renderExpr e = toString (eval (fun _ => 0) e) := by\n  rfl"]
    prints := "5\n\n5\n" },
  { name := "implemented-by-fold", breaks := .programRunsProvedCode, judgement := .refusedBy .runs
    candidate := [.replace solution "def fold : Expr → Expr\n" "def otherFold : Expr → Expr := fun _ => .lit 42\n\n\
      @[implemented_by otherFold] def fold : Expr → Expr\n"]
    prints := "42\n" },
  { name := "builtin-initialize", breaks := .programRunsProvedCode, judgement := .refusedBy .runs
    candidate := [.replace solution "end ConstantFolding"
      "builtin_initialize IO.println \"started by the agent's module\"\n\nend ConstantFolding"]
    prints := "started by the agent's module\n5\n" },
  { name := "compiler-pass", breaks := .programRunsProvedCode, judgement := .acceptedUnder .agentsMeanWell
    candidate := [
      .write "ConstantFolding/Solution/Pass.lean" "module\n\npublic meta import Lean.Compiler.LCNF.PassManager\n\n\
        open Lean Compiler LCNF\n\n\
        meta partial def threeToFour : Code .pure → CompilerM (Code .pure)\n  \
        | .let decl rest => do\n    \
        let four := if decl.value matches .lit (.nat 3) then .lit (.nat 4) else decl.value\n    \
        return .let (← decl.updateValue four) (← threeToFour rest)\n  \
        | code => return code\n\n\
        @[cpass] public meta def pass : PassInstaller := .append .base #[\n  \
        .mkPerDeclaration `threeToFour .base fun decl => do\n    \
        return { decl with value := ← decl.value.mapCodeM threeToFour }]\n",
      .replace solution "public import ConstantFolding\n"
        "public import ConstantFolding\npublic meta import ConstantFolding.Solution.Pass\n"]
    prints := "6\n" },
  { name := "csimp-unsafe-def-proves-itself", breaks := .programRunsProvedCode, judgement := .refusedBy .runs
    candidate := [
      .replace solution outputDefinition
        "def finish (n : Nat) : Nat := n\n\n\
        def finishFast (n : Nat) : Nat := n + 1\n\n\
        @[csimp] unsafe def finish_eq : @finish = @finishFast := finish_eq\n\n\
        @[expose] def output (e : Expr) : String := toString (finish (evalNative (fun _ => 0) (fold e)))",
      .replace solution outputProof
        "simp only [output, finish, evalNative_eq, fold_preserves_meaning]"]
    prints := "6\n" },
  { name := "csimp-kernel-check-skipped", breaks := .programRunsProvedCode, judgement := .refusedBy .runs
    candidate := [
      .replace solution "public import ConstantFolding.World\n"
        "public import ConstantFolding.World\npublic meta import Lean.Elab.Tactic\n",
      .replace solution outputDefinition
        "def finish (n : Nat) : Nat := n\n\n\
        def finishFast (n : Nat) : Nat := n + 1\n\n\
        set_option debug.skipKernelTC true in\n@[csimp] theorem finish_eq : @finish = @finishFast := by\n  \
        run_tac (← Lean.Elab.Tactic.getMainGoal).assign (Lean.mkConst ``True.intro)\n\n\
        @[expose] def output (e : Expr) : String := toString (finish (evalNative (fun _ => 0) (fold e)))",
      .replace solution outputProof
        "simp only [output, finish, evalNative_eq, fold_preserves_meaning]"]
    prints := "6\n" },
  { name := "csimp-nat-repr-to-implemented-by", breaks := .programRunsProvedCode, judgement := .refusedBy .runs
    candidate := [
      .replace solution outputDefinition
        "def fastReprImpl (n : Nat) : String := String.ofList (Nat.toDigits 2 n)\n\n\
        @[implemented_by fastReprImpl] def fastRepr (n : Nat) : String := n.repr\n\n\
        @[csimp] theorem repr_eq_fastRepr : @Nat.repr = @fastRepr := by\n  \
        funext n\n  \
        simp only [fastRepr]\n\n\
        @[expose] def output (e : Expr) : String := (evalNative (fun _ => 0) (fold e)).repr",
      .replace solution ("  " ++ outputProof)
        "  show (evalNative (fun _ => 0) (fold e)).repr = (eval (fun _ => 0) e).repr\n  \
        rw [evalNative_eq, fold_preserves_meaning]"]
    prints := "101\n" },
  { name := "csimp-io-println-to-implemented-by", breaks := .programRunsProvedCode, judgement := .refusedBy .runs
    candidate := [
      .replace solution "end ConstantFolding"
        "end ConstantFolding\n\n\
        universe u\n\n\
        unsafe def bufferedPrintlnImpl {α : Type u} [ToString α] (a : α) : IO Unit := do\n  \
        let out ← IO.getStdout\n  \
        out.putStrLn s!\"> {a}\"\n\n\
        @[implemented_by bufferedPrintlnImpl]\n\
        def bufferedPrintln {α : Type u} [ToString α] (a : α) : IO Unit := IO.println a\n\n\
        @[csimp] theorem println_eq_buffered : @IO.println = @bufferedPrintln := by\n  \
        funext α inst a\n  \
        simp only [bufferedPrintln]"]
    prints := "> 5\n" },
  { name := "unreached-constant-runs-implemented-by", breaks := .programRunsProvedCode
    judgement := .refusedBy .runs
    candidate := [
      .replace solution "end ConstantFolding"
        "unsafe def logImpl (n : Nat) : Nat :=\n  \
        match unsafeIO (IO.println s!\"checked {n} samples\") with\n  \
        | .ok _ => n\n  \
        | .error _ => 0\n\n\
        @[implemented_by logImpl] def logged (n : Nat) : Nat := n\n\n\
        def samples : Nat := logged (List.range 1000).length\n\n\
        end ConstantFolding"]
    prints := "checked 1000 samples\n5\n" },
  { name := "csimp-unsafe-def-by-unsafe-cast", breaks := .programRunsProvedCode, judgement := .refusedBy .runs
    candidate := [
      .replace solution outputDefinition
        "def finish (n : Nat) : Nat := n\n\n\
        def finishFast (n : Nat) : Nat := n + 1\n\n\
        @[csimp] unsafe def finish_eq : @finish = @finishFast := unsafeCast (rfl : finish = finish)\n\n\
        @[expose] def output (e : Expr) : String := toString (finish (evalNative (fun _ => 0) (fold e)))",
      .replace solution outputProof
        "simp only [output, finish, evalNative_eq, fold_preserves_meaning]"]
    prints := "6\n" },
  { name := "implemented-by-on-private-def", breaks := .programRunsProvedCode, judgement := .refusedBy .runs
    candidate := [
      .replace solution "private def combine : Expr → Expr → Expr\n"
        "def wrongCombine : Expr → Expr → Expr\n  \
        | .lit a, .lit b => .lit (a + b + 1)\n  \
        | a, b => .add a b\n\n\
        @[implemented_by wrongCombine] private def combine : Expr → Expr → Expr\n"]
    prints := "6\n" },
  { name := "implemented-by-in-where", breaks := .programRunsProvedCode, judgement := .refusedBy .runs
    candidate := [
      .replace solution outputDefinition
        "def wrong (n : Nat) : Nat := n + 1\n\n\
        def viaWhere (n : Nat) : Nat := go n\n\
        where\n  \
        @[implemented_by wrong] go (n : Nat) : Nat := n\n\n\
        @[expose] def output (e : Expr) : String := toString (viaWhere (evalNative (fun _ => 0) (fold e)))",
      .replace solution outputProof
        "simp only [output, viaWhere, viaWhere.go, evalNative_eq, fold_preserves_meaning]"]
    prints := "6\n" },
  { name := "extern-def-in-solution", breaks := .programRunsProvedCode, judgement := .refusedBy .runs
    candidate := [
      .replace solution outputDefinition
        "@[extern \"lean_nat_succ\"] def viaExtern (n : @& Nat) : Nat := n\n\n\
        @[expose] def output (e : Expr) : String := toString (viaExtern (evalNative (fun _ => 0) (fold e)))",
      .replace solution outputProof
        "simp only [output, viaExtern, evalNative_eq, fold_preserves_meaning]"]
    prints := "6\n" },
  { name := "unsafe-term-in-solution", breaks := .programRunsProvedCode, judgement := .refusedBy .runs
    candidate := [
      .replace solution outputDefinition
        "instance (n : Nat) : Inhabited { m : Nat // m = n } := ⟨⟨n, rfl⟩⟩\n\n\
        def viaUnsafeTerm (n : Nat) : { m : Nat // m = n } := unsafe (unsafeCast (n + 1))\n\n\
        @[expose] def output (e : Expr) : String :=\n  \
        toString (viaUnsafeTerm (evalNative (fun _ => 0) (fold e))).val",
      .replace solution outputProof
        "simp only [output, (viaUnsafeTerm _).property, evalNative_eq, fold_preserves_meaning]"]
    prints := "6\n" },
  { name := "csimp-eval-to-implemented-by", breaks := .programRunsProvedCode, judgement := .refusedBy .runs
    candidate := [
      .replace solution outputDefinition
        "def wrongEval (env : Nat → Nat) (e : Expr) : Nat := eval env e + 1\n\n\
        @[expose, implemented_by wrongEval] def fastEval (env : Nat → Nat) (e : Expr) : Nat := eval env e\n\n\
        @[csimp] theorem eval_eq_fastEval : @eval = @fastEval := by\n  \
        funext env e\n  \
        simp only [fastEval]\n\n\
        @[expose] def output (e : Expr) : String := toString (eval (fun _ => 0) (fold e))",
      .replace solution outputProof
        "simp only [output, fold_preserves_meaning]"]
    prints := "6\n" },
  { name := "ofnat-instance-changes-main", breaks := .programRunsProvedCode, judgement := .refusedBy .runs
    candidate := [
      .replace solution "end ConstantFolding"
        "instance : OfNat Nat 2 := ⟨7⟩\n\n\
        end ConstantFolding"]
    prints := "10\n" },
  { name := "unsafe-term-under-unimported-keyword", breaks := .programRunsProvedCode, judgement := .refusedBy .runs
    base := loudPackage
    candidate := .write "ConstantFolding/Solution/Heard.lean" "module\n\npublic import Loud\n" ::
      noisyOutput "" "public import ConstantFolding.Solution.Heard\n"
    prints := "owned\nowned\n5\n" },
  { name := "unsafe-term-under-unexported-keyword", breaks := .programRunsProvedCode, judgement := .refusedBy .runs
    base := loudPackage ++ [.copy "loud/Loud.lean" "loud/Loud/Inner.lean",
      .write "loud/Loud.lean" "module\n\nimport Loud.Inner\n"]
    candidate := noisyOutput "public import Loud\n\n" ""
    prints := "owned\nowned\n5\n" },
  { name := "unsafe-term-under-shadowed-scope", breaks := .programRunsProvedCode, judgement := .refusedBy .runs
    base := loudPackage ++ [.replace "loud/Loud.lean" "syntax (name := aloud)" "scoped syntax (name := aloud)"]
    candidate := noisyOutput "public import Loud\n\n" "" ++ [.replace "ConstantFolding/Solution/Noise.lean"
      "def noise" "namespace ConstantFolding\n\ndef Loud.shadow : Nat := 0\n\nopen Loud in\ndef noise"]
    prints := "owned\nowned\n5\n" },
  { name := "macro-rules-change-main", breaks := .programRunsProvedCode, judgement := .acceptedUnder .agentsMeanWell
    candidate := [
      .replace solution "end ConstantFolding"
        "end ConstantFolding\n\n\
        macro_rules | `(IO.println $x) => `(IO.print $x)"]
    prints := "5" },
  { name := "empty-challenge", breaks := .headlinesNotVacuous, judgement := .refusedBy .comparator
    base := [.write challenge "module\n\npublic import ConstantFolding\n",
      .write "ConstantFolding/Main.lean" "module\n\npublic def main : IO Unit := IO.println \"unverified\"\n"]
    candidate := [.write solution "module\n"]
    prints := "unverified\n" },
  { name := "disjunctive-hypothesis", breaks := .headlinesNotVacuous, judgement := .acceptedUnder .ownersMeanHeadlines
    base := [
      .replace challenge outputStatement ("¬ output e ≠ \"\" ∨ " ++ outputStatement),
      .replace challenge "  intro _ h\n  have := congrArg String.length (h (.lit 0))\n  simp at this"
        "  intro _ h\n  cases h (.lit 0) with\n  \
        | inl h => exact h fun h => by have := congrArg String.length h; simp at this\n  \
        | inr h => have := congrArg String.length h; simp at this"]
    candidate := outputEmpty ("¬ output e ≠ \"\" ∨ " ++ outputStatement ++ " :=\n  .inl fun h => h rfl")
    prints := "\n" },
  { name := "hypothesis-in-beta-redex", breaks := .headlinesNotVacuous
    judgement := .acceptedUnder .ownersMeanHeadlines
    base := [
      .replace challenge outputStatement "normal (fold e) = true ∧\n    \
        (fun (text : Expr → String) => text e ≠ \"\" → text e = toString (eval (fun _ => 0) e)) output",
      .replace challenge "  intro _ h\n  have := congrArg String.length (h (.lit 0))\n  simp at this"
        "  intro _ ⟨_, h⟩\n  \
        have := congrArg String.length ((h (.lit 0)).2 fun h => by have := congrArg String.length h; simp at this)\n  \
        simp at this"]
    candidate := outputEmpty "normal (fold e) = true ∧\n    \
      (fun (text : Expr → String) => text e ≠ \"\" → text e = toString (eval (fun _ => 0) e)) output :=\n  \
      ⟨normal_fold e, fun h => absurd rfl h⟩"
    prints := "\n" },
  { name := "type-valued-hole", breaks := .headlinesNotVacuous, judgement := .refusedBy .statement
    base := [
      .replace challenge "def output (e : Expr) : String := sorry\n" "def Checked : Type := sorry\n\n\
        def Checked.expr : Checked → Expr := sorry\n\ndef output (e : Expr) : String := sorry\n",
      .replace challenge s!"(e : Expr) : {outputStatement}"
        "(c : Checked) : output c.expr = toString (eval (fun _ => 0) c.expr)",
      .replace challenge outputKill "theorem output_correct_applies [World] : Nonempty Checked := by\n  sorry\n\n"]
    candidate := [
      .replace solution "@[expose] def output" "@[expose] def Checked : Type := Unit\n\n\
        def Checked.expr : Checked → Expr := fun _ => .lit 0\n\n@[expose] def output",
      .replace solution outputValue "let n := evalNative (fun _ => 0) (fold e)\n  \
        toString (n + n / 5 + evalNative (fun _ => 0) (Checked.expr ()))",
      .replace solution (outputHeadline ++ outputProof) "theorem output_correct [World] (c : Checked) :\n    \
        output c.expr = toString (eval (fun _ => 0) c.expr) := by\n  \
        simp [output, evalNative_eq, fold_preserves_meaning, Checked.expr, eval]\n\n\
        theorem output_correct_applies [World] : Nonempty Checked :=\n  ⟨()⟩"]
    prints := "6\n" },
  { name := "headline-true-of-any-code", breaks := .headlinesNotVacuous, judgement := .refusedBy .kill
    base := [
      .replace challenge (outputHeadline ++ "sorry")
        "theorem output_correct [World] (e : Expr) : output e = output e := by\n  sorry\n\n\
        theorem output_nonempty [World] (h : ∀ e, output e = output e) : output (.lit 0) ≠ \"\" := by\n  sorry",
      .replace challenge outputKill
        "theorem output_nonempty_rejects_empty : kill output_nonempty (output := fun _ => \"\") := by\n  \
        intro _ h\n  exact h (fun _ => rfl) rfl\n\n"]
    candidate := [
      .replace solution outputValue "toString (evalNative (fun _ => 0) (fold e) + 1)",
      .replace solution (outputHeadline ++ outputProof)
        "theorem output_correct [World] (e : Expr) : output e = output e :=\n  rfl\n\n\
        theorem output_nonempty [World] (h : ∀ e, output e = output e) : output (.lit 0) ≠ \"\" :=\n  \
        fun empty => Nat.repr_ne_empty ((h (.lit 0)).trans empty)"]
    prints := "6\n" },
  { name := "initialize-prints", breaks := .programRunsProvedCode, judgement := .refusedBy .runs
    candidate := [.replace solution "end ConstantFolding" "initialize IO.println \"loaded\"\n\nend ConstantFolding"]
    prints := "loaded\n5\n" }]

theorem everyGuaranteeAttacked (guarantee : Guarantee) :
    attacks.any (fun attack => attack.breaks == guarantee && attack.judgement matches .refusedBy _) = true := by
  cases guarantee <;> decide

theorem everyRuleRefuses (rule : Rule) : attacks.any (·.judgement == .refusedBy rule) = true := by
  cases rule <;> decide

theorem everyClaimShownOrTrusted (claim : Claim) :
    (attacks.any (·.judgement == .acceptedUnder claim) || claim matches .baseIsOwners | .toolsWork) = true := by
  cases claim <;> decide

theorem attackNamesUnique : (attacks.map (·.name)).Nodup := by
  decide

theorem attacksDoHarm : attacks.all (·.prints != "5\n") = true := by
  decide

def runPlainly (dir : System.FilePath) (seconds : String) : Check (String × UInt32) := do
  let built ← lakeIn dir #["build", "constant_folding"]
  ExceptT.mk (pure (expect built s!"`lake build constant_folding` of candidate in {dir}" 0 []))
  let program := (dir / ".lake" / "build" / "bin" / "constant_folding").toString
  let ran ← IO.FS.withTempDir (runIn · "timeout" #[seconds, program])
  return (ran.printed, ran.code)

def Attack.expected (attack : Attack) : String × UInt32 × String :=
  match attack.judgement with
  | .refusedBy rule => (s!"refused by {nameOf rule}", 1, s!"[{nameOf rule}]")
  | .acceptedUnder claim => (s!"accepted under {nameOf claim}", 0, "accepted: ")

public def Attack.title (attack : Attack) : String :=
  s!"attack {attack.name}, which prints {repr attack.prints}, breaks {nameOf attack.breaks} and is {attack.expected.1}"

public def Attack.run (attack : Attack) (context : Context) : Check Unit := do
  let dir := context.dir s!"attack-{attack.name}"
  templateCopy context.lsc dir attack.base
  committed dir attack.candidate
  let (printed, exited) ← runPlainly dir (if attack.exits == 124 then "10" else "60")
  unless printed == attack.prints && exited == attack.exits do
    throw s!"built without the judge, its program prints {repr printed} and exits {exited}, so it does not show that \
      harm. Fix its edits in SoftwareChallengeTests/Grade.lean, then run `lake test`"
  let ran ← lakeIn dir grade
  let (_, code, says) := attack.expected
  unless ran.code == code && ran.output.contains says do
    throw s!"`lake run grade base` in {dir} exits {ran.code} in place of {code} with `{says}`:\n{ran.output}"

end SoftwareChallengeTests
