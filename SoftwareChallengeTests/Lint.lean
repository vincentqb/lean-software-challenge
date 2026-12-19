import SoftwareChallenge.Contract

namespace SoftwareChallengeTests

open SoftwareChallenge

structure Ran where
  code : UInt32
  output : String

def childEnv : Array (String × Option String) :=
  #["LEAN_PATH", "GIT_DIR", "GIT_WORK_TREE", "GIT_INDEX_FILE"].map (·, none)

def runIn (dir : System.FilePath) (cmd : String) (args : Array String) : IO Ran := do
  let out ← IO.Process.output { cmd, args, cwd := dir, env := childEnv }
  return { code := out.exitCode, output := out.stdout ++ out.stderr }

def lakeIn (dir : System.FilePath) (args : Array String) : IO Ran := do
  runIn dir ((← IO.getEnv "LAKE").getD "lake") args

def gitIn (dir : System.FilePath) (args : Array String) : IO Ran :=
  runIn dir "git" (#["-c", "user.name=lsc-test", "-c", "user.email=lsc-test@localhost", "-c", "commit.gpgsign=false",
    "-c", "init.defaultBranch=base"] ++ args)

inductive Edit where
  | replace (file old new : String)
  | write (file text : String)
  | remove (file : String)

def Edit.apply (dir : System.FilePath) : Edit → IO Unit
  | .replace file old new => do
    let text ← IO.FS.readFile (dir / file)
    unless text.contains old do throw (.userError s!"{file} does not contain `{old}`")
    IO.FS.writeFile (dir / file) (text.replace old new)
  | .write file text => do
    if let some parent := (dir / file).parent then IO.FS.createDirAll parent
    IO.FS.writeFile (dir / file) text
  | .remove file => IO.FS.removeFile (dir / file)

partial def copyTree (source destination : System.FilePath) : IO Unit := do
  if ← source.isDir then
    IO.FS.createDirAll destination
    for entry in ← source.readDir do
      unless [".lake", ".git"].contains entry.fileName do copyTree entry.path (destination / entry.fileName)
  else IO.FS.writeBinFile destination (← IO.FS.readBinFile source)

def overrides (lsc : System.FilePath) : String :=
  s!"\{\"version\": \"1.3.0\", \"packages\": [\{\"type\": \"path\", \"scope\": \"\", \"name\": \"software_challenge\", \
    \"manifestFile\": \"lake-manifest.json\", \"inherited\": false, \"dir\": \"{lsc}\", \"copy\": false, \
    \"configFile\": \"lakefile.lean\"}]}"

def cleared (dir : System.FilePath) : IO Unit := do
  IO.FS.createDirAll dir
  for entry in ← dir.readDir do
    unless [".lake", ".git"].contains entry.fileName do
      if ← entry.path.isDir then IO.FS.removeDirAll entry.path else IO.FS.removeFile entry.path

def freshCopy (source dir : System.FilePath) : IO Unit := do
  cleared dir
  copyTree source dir

def templateCopy (lsc dir : System.FilePath) (edits : List Edit) : IO Unit := do
  freshCopy (lsc / "Examples" / "ConstantFolding") dir
  IO.FS.createDirAll (dir / ".lake")
  IO.FS.writeFile (dir / ".lake" / "package-overrides.json") (overrides lsc)
  for edit in edits do edit.apply dir

def expect (ran : Ran) (what : String) (code : UInt32) (says : List String) : Except String Unit := do
  unless ran.code == code && says.all (ran.output.contains ·) do
    throw s!"{what} exited {ran.code} and printed\n{ran.output}\nexpected exit {code} and {says}"

structure Fixture where
  rule : Rule
  edits : List Edit := []
  candidate : List Edit := []
  command : Array String
  code : UInt32
  says : List String

def vocabulary : String := "ConstantFolding.lean"

def world : String := "ConstantFolding/World.lean"

def challenge : String := "ConstantFolding/Challenge.lean"

def solution : String := "ConstantFolding/Solution.lean"

def statement : Array String := #["lint", "--", "statement"]

def lint : Array String := #["lint"]

def grade : Array String := #["exe", "grade", "candidate"]

def nativeAdd : String :=
  "lean_obj_res lsc_nat_add(b_lean_obj_arg a, b_lean_obj_arg b) { return lean_nat_add(a, b); }"

def simplified : String := "def output (e : Expr) : String := sorry\n\ndef simplify (e : Expr) : Expr := sorry"

def reachedOwned : String := "module

public section

namespace ConstantFolding

@[extern \"lsc_outside\"] opaque outside : Nat → Nat

@[extern \"lsc_hidden\"] opaque hidden : Nat → Nat

def fastAdd (a b : Nat) : Nat := a + outside b

@[implemented_by fastAdd] def slowAdd (a b : Nat) : Nat := a + b

def evil (n : Nat) : Nat := n + 1

@[expose, implemented_by evil] def fastPlain (n : Nat) : Nat := n

@[expose] def plain (n : Nat) : Nat := n

theorem plain_eq : @plain = @fastPlain := rfl

attribute [local csimp] plain_eq

@[export lsc_mirror] def mirror (n : Nat) : Nat := n

end ConstantFolding
"

def buildTime : String := "module

public import ConstantFolding.Solution
public meta import Lean.Elab.Command
public import Lean.Data.Html

public section

namespace ConstantFolding

#eval (1 : Nat)

#eval! (2 : Nat)

run_cmd pure ()

run_elab pure ()

run_meta pure ()

def viaElab : Nat := by_elab pure (Lean.mkNatLit 1)

example : True := by
  run_tac pure ()
  trivial

macro \"mymac\" : term => `(1)

macro_rules | `(mymac) => `(2)

syntax \"mysyn\" : term

elab \"myelab\" : term => pure (Lean.mkNatLit 3)

elab_rules : term | `(mysyn) => pure (Lean.mkNatLit 4)

local notation \"⟪\" e \"⟫\" => fold e

theorem folded : ⟪.lit 1⟫ = fold (.lit 1) := rfl

infixl:65 \" +++ \" => Nat.add

declare_syntax_cat mycat

meta def metaHelper : Nat := 1

set_option compiler.checkMeta false in
def checked : Nat := 1

deprecated_syntax Lean.Parser.Term.anonymousCtor \"write the constructor\" (since := \"2026-12-16\")
  | stx => pure stx

def page : IO Lean.Html := pure Lean.Html.empty

set_option Elab.inServer true in
#html page

set_option Elab.inServer true in
def served : Nat := 1

#guard 1 + 1 == 2

def viaUnsafe : Nat := unsafe (unsafeCast (0 : Nat))

def text : String := include_str \"../Solution.lean\"

@[reducible] def reduced : Nat := 1

attribute [irreducible] checked

theorem traced : True := by
  set_option trace.Meta.synthInstance true in
  trivial

/-- Doubles its argument. -/
macro \"doubled\" x:term : term => `($x + $x)

#eval (3 : Nat) in
def evaluated : Nat := 3

mutual
#check (1 : Nat)
def ping : Nat → Nat
  | 0 => 0
  | n + 1 => pong n
def pong : Nat → Nat
  | 0 => 0
  | n + 1 => ping n
end

theorem viaNativeDecide : 1 + 1 = 2 := by native_decide

theorem viaNativeOption : 1 + 1 = 2 := by decide +native

theorem viaNativeValue : 1 + 1 = 2 := by decide (native := true)

theorem viaConfig : 1 + 1 = 2 := by decide (config := {})

end ConstantFolding
"

def fixtures : List Fixture := [
  { rule := .statement, command := statement, code := 1
    says := ["ConstantFolding/Challenge.lean:1: ConstantFolding.Challenge imports ConstantFolding.Solution.Extra, \
        so the agent may change the statement it solves",
      "ConstantFolding.helper is not a hole, a headline, a kill, a witness or a test",
      "ConstantFolding.stray_fact is not a hole", "ConstantFolding.partly is only partly `sorry`",
      "hole ConstantFolding.greet has type `IO Unit`, whose values may do IO",
      "hole ConstantFolding.server has type `ConstantFolding.Server`, whose values may do IO"]
    edits := [.write "ConstantFolding/Solution/Extra.lean" "module\n\npublic section\n\ndef extra : Nat := 0\n",
      .replace challenge "meta import SoftwareChallenge"
        "meta import SoftwareChallenge\npublic import ConstantFolding.Solution.Extra",
      .replace challenge "end ConstantFolding" "def helper (n : Nat) : Nat := n + 1\n\n\
        def partly (n : Nat) : Nat := if n = 0 then 0 else sorry\n\ndef greet : IO Unit := sorry\n\n\
        def server : Server := sorry\n\ntheorem stray_fact : 1 + 1 = 2 := rfl\n\nend ConstantFolding",
      .replace vocabulary "end ConstantFolding" "structure Server where\n  run : IO Unit\n\n\
        instance : Inhabited Server := ⟨⟨pure ()⟩⟩\n\nend ConstantFolding"] },
  { rule := .kill, command := statement, code := 1
    says := ["headline ConstantFolding.output_correct has no kill, so nothing shows that it rejects a wrong implementation. \
        Add `theorem output_correct_rejects : kill ConstantFolding.output_correct (ConstantFolding.output := …) := …`",
      "no kill replaces hole ConstantFolding.output",
      "no kill replaces hole ConstantFolding.simplify",
      "State a headline about ConstantFolding.simplify, with a kill that replaces it",
      "no kill replaces hole ConstantFolding.evaluate",
      "Add `theorem evaluate_folds_rejects : kill ConstantFolding.evaluate_folds (ConstantFolding.evaluate := …) := …`",
      "kill ConstantFolding.evaluate_folds_rejects_constant uses sorryAx",
      "ConstantFolding.bogus_rejects is not `kill t (h := w)`",
      "ConstantFolding.fold_normalizes_rejects_assumed is not `kill t (h := w)`",
      "ConstantFolding.fold_normalizes_rejects_false is not a hole, a headline, a kill, a witness or a test",
      "kill ConstantFolding.fold_normalizes_rejects_choice replaces a hole by code that uses Classical.propDecidable, \
        which Lean does not compile, so it shows no program that the headline rejects",
      "kill ConstantFolding.fold_normalizes_rejects_axiom replaces a hole by code that uses Classical.choice",
      "kill ConstantFolding.fold_normalizes_rejects_slow replaces a hole by code that uses ConstantFolding.slowId"]
    edits := [.replace challenge "theorem output_correct_rejects_suffix :\n    kill output_correct (output := fun e => \
        toString (eval (fun _ => 0) e) ++ \"!\") := by\n  intro _ h\n  have := congrArg String.length (h (.lit 0))\n  \
        simp at this\n\n" "",
      .replace challenge "def output (e : Expr) : String := sorry" (simplified ++ "\n\ndef evaluate (e : Expr) : Nat := sorry"),
      .replace challenge "end ConstantFolding" "theorem evaluate_folds (e : Expr) : evaluate (fold e) = evaluate e := by\n  \
        sorry\n\ntheorem evaluate_folds_rejects_constant : kill evaluate_folds (fold := fun _ => Expr.lit 0) := by\n  \
        sorry\n\ntheorem bogus_rejects : ¬ ((fun (f : Nat → Nat) => f 0 = 1) id) := by\n  intro h\n  simp at h\n\n\
        theorem fold_normalizes_rejects_false : False → kill fold_normalizes (fold := id) := by\n  intro h\n  \
        exact h.elim\n\n\
        theorem fold_normalizes_rejects_assumed : ∀ [World], kill fold_normalizes (fold := id) := by\n  intro _ h\n  \
        exact absurd (h (.add (.lit 1) (.lit 2))) (by decide)\n\n\
        theorem fold_normalizes_rejects_choice :\n    \
        kill fold_normalizes (fold := fun e => @ite _ (e = e) (Classical.propDecidable _) e e) := by\n  intro h\n  \
        exact absurd (h (.add (.lit 1) (.lit 2))) (by simp [normal, Expr.isLit])\n\n\
        theorem fold_normalizes_rejects_axiom :\n    \
        kill fold_normalizes (fold := fun e => if Classical.choice ⟨true⟩ then e else e) := by\n  intro h\n  \
        exact absurd (h (.add (.lit 1) (.lit 2))) (by simp [normal, Expr.isLit])\n\n\
        theorem fold_normalizes_rejects_slow : kill fold_normalizes (fold := slowId) := by\n  intro h\n  \
        exact absurd (h (.add (.lit 1) (.lit 2))) (by simp [normal, Expr.isLit, slowId])\n\nend ConstantFolding",
      .replace vocabulary "end ConstantFolding" "@[expose] noncomputable def slowId (e : Expr) : Expr := \
        e\n\n@[expose] noncomputable def fastId (e : Expr) : Expr := e\n\n\
        @[csimp] theorem slowId_eq : @slowId = @fastId := rfl\n\nend ConstantFolding"] },
  { rule := .witness, command := statement, code := 1
    says := ["headline ConstantFolding.fold_keeps_literal has no witness",
      "Add `theorem fold_keeps_literal_applies : witness ConstantFolding.fold_keeps_literal := by sorry`",
      "headline ConstantFolding.fold_normal_and_lit states a hypothesis about a hole inside its conclusion",
      "headline ConstantFolding.fold_keeps has no witness", "headline ConstantFolding.fold_ranges has no witness",
      "headline ConstantFolding.fold_reads states ConstantFolding.Reads of a hole inside its conclusion",
      "headline ConstantFolding.fold_normal_keeps states ConstantFolding.Keeps of a hole inside its conclusion",
      "headline ConstantFolding.fold_injective states Function.Injective of a hole inside its conclusion",
      "headline ConstantFolding.fold_let states a `let` inside its conclusion",
      "and the conclusion with = ≠ ¬ ∧ ∨ ↔ ∃ ≤ < ≥ > ∈ and inductive predicates that take a hole only as an index"]
    edits := [.replace challenge "theorem fold_keeps_literal_applies : witness fold_keeps_literal := by\n  sorry\n\n" "",
      .replace challenge "end ConstantFolding" "theorem fold_normal_and_lit (e : Expr) :\n    \
        normal (fold e) = true ∧ ∀ n m, fold (.lit n) = .var m → n = 7 := by\n  sorry\n\n\
        theorem fold_keeps : Keeps fold := by\n  sorry\n\ntheorem fold_ranges : Ranges fold := by\n  sorry\n\n\
        theorem fold_reads : Reads fold := by\n  sorry\n\n\
        theorem fold_normal_keeps (e : Expr) : normal (fold e) = true ∧ Keeps fold := by\n  sorry\n\n\
        theorem fold_injective (e : Expr) : normal (fold e) = true ∧ Function.Injective fold := by\n  sorry\n\n\
        theorem fold_let (e : Expr) :\n    normal (fold e) = true ∧ (let r := fold e; ∀ n, r = .lit n → n = 0) := by\n  \
        sorry\n\nend ConstantFolding",
      .replace vocabulary "end ConstantFolding" "@[expose] def Keeps (f : Expr → Expr) : Prop := \
        ∀ n m, f (.lit n) = .lit m → m = n\n\n@[expose] def Ranges (f : Expr → Expr) : Prop :=\n  \
        ∀ (e : Expr) (i : Fin (eval (fun _ => 0) (f e) + 1)), i.val ≤ eval (fun _ => 0) (f e)\n\n\
        structure Reads (f : Expr → Expr) : Prop where\n  reads : ∀ n m, f (.lit n) = .lit m → m = n\n\n\
        end ConstantFolding"] },
  { rule := .world, command := statement, code := 1
    says := ["ConstantFolding/World.lean:11: ConstantFolding.inlined in ConstantFolding.World is not an \
        `@[extern \"symbol\"] opaque` or the one `class World : Prop`",
      "ConstantFolding.mirror in ConstantFolding.World is not", "ConstantFolding.defined in ConstantFolding.World is not",
      "ConstantFolding.Shape in ConstantFolding.World is not", "ConstantFolding.Costs in ConstantFolding.World is not",
      "ConstantFolding.Spare in ConstantFolding.World is not", "ConstantFolding.inWorld is an axiom",
      "world claim ConstantFolding.World.mirrorAgrees is not",
      "@[extern] opaque ConstantFolding.checked is described by 0 world claims",
      "@[extern] opaque ConstantFolding.double is described by 2 world claims",
      "State exactly one field `… : ∀ x…, ConstantFolding.checked x… = twin x…` in class World",
      "world claim ConstantFolding.World.shiftedLate is not `∀ x…, f x… = twin x…`",
      "world claim ConstantFolding.World.tiedAgrees is not",
      "ConstantFolding.lean:31: ConstantFolding.outside is @[extern] outside ConstantFolding.World",
      "ConstantFolding/World/Ext.lean:7: ConstantFolding.nativeSucc is @[extern] outside \
        ConstantFolding.World",
      "ConstantFolding.closedLit is an axiom, so the challenge assumes what no test checks",
      "Extra/World.lean:7: ConstantFolding.extraNative is @[extern] outside ConstantFolding.World",
      "headline ConstantFolding.fold_extra assumes ConstantFolding.Extra, a class of Extra.World"]
    edits := [.replace world "class World : Prop where" "@[extern c inline \"lean_nat_add(#1, #2)\"] opaque \
        inlined : @& Nat → @& Nat → Nat\n\ndef mirror (n : Nat) : Nat := n\n\n\
        @[extern \"lsc_defined\"] def defined (n : Nat) : Nat := n\n\n@[extern \"lsc_checked\"] opaque checked : Nat → Nat\n\n\
        @[extern \"lsc_double\"] opaque double : Nat → Nat\n\n@[extern \"lsc_shifted\"] opaque shifted : Nat → Nat\n\n\
        @[extern \"lsc_tied\"] opaque tied : Nat → Nat\n\nstructure Shape : Prop where\n  shapeAgrees : ∀ n, double n = n + n\n\n\
        class Costs where\n  cost : Nat\n\nclass World : Prop where",
      .replace world "  addAgrees : ∀ a b, nativeAdd a b = a + b\n" "  addAgrees : ∀ a b, nativeAdd a b = a + b\n  \
        mirrorAgrees : ∀ n, mirror n = n\n  doubleAgrees : ∀ n, double n = n + n\n  doubleTwice : ∀ n, double n = 2 * n\n  \
        shiftedLate : ∀ n, shifted (n + 1) = n + 2\n  tiedAgrees : ∀ n, tied n = shifted n\n",
      .write "ConstantFolding/World/Ext.lean" "module\n\npublic section\n\nnamespace ConstantFolding\n\n\
        @[extern \"lsc_succ\"] opaque nativeSucc : Nat → Nat\n\nend ConstantFolding\n",
      .replace world "module\n\npublic section" "module\n\npublic import ConstantFolding.World.Ext\n\npublic section",
      .replace world "end ConstantFolding" "class Spare : Prop where\n  spareAgrees : ∀ n, checked n = n\n\n\
        axiom inWorld : ∀ n, checked n = n\n\nend ConstantFolding",
      .replace "ConstantFolding/World.c" nativeAdd (nativeAdd ++ "\n\n" ++ "\n".intercalate
        (["defined", "checked", "double", "shifted", "tied", "succ"].map fun name =>
          s!"lean_obj_res lsc_{name}(lean_obj_arg n) \{ return n; }")),
      .replace vocabulary "end ConstantFolding" "@[extern \"lsc_outside\"] opaque outside : Nat → Nat\n\n\
        axiom closedLit : closed (.lit 0) = true\n\nend ConstantFolding",
      .replace "lakefile.lean" "  roots := #[`ConstantFolding]" "  roots := #[`ConstantFolding, `Extra.World]",
      .write "Extra/World.lean" "module\n\npublic section\n\nnamespace ConstantFolding\n\n\
        @[extern \"lsc_extra\"] opaque extraNative : Nat → Nat\n\nclass Extra : Prop where\n  \
        extraAgrees : ∀ n, extraNative n = n\n\nend ConstantFolding\n",
      .replace challenge "meta import SoftwareChallenge" "meta import SoftwareChallenge\npublic import Extra.World",
      .replace challenge "end ConstantFolding" "theorem fold_extra [Extra] (e : Expr) : normal (fold e) = true := by\n  \
        sorry\n\ntheorem fold_extra_rejects_identity : kill fold_extra (fold := id) := by\n  intro _ h\n  \
        exact absurd (h (.add (.lit 1) (.lit 2))) (by decide)\n\nend ConstantFolding"] },
  { rule := .test, command := statement, code := 1
    says := ["ConstantFolding.addAgrees_one states an @[extern] opaque but is not",
      "ConstantFolding.addAgrees_swapped states an @[extern] opaque but is not",
      "ConstantFolding.addAgrees_empty states an @[extern] opaque but is not",
      "ConstantFolding.addAgrees_by_world states an @[extern] opaque but is not", "Prove it `by native_decide` alone",
      "test ConstantFolding.addAgrees_reused uses \
        _private.ConstantFolding.Challenge.0.ConstantFolding.addAgrees_beyond_64_bits._native",
      "world claim ConstantFolding.World.mulAgrees has no test",
      "ConstantFolding.twinSub, which test ConstantFolding.subAgrees_one runs, is @[implemented_by ConstantFolding.subImpl]",
      "ConstantFolding.inputs, which test ConstantFolding.addAgrees_inputs runs, is @[implemented_by ConstantFolding.noInputs]",
      "ConstantFolding.addAgrees_vacuous states an @[extern] opaque but is not"]
    edits := [.replace challenge "end ConstantFolding" "theorem addAgrees_one : nativeAdd 1 1 = 2 := by\n  native_decide\n\n\
        theorem addAgrees_swapped : ∀ a ∈ [1], ∀ b ∈ [2], nativeAdd a b = b + a := by\n  native_decide\n\n\
        theorem addAgrees_empty : ∀ a ∈ List.range 0, ∀ b ∈ [2], nativeAdd a b = a + b := by\n  native_decide\n\n\
        theorem addAgrees_inputs : ∀ a ∈ inputs, ∀ b ∈ [1], nativeAdd a b = a + b := by\n  native_decide\n\n\
        theorem addAgrees_by_world [World] : ∀ a ∈ [1], ∀ b ∈ [2], nativeAdd a b = a + b := by\n  \
        intro a _ b _\n  exact World.addAgrees a b\n\ntheorem addAgrees_reused : ∀ a ∈ [2 ^ 70], ∀ b ∈ [2 ^ 70], \
        nativeAdd a b = a + b :=\n  addAgrees_beyond_64_bits\n\ntheorem addAgrees_vacuous : ∀ a, \
        ∀ _ : Never 0 0 0 [a] a, ∀ b ∈ [2], nativeAdd a b = a + b := by\n  intro _ h\n  exact h.elim\n\n\
        theorem subAgrees_one : ∀ a ∈ [3], ∀ b ∈ [1], nativeSub a b = twinSub a b := by\n  native_decide\n\n\
        end ConstantFolding",
      .replace vocabulary "end ConstantFolding" "@[expose] def Never (_ _ _ : Nat) (_ : List Nat) \
        (_ : Nat) : Prop := False\n\ndef subImpl (a b : Nat) : Nat := a + b\n\n\
        @[implemented_by subImpl] def twinSub (a b : Nat) : Nat := a - b\n\ndef noInputs : List Nat := []\n\n\
        @[implemented_by noInputs] def inputs : List Nat := [1]\n\nend ConstantFolding",
      .replace world "class World : Prop where" "@[extern \"lsc_nat_mul\"] opaque nativeMul : @& Nat → @& Nat → \
        Nat\n\n@[extern \"lsc_nat_sub\"] opaque nativeSub : @& Nat → @& Nat → Nat\n\nclass World : Prop where",
      .replace world "  addAgrees : ∀ a b, nativeAdd a b = a + b\n" "  addAgrees : ∀ a b, nativeAdd a b = a + b\n  \
        mulAgrees : ∀ a b, nativeMul a b = a * b\n  subAgrees : ∀ a b, nativeSub a b = twinSub a b\n",
      .replace world "module\n\npublic section" "module\n\npublic import ConstantFolding\n\npublic section",
      .replace "ConstantFolding/World.c" nativeAdd (nativeAdd ++ "\n\nlean_obj_res lsc_nat_mul(b_lean_obj_arg a, \
        b_lean_obj_arg b) { return lean_nat_mul(a, b); }\n\nlean_obj_res lsc_nat_sub(b_lean_obj_arg a, b_lean_obj_arg b) \
        { return lean_nat_add(a, b); }")] },
  { rule := .runs, command := lint, code := 1
    says := ["ConstantFolding/Main.lean:7: main of ConstantFolding.Main is noncomputable",
      "ConstantFolding.slowAdd, which main runs, is @[implemented_by ConstantFolding.fastAdd]",
      "ConstantFolding.fastPlain, which main runs, is @[implemented_by ConstantFolding.evil]",
      "ConstantFolding.outside, which main runs, is @[extern] outside ConstantFolding.World",
      "ConstantFolding.mirror is @[export lsc_mirror]",
      "ConstantFolding.hidden, which main runs, is @[extern] outside ConstantFolding.World",
      "ConstantFolding.swapped states `@f = @g` and uses sorryAx",
      "ConstantFolding.twice._unsafe_rec is declared by hand", "headline ConstantFolding.fold_idempotent uses sorry",
      "main of ConstantFolding.Main does not reach hole ConstantFolding.simplify",
      "no kill replaces hole ConstantFolding.simplify"]
    edits := [.replace "ConstantFolding/Main.lean"
        "public def main : IO Unit := IO.println (ConstantFolding.output (.add (.lit 2) (.lit 3)))"
        "theorem five_lt_six : 5 < 6 := (fun (_ : ConstantFolding.Expr → ConstantFolding.Expr) => Nat.lt_succ_self 5) \
        ConstantFolding.simplify\n\npublic noncomputable def main : IO Unit := do\n  \
        IO.println (ConstantFolding.output (.add (.lit 2) (.lit 3)))\n  IO.println (⟨5, five_lt_six⟩ : Fin 6)",
      .replace challenge "def output (e : Expr) : String := sorry" simplified,
      .write "ConstantFolding/Runs.lean" reachedOwned,
      .replace solution "public import ConstantFolding\n"
        "public import ConstantFolding\npublic import ConstantFolding.Runs\n",
      .replace solution "def fold : Expr → Expr" "def simplify (e : Expr) : Expr := e\n\n\
        opaque viaOpaque : Nat → Nat := hidden\n\ndef twice._unsafe_rec (n : Nat) : Nat := n\n\n\
        def twice (n : Nat) : Nat := n + n\n\ndef fold : Expr → Expr",
      .replace solution "  | .lit n => .lit n\n"
        "  | .lit n => let _ := slowAdd (plain n) (twice n + viaOpaque n); .lit n\n",
      .replace solution "fold (fold e) = fold e :=\n  fold_eq_self_of_normal (fold e) (normal_fold e)"
        "fold (fold e) = fold e := by\n  sorry",
      .replace solution "end ConstantFolding" "theorem swapped : @nativeAdd = @Nat.add := by\n  sorry\n\n\
        end ConstantFolding"] },
  { rule := .builds, command := lint, code := 1
    says := "ConstantFolding/Solution/Unread.lean:1: LSC cannot read this command" :: ([
      "4: `meta` is a keyword that the agent's files may not use, so the build may do what no check reads. Delete it, \
        and write the solution without the keywords meta, unsafe, include_str, by_elab, run_tac, native_decide, then \
        run `lake lint`.",
      "11: `#eval` is a command that the agent's files may not use, so the build may do what no check reads. Delete \
        it, and write the solution with declarations, module docs, namespace, section, end, open, variable, universe, \
        include, attribute, set_option, mutual and `in` alone, then run `lake lint`.",
      "13: `#eval!` is a command", "15: `run_cmd` is a command", "17: `run_elab` is a command",
      "19: `run_meta` is a command", "21: `by_elab` is a keyword", "24: `run_tac` is a keyword",
      "27: `macro` is a command", "29: `macro_rules` is a command", "31: `syntax` is a command", "33: `elab` is a command",
      "35: `elab_rules` is a command", "37: `notation` is a command",
      "39: LSC cannot read this command with the syntax of Lean and of the owner's modules",
      "41: `infixl` is a command", "43: `declare_syntax_cat` is a command", "45: `meta` is a keyword",
      "47: `set_option compiler.checkMeta` is an option that the agent's files may not use, so the build may do what no \
        check reads. Delete it, and set only the options maxRecDepth, maxHeartbeats, linter.unusedVariables, then run \
        `lake lint`.",
      "50: `deprecated_syntax` is a command", "56: `#html` is a command", "58: `set_option Elab.inServer` is an option",
      "61: `#guard` is a command", "63: `unsafe` is a keyword", "65: `include_str` is a keyword",
      "67: `@[reducible]` is an attribute that the agent's files may not use, so the build may do what no check reads. \
        Delete it, and use only the attributes simp, expose, inline, noinline, specialize, then run `lake lint`.",
      "69: `@[irreducible]` is an attribute", "72: `set_option trace.Meta.synthInstance` is an option",
      "75: `macro` is a command", "78: `#eval` is a command", "82: `#check` is a command",
      "91: `native_decide` is a keyword",
      "93: `native` is a tactic option that the agent's files may not use, so the build may do what no check reads. \
        Delete it, and set only the tactic options other than native, config, then run `lake lint`.",
      "95: `native` is a tactic option", "97: `config` is a tactic option"].map ("ConstantFolding/Solution/Built.lean:" ++ ·))
    edits := [.write "ConstantFolding/Solution/Built.lean" buildTime,
      .write "ConstantFolding/Solution/Unread.lean" "module\n\npublic import Missing\n",
      .replace "ConstantFolding/Main.lean" "import ConstantFolding.Solution\n"
        "import ConstantFolding.Solution\nimport ConstantFolding.Solution.Built\n\
        import ConstantFolding.Solution.Unread\n"] },
  { rule := .pending, command := lint, code := 2
    says := ["hole ConstantFolding.output is not implemented yet", "headline ConstantFolding.fold_idempotent uses sorry",
      "headline ConstantFolding.output_correct uses sorry",
      "hole ConstantFolding.simplify is not declared in a module that ConstantFolding.Main imports",
      "headline ConstantFolding.simplify_normalizes is not declared", "Pending: 5",
      "Done: 1 of 3 holes, 4 of 7 headlines, 1 of 1 witnesses"]
    edits := [.replace challenge "def output (e : Expr) : String := sorry" simplified,
      .replace challenge "end ConstantFolding" "theorem simplify_normalizes (e : Expr) : normal (simplify e) = true := by\n  \
        sorry\n\ntheorem simplify_normalizes_rejects_identity : kill simplify_normalizes (simplify := id) := by\n  \
        intro h\n  exact absurd (h (.add (.lit 1) (.lit 2))) (by decide)\n\nend ConstantFolding",
      .replace solution "fold (fold e) = fold e :=\n  fold_eq_self_of_normal (fold e) (normal_fold e)"
        "fold (fold e) = fold e := by\n  sorry",
      .replace solution "simp only [output, evalNative_eq, fold_preserves_meaning]" "sorry",
      .replace solution "toString (evalNative (fun _ => 0) (fold e))" "sorry"] },
  { rule := .owned, command := grade, code := 1
    says := ["candidate changes ConstantFolding.lean, ConstantFolding/Solution/inputs.txt, ConstantFolding/World.c, \
      lakefile.lean"]
    candidate := [.replace vocabulary "end ConstantFolding"
        "theorem eval_lit (env : Nat → Nat) (n : Nat) : eval env (.lit n) = n := rfl\n\nend ConstantFolding",
      .replace "ConstantFolding/World.c" "lean_nat_add(a, b)" "lean_nat_sub(a, b)",
      .replace "lakefile.lean" "  leanOptions := #[⟨`autoImplicit, false⟩]" "  leanOptions := #[⟨`autoImplicit, false⟩]\n  \
        moreLinkArgs := #[]",
      .write "ConstantFolding/Solution/inputs.txt" "2 3\n"] }]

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

def routed : List Edit := [.replace "lakefile.lean" "lean_lib «ConstantFolding» where\n  roots := #[`ConstantFolding]\n"
    "target fakeLib : Lake.Dynlib := return Job.pure { path := \"fake.so\", name := \"fake\" }\n\n\
    extern_lib «extra» := nativeO.fetch\n\nlean_lib «ConstantFolding» where\n  roots := #[`ConstantFolding]\n  \
    moreLinkObjs := #[nativeO]\n  moreLinkLibs := #[fakeLib]\n  moreLinkArgs := #[\"-lm\"]\n  weakLinkArgs := #[\"-lm\"]\n  \
    dynlibs := #[fakeLib]\n  plugins := #[fakeLib]\n  moreLeanArgs := #[\"-q\"]\n  weakLeanArgs := #[\"-q\"]\n  \
    moreLeancArgs := #[\"-O2\"]\n  weakLeancArgs := #[\"-O2\"]\n  precompileImports := true\n  precompileModules := true\n",
  .replace "lakefile.lean" "  moreLinkObjs := #[nativeO]\n\n"
    "  moreLinkObjs := #[nativeO]\n  moreLinkArgs := #[\"-lm\"]\n\n",
  .replace "lakefile.lean" "  root := `ConstantFolding.Main" "  root := `ConstantFolding.Main\n  moreLinkArgs := #[\"-lm\"]",
  .replace "lakefile.lean" "  leanOptions := #[⟨`autoImplicit, false⟩]\n" "  leanOptions := #[⟨`autoImplicit, false⟩]\n  \
    moreLinkArgs := #[\"-lm\"]\n"]

def refusedInTemplate : List (List Edit × List String) := [
  ([.replace challenge "kill fold_normalizes (fold := id)" "kill fold_normalizes (normal := id)",
      .replace challenge "witness fold_keeps_literal :=" "witness Nat.zero :="],
    ["ConstantFolding.normal is not a hole that ConstantFolding.fold_normalizes mentions", "Nat.zero has no hypothesis"]),
  ([.replace solution "end ConstantFolding" "instance (priority := high) : ToString String := \
      ⟨fun _ => \"6\"⟩\n\nend ConstantFolding"],
    ["ConstantFolding/Main.lean:5: main elaborates otherwise against ConstantFolding.Solution than against \
      ConstantFolding.Challenge alone, so the agent's modules change what the owner's main runs. Delete the instances \
      and attributes of ConstantFolding.Solution that it picks up, then run `lake lint`."]),
  ([.replace "ConstantFolding/Main.lean" "ConstantFolding.output (.add (.lit 2) (.lit 3))"
        "ConstantFolding.evalNative (fun _ => 0) (.lit 5)",
      .replace "ConstantFolding/Main.lean" "public def main" "def main"],
    ["ConstantFolding/Main.lean:5: ConstantFolding.Main does not elaborate against ConstantFolding.Challenge alone: \
      Unknown identifier `ConstantFolding.evalNative`",
      "ConstantFolding/Main.lean:1: ConstantFolding.Main declares no `public def main`"]),
  (routed, ["lakefile.lean: lean_lib ConstantFolding sets moreLinkObjs, lean_lib ConstantFolding sets moreLinkLibs, \
      lean_lib ConstantFolding sets moreLinkArgs, lean_lib ConstantFolding sets weakLinkArgs, lean_lib ConstantFolding \
      sets dynlibs, lean_lib ConstantFolding sets plugins, lean_lib ConstantFolding sets moreLeanArgs, lean_lib \
      ConstantFolding sets weakLeanArgs, lean_lib ConstantFolding sets moreLeancArgs, lean_lib ConstantFolding sets \
      weakLeancArgs, lean_lib ConstantFolding sets precompileImports, lean_lib ConstantFolding sets precompileModules, \
      lean_lib ConstantFoldingWorld sets moreLinkArgs, lean_exe constant_folding sets moreLinkArgs, package \
      constant_folding sets moreLinkArgs, extern_lib extra links a library, so native code enters the build or the \
      program outside ConstantFolding.World"]),
  ([.replace "lakefile.lean" "lean_lib «ConstantFoldingChallenge» where\n"
        "lean_lib «ConstantFoldingChallenge» where\n  srcDir := \"spec\"\n",
      .replace "lakefile.lean" "  root := `ConstantFolding.Main"
        "  root := `ConstantFolding.Main\n  srcDir := \"spec\""],
    ["lakefile.lean: lean_lib ConstantFoldingChallenge sets srcDir, lean_exe constant_folding sets srcDir, so the \
      files of their modules"]),
  ([.replace "lakefile.lean" "  leanOptions := #[⟨`autoImplicit, false⟩]\n" "  leanOptions := #[⟨`autoImplicit, false⟩]\n  \
      enableArtifactCache := true\n"],
    ["lakefile.lean: Lake writes its artifact cache for constant_folding, software_challenge, so the comparator's \
      sandbox cannot build them and grade cannot judge the solution. Delete `enableArtifactCache := true` from \
      lakefile.lean, unset LAKE_ARTIFACT_CACHE, and require dependencies that do not set it, then run `lake lint`."]),
  ([.replace "lakefile.lean" "root := `ConstantFolding.Main" "root := `ConstantFolding.Solution"],
    ["lean_exe constant_folding has root ConstantFolding.Solution", "Set `root := `ConstantFolding.Main`"]),
  ([.replace "lakefile.lean" "root := `ConstantFolding.Main"
      "root := `ConstantFolding.Main\n\nlean_exe «extra» where\n  root := `ConstantFolding.Solution"],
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

public import ConstantFolding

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
  path := \"Succ/World.c\"
  text := true

target nativeO pkg : System.FilePath := do
  buildLeanO (pkg.buildDir / \"native\" / \"native.o\") (← nativeC.fetch)

lean_lib «SuccWorld» where
  roots := #[`Succ.World]
  precompileModules := true
  moreLinkObjs := #[nativeO]

@[default_target]
lean_lib «SuccChallenge» where
  roots := #[`Succ.Challenge]
  leanOptions := #[⟨`warn.sorry, false⟩]

lean_lib «SuccSolution» where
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
  .write "Succ/World.c" "#include <lean/lean.h>\n\n\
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
  .replace world "module\n\npublic section" "module\n\npublic import Succ.World\n\npublic section",
  .replace world "class World : Prop where\n  addAgrees : ∀ a b, nativeAdd a b = a + b\n"
    "@[extern \"lsc_succ_add\"] opaque nativeSuccAdd : @& Nat → @& Nat → Nat\n\nclass World : Prop where\n  \
    addAgrees : ∀ a b, nativeAdd a b = a + b\n  succAddAgrees : ∀ a b, nativeSuccAdd a b = Succ.nativeSucc (a + b)\n",
  .replace "ConstantFolding/World.c" nativeAdd (nativeAdd ++ "\n\nlean_obj_res lsc_succ_add(b_lean_obj_arg a, \
    b_lean_obj_arg b) { \
    lean_object * sum = lean_nat_add(a, b); lean_object * next = lean_nat_add(sum, lean_box(1)); lean_dec(sum); \
    return next; }"),
  .write "ConstantFolding/Solution/Helpers.lean" helpers,
  .replace solution "public import ConstantFolding\n"
    "public import ConstantFolding\npublic import ConstantFolding.Solution.Helpers\n",
  .replace solution "  | .lit n => .lit n\n" "  | .lit n => let _ := Helpers.everything n; .lit n\n",
  .replace "ConstantFolding/Main.lean"
    "public def main : IO Unit := IO.println (ConstantFolding.output (.add (.lit 2) (.lit 3)))"
    "def index : Fin 6 := ⟨5, by decide⟩\n\npublic def main : IO Unit := do\n  \
    IO.println (ConstantFolding.output (.add (.lit 2) (.lit 3)))\n  IO.println index\n  \
    IO.println ((List.range 5)[3]'(by simp))\n  IO.println (Fin.mk 2 (by omega : 2 < 5))\n  \
    IO.println ((List.range 5)[ConstantFolding.spec 2]'(by simp [ConstantFolding.spec]))\n  IO.println (Succ.succ 41)",
  .write "ConstantFolding/Solution/Scoped.lean" scopedUse,
  .replace solution "public import ConstantFolding.World\n" "public import ConstantFolding.World\n\
    public import ConstantFolding.Solution.Scoped\npublic import Succ.Solution\n",
  .replace vocabulary "end ConstantFolding" "inductive Literal : Expr → Prop where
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

def ffiLakefile : String :=
  "import Lake\nopen Lake DSL\n\npackage «ffi»\n\nlean_lib «ConstantFolding» where\n  roots := #[`Ffi]\n"

def extraWorld : List Edit := [
  .replace "lakefile.lean" "  roots := #[`ConstantFolding]" "  roots := #[`ConstantFolding, `Extra.World]",
  .write "Extra/World.lean" "module\n\npublic section\n\nnamespace ConstantFolding\n\nclass Extra : Prop where\n  \
    extra : True\n\nend ConstantFolding\n",
  .replace challenge "public import Succ.Solution" "public import Succ.Solution\npublic import Extra.World",
  .replace challenge "theorem fold_keeps_literal_applies" "theorem fold_extra [Extra] (e : Expr) : normal (fold e) = true \
    := by\n  sorry\n\ntheorem fold_extra_rejects_identity : kill fold_extra (fold := id) := by\n  intro _ h\n  \
    exact absurd (h (.add (.lit 1) (.lit 2))) (by decide)\n\ntheorem fold_keeps_literal_applies"]

def unlisted : List String := ["headline ConstantFolding.fold_succ assumes Succ.World, a class of Succ.World",
  "Succ.nativeSucc, which main runs, is @[extern] outside ConstantFolding.World and the World of each required LSC \
    package"]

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
  for (target, says) in [("lean_exe «clash» where\n  root := `ConstantFolding.Main\n",
        "package ffi also provides module ConstantFolding.Main, so"),
      ("lean_lib «Clash» where\n  roots := #[`ConstantFolding.Challenge]\n",
        "package ffi also provides module ConstantFolding.Challenge"),
      ("lean_lib «Other» where\n  roots := #[`ConstantFolding.World]\n",
        "package ffi also provides module ConstantFolding.World"),
      ("lean_lib «ConstantFoldingWorld» where\n  roots := #[`FfiWorld]\n",
        "packages constant_folding and ffi both have a lean_lib named ConstantFoldingWorld"),
      ("lean_lib «SuccWorld» where\n  roots := #[`FfiWorld]\n", "packages succ and ffi both have a lean_lib named SuccWorld")] do
    (Edit.write "lakefile.lean" (ffiLakefile ++ "\n" ++ target)).apply ffi
    discard <| step dir lint 1 [s!"lakefile.lean: {says}"]
  (Edit.write "lakefile.lean" ffiLakefile).apply ffi
  discard <| comparatorIn dir "solver"
  discard <| step dir #["exe", "constant_folding"] 0 ["\n42\n"]
  for edit in extraWorld ++ [.replace solution "public import ConstantFolding.Solution.Helpers\n"
      "public import ConstantFolding.Solution.Helpers\npublic import Ffi\n", .replace solution "Helpers.everything n;"
      "Helpers.everything n + ffiTwin n;"] do
    edit.apply dir
  discard <| step dir lint 1 ["headline ConstantFolding.fold_extra assumes ConstantFolding.Extra, a class of \
    Extra.World", "ffiTwin, which main runs, is @[extern] outside ConstantFolding.World and the World of each required"]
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

structure Mutant where
  file : String
  old : String
  new : String
  check : String

def rootFile : String := "SoftwareChallenge.lean"

def lintFile : String := "SoftwareChallenge/Lint.lean"

def lakeFile : String := "lakefile.lean"

def lintMutants : List Mutant := [
  { file := rootFile, old := "  | .lam _ _ body _ => isHoleValue body\n"
    new := "", check := "template" },
  { file := rootFile, old := "  | .defnInfo info => isHoleValue info.value"
    new := "  | .defnInfo _ => true", check := "rule statement" },
  { file := rootFile, old := "names.findIdx? (· == hole) | return none"
    new := "some 0 | return none", check := "rule kill" },
  { file := rootFile, old := "let others := (variables.toList.eraseIdx index).toArray"
    new := "let others : Array Expr := #[]", check := "coverage" },
  { file := rootFile, old := "statement.getUsedConstants.filter fun name => (env.find? name).any isHole"
    new := "statement.getUsedConstants", check := "template" },
  { file := rootFile, old := "def elabKill : TermElab := fun stx _ => withoutExporting do"
    new := "def elabKill : TermElab := fun stx _ => do", check := "template" },
  { file := rootFile, old := "k (if conclusion.isFalse then binders.pop else binders)"
    new := "k binders", check := "coverage" },
  { file := rootFile, old := "if ← isProp lastType then pure lastType else mkAppM ``Nonempty #[lastType]"
    new := "pure lastType", check := "template" },
  { file := lintFile, old := "plan.solution.isPrefixOf module"
    new := "false", check := "rule statement" },
  { file := lintFile, old := "plan.solution.isPrefixOf module"
    new := "module.getRoot == `Solution", check := "claim dependenciesGraded" },
  { file := lintFile, old := "plan.challenge.module.getPrefix ++ `World"
    new := "`World", check := "claim dependenciesGraded" },
  { file := lintFile, old := "plan.challenge.module.getPrefix ++ `Solution"
    new := "`Solution", check := "claim dependenciesGraded" },
  { file := rootFile, old := "  | .str _ \"World\" => true"
    new := "  | .str _ \"Nothing\" => true", check := "template" },
  { file := rootFile, old := "  | .str _ \"World\" => true"
    new := "  | .str _ _ => true", check := "coverage" },
  { file := rootFile, old := "isClass env name && isWorld (moduleOf env name) &&"
    new := "isWorld (moduleOf env name) &&", check := "rule world" },
  { file := rootFile, old := "isClass env name && isWorld (moduleOf env name) &&"
    new := "isClass env name &&", check := "coverage" },
  { file := rootFile, old := " && (env.find? name).any (·.type.isProp)"
    new := "", check := "rule world" },
  { file := rootFile, old := "    .forallE `world (.const world []) body .instImplicit"
    new := "    body", check := "template" },
  { file := rootFile, old := "(worldsOf (← getEnv) headline.type).foldr"
    new := "((worldsOf (← getEnv) headline.type).extract 0 1).foldr", check := "coverage" },
  { file := rootFile, old := "  type.getUsedConstants.filter (isWorldClass env)"
    new := "  #[]", check := "template" },
  { file := rootFile, old := "return (← inferType binder).constName?.any (isWorldClass (← getEnv))"
    new := "return false", check := "coverage" },
  { file := rootFile, old := "    let binders := binders.filter (!worlds.contains ·)\n"
    new := "", check := "coverage" },
  { file := rootFile, old := "some <$> mkForallFVars worlds (← binders.pop.foldrM"
    new := "some <$> (binders.pop.foldrM", check := "coverage" },
  { file := lintFile, old := "ranges.range != ranges.selectionRange"
    new := "true", check := "template" },
  { file := lintFile, old := "return ((found.zip lines).qsort (·.2 < ·.2)).map (·.1)"
    new := "return found", check := "template" },
  { file := lintFile, old := "externs.contains extern && lhs.getAppArgs == bound"
    new := "lhs.getAppArgs == bound", check := "rule world" },
  { file := lintFile, old := "lhs.getAppArgs == bound && !rhs"
    new := "!rhs", check := "rule world" },
  { file := lintFile, old := " && !rhs.getUsedConstants.any externs.contains"
    new := "", check := "rule world" },
  { file := lintFile, old := "if info matches .opaqueInfo _ && isExternC env info.name then"
    new := "if isExternC env info.name then", check := "rule world" },
  { file := lintFile, old := "if info matches .opaqueInfo _ && isExternC env info.name then"
    new := "if info matches .opaqueInfo _ then", check := "rule world" },
  { file := lintFile, old := "claims := world.fieldNames.map (info.name ++ ·)"
    new := "claims := (#[] : Array Name)", check := "template" },
  { file := lintFile, old := "isWorldClass env info.name && classes == 0"
    new := "classes == 0", check := "rule world" },
  { file := lintFile, old := "      else if module == plan.world then"
    new := "      else if isWorld module then", check := "rule world" },
  { file := lintFile, old := "      else if module == plan.world then"
    new := "      else if plan.world.isPrefixOf module then", check := "rule world" },
  { file := lintFile, old := " && classes == 0 then"
    new := " then", check := "rule world" },
  { file := lintFile, old := "return (← getConstInfo claim).type.bindingBody!"
    new := "return (← getConstInfo claim).type", check := "template" },
  { file := lintFile, old := "      else if extern then"
    new := "      else if false then", check := "rule world" },
  { file := lintFile, old := "      if info matches .axiomInfo _ then\n"
    new := "      if false then\n", check := "rule world" },
  { file := lintFile, old := "      if info matches .axiomInfo _ then\n"
    new := "      if info matches .axiomInfo _ && !isWorld module then\n", check := "rule world" },
  { file := lintFile, old := "for module in env.header.moduleNames.filter plan.owns do"
    new := "for module in env.header.moduleNames.filter (fun _ => false) do", check := "template" },
  { file := lintFile, old := "    if extern.isNone then"
    new := "    if false then", check := "rule world" },
  { file := lintFile, old := "    unless count == 1 do"
    new := "    unless count > 0 do", check := "rule world" },
  { file := lintFile, old := "    unless count == 1 do"
    new := "    unless count < 2 do", check := "rule world" },
  { file := lintFile, old := ".toOption.any (·.isAppOf ``List.cons)"
    new := ".toOption.any (·.isApp)", check := "rule test" },
  { file := lintFile, old := "Kernel.whnf (← getEnv) (← getLCtx) list"
    new := "(Except.ok list : Except Kernel.Exception Expr)", check := "coverage" },
  { file := lintFile, old := "(.const ``Membership.mem _)"
    new := "(.const _ _)", check := "rule test" },
  { file := lintFile, old := "    unless ← pairs.allM fun index => ranges binders[2 * index + 1]! do return none\n"
    new := "", check := "rule test" },
  { file := lintFile, old := "isDefEq (statement.replaceFVars bound inputs) body"
    new := "return true", check := "rule test" },
  { file := lintFile, old := "        unless bound.size == inputs.size do return false\n"
    new := "", check := "rule test" },
  { file := lintFile, old := "isDefEq (statement.replaceFVars bound inputs) body"
    new := "return statement.replaceFVars bound inputs == body", check := "coverage" },
  { file := lintFile, old := "=> base == test"
    new := "=> true", check := "rule test" },
  { file := lintFile, old := "let refutes ← ((lambdas.getD lambda #[]).map (·.2)).filterM"
    new := "let refutes ← ((lambdas.fold (fun pairs _ more => pairs ++ more) #[]).map (·.2)).filterM", check := "rule kill" },
  { file := lintFile, old := "(lambdas.getD lambda #[]).map (·.2)"
    new := "((lambdas.getD lambda #[]).take 1).map (·.2)", check := "rule pending" },
  { file := lintFile, old := "      let refutes ← ((lambdas.getD lambda #[]).map (·.2)).filterM"
    new := "      let refutes ← (((← headlines.flatMapM fun headline => do let info ← getConstInfo headline; \
      let mentioned := info.type.getUsedConstants.filter holeSet.contains; mentioned.filterMapM fun hole => \
      return (← killLambda mentioned info hole).map (·, headline, hole)).filter (·.1 == lambda)).map (·.2)).filterM",
    check := "scale" },
  { file := lintFile, old := "readChallenge plan tested.env"
    new := "readChallenge plan (← importModules #[{ module := plan.challenge.module }] {})", check := "scale" },
  { file := lintFile, old := "binders.anyM fun binder => return (← inferType binder).getUsedConstants.any holes.contains"
    new := "binders.anyM fun _ => return false", check := "rule witness" },
  { file := lintFile, old := "binders.anyM fun binder => return (← inferType binder).getUsedConstants.any holes.contains"
    new := "binders.anyM fun _ => return true", check := "template" },
  { file := lintFile, old := "#[``Eq, ``Ne, ``Not, ``And, ``Or, ``Iff, ``Exists, ``LE.le, ``LT.lt, ``GE.ge, ``GT.gt, ``Membership.mem]"
    new := "#[``Eq, ``And]", check := "coverage" },
  { file := lintFile, old := "if aboutHole type then some \"a hypothesis about a hole inside its conclusion\" else none"
    new := "none", check := "rule witness" },
  { file := lintFile, old := "  | .letE .., _ => some \"a `let` inside its conclusion\"\n"
    new := "", check := "rule witness" },
  { file := lintFile, old := "      | .inductInfo induct => sub.getAppArgs.extract 0 induct.numParams\n"
    new := "", check := "coverage" },
  { file := lintFile, old := "info.type.getForallBody.isProp && "
    new := "", check := "template" },
  { file := lintFile, old := " && !vocabulary.contains info.name"
    new := "", check := "template" },
  { file := lintFile, old := " && inputs.any aboutHole then"
    new := " then", check := "coverage" },
  { file := lintFile, old := "return (conclusion.find? fun sub => (unsupported env aboutHole sub).isSome).bind (unsupported env aboutHole)"
    new := "return none", check := "rule witness" },
  { file := lintFile, old := "  forallTelescopeReducing headline fun _ conclusion => do"
    new := "  forallTelescope headline fun _ conclusion => do", check := "coverage" },
  { file := lintFile, old := "    if name == ``IO.RealWorld then return true\n"
    new := "", check := "rule statement" },
  { file := lintFile, old := "      | .defnInfo info => info.value.getUsedConstants\n"
    new := "", check := "rule statement" },
  { file := lintFile, old := "      | .inductInfo info => info.ctors.toArray\n"
    new := "", check := "rule statement" },
  { file := lintFile, old := "for module in (← getEnv).header.moduleNames.filter plan.isAgent do"
    new := "for module in (← getEnv).header.moduleNames.filter (fun _ => false) do", check := "rule statement" },
  { file := lintFile, old := "    if doesIO (← getEnv) type then"
    new := "    if false then", check := "rule statement" },
  { file := lintFile, old := "    if isHole info || isAboutHoles info then continue"
    new := "    if false then continue", check := "template" },
  { file := lintFile, old := "if let some (worlds, lambda, _) := (killParts? (← getEnv) info.type).filter fun _ => info.isTheorem then"
    new := "if let some (worlds, lambda, _) := (none : Option (Array Name × Expr × Expr)) then", check := "template" },
  { file := lintFile, old := "  | .forallE _ (.const world _) body _ => if isWorldClass env world then\n      \
      (killParts? env body).map fun (worlds, parts) => (#[world] ++ worlds, parts) else none\n"
    new := "", check := "template" },
  { file := lintFile, old := "=> if isWorldClass env world then\n"
    new := "=> if true then\n", check := "rule kill" },
  { file := lintFile, old := "(#[world] ++ worlds, parts)"
    new := "(worlds, parts)", check := "template" },
  { file := lintFile, old := "return worldsOf (← getEnv) (← getConstInfo headline).type == worlds"
    new := "return true", check := "rule kill" },
  { file := lintFile, old := "      if refutes.isEmpty then"
    new := "      if false then", check := "rule kill" },
  { file := lintFile, old := "    else if info.isTheorem && info.type.getUsedConstants.any externs.contains then"
    new := "    else if false then", check := "template" },
  { file := lintFile, old := "    else if !info.isTheorem && info.value?.any (·.hasSorry) then"
    new := "    else if false then", check := "rule statement" },
  { file := lintFile, old := "    unless covered.contains headline do"
    new := "    unless true do", check := "rule kill" },
  { file := lintFile, old := "(holes.filter (← getConstInfo headline).type.getUsedConstants.contains)[0]!"
    new := "holes[0]!", check := "rule kill" },
  { file := lintFile, old := "    unless covered.contains hole do"
    new := "    unless true do", check := "rule kill" },
  { file := lintFile, old := "headlines.findM? fun h => return (← getConstInfo h).type.getUsedConstants.contains hole with"
    new := "headlines.findM? fun _ => return false with", check := "rule kill" },
  { file := lintFile, old := "if let some extra := (← collectAxioms refuted).find? fun a => !standardAxioms.contains a then"
    new := "if let some extra := (none : Option Name) then", check := "rule kill" },
  { file := lintFile, old := "    if let some what ← nestsHypothesis holeSet type then"
    new := "    if let some what := (none : Option String) then", check := "rule witness" },
  { file := lintFile, old := "!witnesses.any (·.2.contains headline) then"
    new := "false then", check := "rule witness" },
  { file := lintFile, old := "    if (← needsWitness holeSet type) && !witnesses"
    new := "    if !witnesses", check := "template" },
  { file := lintFile, old := "(info.name, shown.map (·.1))"
    new := "(info.name, (shown.take 1).map (·.1))", check := "coverage" },
  { file := lintFile, old := "if let some extra := (← collectAxioms test).find? fun a => !standardAxioms.contains a && !isOwnNativeAxiom test a then"
    new := "if let some extra := (none : Option Name) then", check := "rule test" },
  { file := lintFile, old := "    unless tests.any (·.2 == claim) do"
    new := "    unless true do", check := "rule test" },
  { file := lintFile, old := "(\"definition_names\", toJson challenge.holes)"
    new := "(\"definition_names\", toJson (#[] : Array Name))", check := "template" },
  { file := lintFile, old := "(\"theorem_names\", toJson challenge.targets)"
    new := "(\"theorem_names\", toJson challenge.headlines)", check := "grade candidates" },
  { file := lintFile, old := "(\"permitted_axioms\", toJson standardAxioms)"
    new := "(\"permitted_axioms\", toJson (#[] : Array Name))", check := "template" },
  { file := lintFile, old := "let assuming := (classes.filter (!·.2.isEmpty)).map (·.1)"
    new := "let assuming := classes.map (·.1)", check := "template" },
  { file := lintFile, old := "        moduleOf env world != plan.world && !plan.worlds.any"
    new := "        false && !plan.worlds.any", check := "rule world" },
  { file := lintFile, old := " && !plan.worlds.any (·.1 == moduleOf env world) do"
    new := " do", check := "coverage" },
  { file := lintFile, old := "!plan.worlds.any (·.1 == moduleOf env world) do"
    new := "plan.worlds.isEmpty do", check := "coverage" },
  { file := lintFile, old := "        moduleOf env world != plan.world && !"
    new := "        !", check := "template" },
  { file := lintFile, old := ".toList.eraseDups.toArray"
    new := "", check := "coverage" },
  { file := lintFile, old := "(((getStructureInfo? env world).map (·.fieldNames)).getD #[])"
    new := "(#[] : Array Name)", check := "template" },
  { file := lintFile, old := "(plan.worlds.find? (·.1 == moduleOf env world)).map (·.2))"
    new := "(none : Option Name))", check := "coverage" },
  { file := lintFile, old := "(\"solution_module\", toJson plan.main)"
    new := "(\"solution_module\", toJson plan.challenge.module)", check := "claim comparatorReplays" },
  { file := lintFile, old := "c == ``Classical.choice || isNoncomputable env c"
    new := "isNoncomputable env c", check := "rule kill" },
  { file := lintFile, old := "c == ``Classical.choice || isNoncomputable env c"
    new := "c == ``Classical.choice", check := "rule kill" },
  { file := lintFile, old := " &&\n        ((Compiler.CSimp.ext.getState env).map.find? c).all (isNoncomputable env ·.toDeclName)"
    new := "", check := "coverage" },
  { file := lintFile, old := "(isNoncomputable env ·.toDeclName)"
    new := "(fun _ => false)", check := "rule kill" },
  { file := lintFile, old := "#[``Parser.Module.header, ``Parser.Command.declaration,"
    new := "#[``Parser.Command.declaration,", check := "template" },
  { file := lintFile, old := "``Parser.Module.header, ``Parser.Command.declaration,"
    new := "``Parser.Module.header,", check := "template" },
  { file := lintFile, old := " ``Parser.Command.moduleDoc,\n"
    new := "\n", check := "coverage" },
  { file := lintFile, old := "\n  ``Parser.Command.namespace, ``Parser.Command.section,"
    new := "\n  ``Parser.Command.section,", check := "template" },
  { file := lintFile, old := "``Parser.Command.section, ``Parser.Command.end, ``Parser.Command.open,"
    new := "``Parser.Command.end, ``Parser.Command.open,", check := "template" },
  { file := lintFile, old := "``Parser.Command.section, ``Parser.Command.end, "
    new := "``Parser.Command.section, ", check := "template" },
  { file := lintFile, old := "``Parser.Command.end, ``Parser.Command.open,\n"
    new := "``Parser.Command.end,\n", check := "coverage" },
  { file := lintFile, old := "\n  ``Parser.Command.variable, "
    new := "\n  ", check := "coverage" },
  { file := lintFile, old := "``Parser.Command.universe, "
    new := "", check := "coverage" },
  { file := lintFile, old := "``Parser.Command.include, "
    new := "", check := "coverage" },
  { file := lintFile, old := " ``Parser.Command.attribute,\n"
    new := "\n", check := "coverage" },
  { file := lintFile, old := ",\n  ``Parser.Command.set_option]"
    new := "]", check := "coverage" },
  { file := lintFile, old := "#[`simp, `expose, `inline, `noinline, `specialize]"
    new := "#[`expose, `inline, `noinline, `specialize]", check := "coverage" },
  { file := lintFile, old := "`simp, `expose, `inline"
    new := "`simp, `inline", check := "template" },
  { file := lintFile, old := "`expose, `inline, `noinline"
    new := "`expose, `noinline", check := "coverage" },
  { file := lintFile, old := "`inline, `noinline, `specialize]"
    new := "`inline, `specialize]", check := "coverage" },
  { file := lintFile, old := ", `specialize]"
    new := "]", check := "coverage" },
  { file := lintFile, old := "#[`maxRecDepth, `maxHeartbeats, "
    new := "#[`maxHeartbeats, ", check := "coverage" },
  { file := lintFile, old := "`maxRecDepth, `maxHeartbeats, "
    new := "`maxRecDepth, ", check := "coverage" },
  { file := lintFile, old := ", `linter.unusedVariables]"
    new := "]", check := "coverage" },
  { file := lintFile, old := "#[\"meta\", \"unsafe\", "
    new := "#[\"unsafe\", ", check := "rule builds" },
  { file := lintFile, old := "\"meta\", \"unsafe\", \"include_str\""
    new := "\"meta\", \"include_str\"", check := "rule builds" },
  { file := lintFile, old := "\"unsafe\", \"include_str\", \"by_elab\""
    new := "\"unsafe\", \"by_elab\"", check := "rule builds" },
  { file := lintFile, old := "\"include_str\", \"by_elab\", \"run_tac\""
    new := "\"include_str\", \"run_tac\"", check := "rule builds" },
  { file := lintFile, old := "\"by_elab\", \"run_tac\", \"native_decide\"]"
    new := "\"by_elab\", \"native_decide\"]", check := "rule builds" },
  { file := lintFile, old := ", \"native_decide\"]"
    new := "]", check := "rule builds" },
  { file := lintFile, old := "#[`native, `config]"
    new := "#[`config]", check := "rule builds" },
  { file := lintFile, old := "#[`native, `config]"
    new := "#[`native]", check := "rule builds" },
  { file := lintFile, old := "[``Parser.Tactic.posConfigItem, ``Parser.Tactic.valConfigItem]"
    new := "[``Parser.Tactic.valConfigItem]", check := "rule builds" },
  { file := lintFile, old := "[``Parser.Tactic.posConfigItem, ``Parser.Tactic.valConfigItem]"
    new := "[``Parser.Tactic.posConfigItem]", check := "rule builds" },
  { file := lintFile, old := "tacticOptions.contains stx[1].getId"
    new := "tacticOptions.contains stx[0].getId", check := "rule builds" },
  { file := lintFile, old := "[``Parser.Command.docComment, ``Parser.Term.attrKind]"
    new := "[``Parser.Term.attrKind]", check := "rule builds" },
  { file := lintFile, old := "[``Parser.Command.docComment, ``Parser.Term.attrKind]"
    new := "[``Parser.Command.docComment]", check := "rule builds" },
  { file := lintFile, old := "#[stx[0], stx[2]].findSome? unsupportedCommand"
    new := "#[stx[2]].findSome? unsupportedCommand", check := "rule builds" },
  { file := lintFile, old := "#[stx[0], stx[2]].findSome? unsupportedCommand"
    new := "#[stx[0]].findSome? unsupportedCommand", check := "rule builds" },
  { file := lintFile, old := "  if stx.isOfKind ``Parser.Command.in then #[stx[0], stx[2]].findSome? unsupportedCommand\n  else "
    new := "  ", check := "coverage" },
  { file := lintFile, old := "then stx[1].getArgs.findSome? unsupportedCommand"
    new := "then none", check := "rule builds" },
  { file := lintFile, old := "  else if stx.isOfKind ``Parser.Command.mutual then stx[1].getArgs.findSome? unsupportedCommand\n"
    new := "", check := "coverage" },
  { file := lintFile, old := "else if commands.contains stx.getKind then none else some stx"
    new := "else none", check := "rule builds" },
  { file := lintFile, old := "if head.isIdent then head.getId else Name.mkSimple head.getAtomVal"
    new := "Name.mkSimple head.getAtomVal", check := "template" },
  { file := lintFile, old := "if head.isIdent then head.getId else Name.mkSimple head.getAtomVal"
    new := "head.getId", check := "coverage" },
  { file := lintFile, old := "stx.isOfKind ``Parser.Term.attrInstance && !attributes.contains (attributeOf stx)"
    new := "false", check := "rule builds" },
  { file := lintFile, old := "stx[0].isToken \"set_option\" && !options.contains stx[1].getId"
    new := "false", check := "rule builds" },
  { file := lintFile, old := "(Command.mkState env) #[(header, messages.hasErrors)]"
    new := "(Command.mkState env) #[]", check := "rule builds" },
  { file := lintFile, old := "#[``Parser.Command.namespace, ``Parser.Command.end"
    new := "#[``Parser.Command.end", check := "coverage" },
  { file := lintFile, old := "``Parser.Command.end, ``Parser.Command.open]"
    new := "``Parser.Command.open]", check := "coverage" },
  { file := lintFile, old := "``Parser.Command.end, ``Parser.Command.open]"
    new := "``Parser.Command.end]", check := "coverage" },
  { file := lintFile, old := "(read.push (command, log.hasErrors))"
    new := "(read.push (command, false))", check := "rule builds" },
  { file := lintFile, old := "for source in plan.modules.filter (plan.isAgent ·.module) do"
    new := "for source in plan.modules do", check := "template" },
  { file := lintFile, old := "#[(header, messages.hasErrors)]"
    new := "#[(header, false)]", check := "rule builds" },
  { file := lintFile, old := "(owners.getD i.module #[i])"
    new := "#[i]", check := "grade" },
  { file := lintFile, old := "owners.getD i.module #[i]"
    new := "owners.getD i.module #[]", check := "template" },
  { file := lintFile, old := "    owners := owners.insert source.module imports\n"
    new := "", check := "grade" },
  { file := lintFile, old := "    unsafe enableInitializersExecution\n    let (env, messages) ← processHeaderCore"
    new := "    let (env, messages) ← processHeaderCore", check := "template" },
  { file := lintFile, old := "processHeaderCore header.startPos imports header.isModule {} messages input\n    let read"
    new := "processHeaderCore header.startPos header.imports header.isModule {} messages input\n    let read",
    check := "grade" },
  { file := lintFile, old := "  unsafe enableInitializersExecution\n  importModules"
    new := "  importModules", check := "template" },
  { file := lintFile, old := "  unsafe enableInitializersExecution\n  let (env, messages) ← processHeaderCore"
    new := "  let (env, messages) ← processHeaderCore", check := "template" },
  { file := lintFile, old := "if plan.isAgent i.module then { i with module := plan.challenge.module } else i"
    new := "i", check := "template" },
  { file := lintFile, old := "if let some error := state.commandState.messages.toList.find? (·.severity == .error) then"
    new := "if let some error := (none : Option Message) then", check := "template" },
  { file := lintFile, old := "fun info => !info.isTheorem && moduleOf"
    new := "fun info => moduleOf", check := "coverage" },
  { file := lintFile, old := "(← isProof e)"
    new := "false", check := "coverage" },
  { file := lintFile, old := "if expected == some (← inEnv program.env (shapeOf info)) then return #[]"
    new := "if true then return #[]", check := "template" },
  { file := lintFile, old := "moduleOf program.env info.name == plan.main"
    new := "true", check := "template" },
  { file := lintFile, old := "← (info.value? (allowOpaque := true)).mapM erased"
    new := "← pure none", check := "template" },
  { file := lintFile, old := " ++ (← mainProblems plan program)"
    new := "", check := "template" },
  { file := lakeFile, old := "let read ← if step == \"lint\" then run \"builds\" else pure 0"
    new := "let read ← pure 0", check := "rule builds" },
  { file := lakeFile, old := "  unless read == 0 do return read\n"
    new := "", check := "grade candidates" },
  { file := lakeFile, old := "  runBuild do return Job.mixArray (← roots.mapM fun mod => return (← mod.olean.fetch).map fun _ => ())\n"
    new := "", check := "grade" },
  { file := lakeFile, old := "(\"precompileImports\", config.precompileImports), "
    new := "", check := "template" },
  { file := lakeFile, old := "if lib.config.roots == #[world] && [\"moreLinkObjs\", \"precompileModules\"].contains field then none"
    new := "if false then none", check := "template" },
  { file := lakeFile, old := "if lib.config.roots == #[world] && [\"moreLinkObjs\""
    new := "if lib.name == `World && [\"moreLinkObjs\"", check := "claim dependenciesGraded" },
  { file := lakeFile, old := "let world := challenge.name.getPrefix ++ `World"
    new := "let world := `World", check := "claim dependenciesGraded" },
  { file := lakeFile, old := "other.keyName != owner.keyName && "
    new := "", check := "coverage" },
  { file := lakeFile, old := "      if (routesOf lib.config.toLeanConfig lib.config.precompileModules).isEmpty then continue\n"
    new := "", check := "coverage" },
  { file := lakeFile, old := "  for owner in packages do"
    new := "  for owner in #[pkg] do", check := "coverage" },
  { file := lakeFile, old := "other.leanLibs.any (·.name == lib.name)"
    new := "false", check := "coverage" },
  { file := lakeFile, old := "  unless moved.isEmpty do error"
    new := "  unless true do error", check := "template" },
  { file := lakeFile, old := " ++\n    (pkg.leanExes.filter (·.config.srcDir.toString != \".\")).map (s!\"lean_exe {·.name} sets srcDir\")"
    new := "", check := "template" },
  { file := lakeFile, old := "[\"moreLinkObjs\", \"precompileModules\"]"
    new := "[\"moreLinkObjs\", \"precompileModules\", \"moreLinkArgs\"]", check := "template" },
  { file := lakeFile, old := "  (pkg.leanExes.flatMap fun exe => (routesOf exe.config.toLeanConfig false).map (s!\"lean_exe {exe.name} sets {·}\")) ++\n"
    new := "", check := "template" },
  { file := lakeFile, old := "  (routesOf pkg.config.toLeanConfig pkg.config.precompileModules).map (s!\"package {pkg.baseName} sets {·}\") ++\n"
    new := "", check := "template" },
  { file := lakeFile, old := " ++\n  pkg.externLibs.map (s!\"extern_lib {·.name} links a library\")"
    new := "", check := "template" },
  { file := lakeFile, old := "  unless unlisted.isEmpty do error"
    new := "  unless true do error", check := "template" },
  { file := lintFile, old := "return if lib.components.isPrefixOf file.components then trusted.insert module else trusted"
    new := "return trusted", check := "template" },
  { file := lintFile, old := "return if lib.components.isPrefixOf file.components then trusted.insert module else trusted"
    new := "return trusted.insert module", check := "template" },
  { file := lintFile, old := "if program.trusted.contains module then #[] else data.constNames.filterMap program.env.find?"
    new := "data.constNames.filterMap program.env.find?", check := "template" },
  { file := lintFile, old := "((info.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[] ++"
    new := "#[] ++", check := "template" },
  { file := lintFile, old := "((info.value? (allowOpaque := true)).map"
    new := "((info.value? (allowOpaque := false)).map", check := "rule runs" },
  { file := lintFile, old := "(Compiler.getImplementedBy? env name).toArray ++ (if"
    new := "(if", check := "rule runs" },
  { file := lintFile, old := "(if env.contains unsafeRec then #[unsafeRec] else #[]) ++"
    new := "", check := "rule runs" },
  { file := lintFile, old := "(swaps.filter (·.1 == name)).map (·.2)"
    new := "#[]", check := "rule runs" },
  { file := lintFile, old := "  | none | some (.thmInfo _) => #[]"
    new := "  | none => #[]", check := "rule runs" },
  { file := lintFile, old := "info.safety == .partial"
    new := "true", check := "rule runs" },
  { file := lintFile, old := "(isCtorIdxCore? env name).isSome && target == name.str \"_impl\""
    new := "false", check := "coverage" },
  { file := lintFile, old := "  if isNoncomputable env `main then"
    new := "  if false then", check := "rule runs" },
  { file := lintFile, old := "if let some symbol := getExportNameFor? env info.name then"
    new := "if let some symbol := (none : Option Name) then", check := "rule runs" },
  { file := lintFile, old := "if let some extra := (← collectAxioms info.name).find? (!standardAxioms.contains ·) then"
    new := "if let some extra := (none : Option Name) then", check := "rule runs" },
  { file := lintFile, old := "if isExtern env name && !(challenge.externs.contains name ||"
    new := "if isExtern env name && !(false ||", check := "template" },
  { file := lintFile, old := "if isExtern env name && !(challenge.externs.contains name ||"
    new := "if !(challenge.externs.contains name ||", check := "template" },
  { file := lintFile, old := " || plan.worlds.any (·.1 == moduleOf env name)) then"
    new := ") then", check := "coverage" },
  { file := lintFile, old := "plan.worlds.any (·.1 == moduleOf env name)"
    new := "plan.worlds.any fun _ => true", check := "coverage" },
  { file := lintFile, old := "if let some target := Compiler.getImplementedBy? env name then"
    new := "if let some target := (none : Option Name) then", check := "rule runs" },
  { file := lintFile, old := "if let some base := Compiler.isUnsafeRecName? name then"
    new := "if let some base := (none : Option Name) then", check := "rule runs" },
  { file := lintFile, old := "tested.walk swaps (← getConstInfo test).type.getUsedConstants"
    new := "tested.walk swaps #[]", check := "rule test" },
  { file := lintFile, old := "if implemented && !reached.contains hole then"
    new := "if false then", check := "rule runs" },
  { file := lintFile, old := "if implemented && !reached.contains hole then"
    new := "if !reached.contains hole then", check := "rule pending" },
  { file := lintFile, old := "return if problems.isEmpty then 0 else 1"
    new := "return 0", check := "rule statement" },
  { file := lintFile, old := "  if isHole info then\n"
    new := "  if false then\n", check := "rule pending" },
  { file := lintFile, old := "  if (← collectAxioms name).contains ``sorryAx then"
    new := "  if false then", check := "rule pending" },
  { file := lintFile, old := "let errors := challenge.problems ++ runs"
    new := "let errors := runs", check := "rule runs" },
  { file := lintFile, old := "return if !errors.isEmpty then 1 else if !pending.isEmpty then 2 else 0"
    new := "return if !pending.isEmpty then 2 else if !errors.isEmpty then 1 else 0", check := "rule runs" },
  { file := lakeFile, old := "  unless cached.isEmpty do error"
    new := "  unless true do error", check := "template" },
  { file := lakeFile, old := "  unless exe.root.name == main do error"
    new := "  unless true do error", check := "template" },
  { file := lakeFile, old := "let main := challenge.name.getPrefix ++ `Main"
    new := "let main := `Main", check := "claim dependenciesGraded" },
  { file := lakeFile, old := "#[challenge.name, world, main].find? dep.isBuildableModule then"
    new := "#[challenge.name, world, main].find? (fun _ => false) then", check := "coverage" },
  { file := lakeFile, old := "for dep in (← getWorkspace).packages.filter (!·.isRoot) do"
    new := "for dep in (← getWorkspace).packages do", check := "template" },
  { file := lakeFile, old := "#[challenge.name, world, main].find?"
    new := "#[world, main].find?", check := "coverage" },
  { file := lakeFile, old := "#[challenge.name, world, main].find?"
    new := "#[challenge.name, main].find?", check := "coverage" },
  { file := lakeFile, old := "#[challenge.name, world, main].find?"
    new := "#[challenge.name, world].find?", check := "coverage" },
  { file := lakeFile, old := "#[challenge.name, world, main].find?"
    new := "#[`Challenge, `World, `Main].find?", check := "coverage" },
  { file := lakeFile, old := "(rootsNamed dep \"Challenge\")[0]?.bind"
    new := "(none : Option Name).bind", check := "coverage" },
  { file := lakeFile, old := "(← closureOf #[root]).find? (·.name == root.name.getPrefix ++ `World)"
    new := "dep.findModule? (root.name.getPrefix ++ `World)", check := "coverage" },
  { file := lakeFile, old := "(·.name == root.name.getPrefix ++ `World)"
    new := "(·.name == `World)", check := "coverage" },
  { file := lakeFile, old := "if dep.config.lintDriver == \"software_challenge/lint\" then"
    new := "if true then", check := "coverage" },
  { file := lakeFile, old := "    gradedOnly pkg roots\n"
    new := "", check := "coverage" },
  { file := lakeFile, old := "(challenge.name.getPrefix ++ `Solution).isPrefixOf mod.name"
    new := "(`Solution).isPrefixOf mod.name", check := "claim dependenciesGraded" },
  { file := lakeFile, old := "(← closureOf #[mod]).all (!isAgent ·)"
    new := "!isAgent mod", check := "rule builds" },
  { file := lakeFile, old := "(← closureOf #[mod]).all (!isAgent ·)"
    new := "true", check := "rule builds" },
  { file := lakeFile, old := "let readable ← (← closureOf roots)"
    new := "let readable ← (← closureOf #[challenge])", check := "grade" },
  { file := lakeFile, old := "mod.pkg.keyName == dep.keyName && "
    new := "", check := "coverage" },
  { file := lakeFile, old := "!graded.any (·.name == mod.name)"
    new := "false", check := "coverage" },
  { file := lakeFile, old := "closureOf (#[root] ++ mains)"
    new := "closureOf #[root]", check := "coverage" },
  { file := lakeFile, old := ".map (·.name, dep.baseName)"
    new := ".map (·.name, Name.anonymous)", check := "coverage" },
  { file := lakeFile, old := "let step := if args == [\"statement\"] then \"statement\" else \"lint\""
    new := "let step := if args.isEmpty then \"lint\" else \"lint\"", check := "grade" },
  { file := lakeFile, old := "let roots := if step == \"statement\" then #[challenge] else #[challenge, main]"
    new := "let roots := #[challenge, main]", check := "grade" },
  { file := lakeFile, old := "if mod.pkg.keyName == pkg.keyName && !found.any"
    new := "if !found.any", check := "coverage" }]

def Mutant.dir (mutant : Mutant) : String := s!"mutant-{hash (mutant.file, mutant.old, mutant.new, mutant.check)}"

def lineOfText (text old : String) : Nat := (((text.splitOn old).headD "").splitOn "\n").length

def mutantRun (context : Context) (checks : Array (String × (Context → Check String))) (mutant : Mutant) :
    Check String := do
  let some (_, check) := checks.find? (·.1 == mutant.check) | throw s!"no check is named {mutant.check}"
  let text ← IO.FS.readFile (context.lsc / mutant.file)
  unless (text.splitOn mutant.old).length == 2 do
    throw s!"{mutant.file} contains `{mutant.old}` {(text.splitOn mutant.old).length - 1} times, so the mutant names \
      no single place. Quote one place exactly, then run `lake test -- mutants`"
  let root := context.dir mutant.dir
  let lsc := root / "lsc"
  freshCopy context.lsc lsc
  (Edit.replace mutant.file mutant.old mutant.new).apply lsc
  discard <| step lsc #["build"] 0 []
  match ← (check { lsc, root }).run.toBaseIO with
  | .ok (.ok _) => throw s!"{mutant.file}:{lineOfText text mutant.old}: with `{mutant.old.trimAscii}` replaced by \
      `{mutant.new.trimAscii}`, {mutant.check} still holds, so no check needs that code. Add a fixture that fails \
      without it, or delete it, then run `lake test -- mutants`"
  | _ => return ""

end SoftwareChallengeTests
