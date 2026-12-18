import SoftwareChallenge.Problem
import SoftwareChallengeTests.Harness

namespace SoftwareChallengeTests

open SoftwareChallenge

structure Fixture where
  rule : Rule
  edits : List Edit := []
  candidate : List Edit := []
  command : Array String
  code : UInt32
  says : List String

def challenge : String := "Challenge.lean"

def solution : String := "Solution.lean"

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

public import Solution.Output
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

def text : String := include_str \"Output.lean\"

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
    says := ["Challenge.lean:1: Challenge imports Solution.Extra, so the agent may change the statement it solves",
      "ConstantFolding.helper is not a hole, a headline, a kill, a witness or a test",
      "ConstantFolding.stray_fact is not a hole", "ConstantFolding.partly is only partly `sorry`",
      "hole ConstantFolding.greet has type `IO Unit`, whose values may do IO",
      "hole ConstantFolding.server has type `ConstantFolding.Server`, whose values may do IO"]
    edits := [.write "Solution/Extra.lean" "module\n\npublic section\n\ndef extra : Nat := 0\n",
      .replace challenge "meta import SoftwareChallenge" "meta import SoftwareChallenge\npublic import Solution.Extra",
      .replace challenge "end ConstantFolding" "def helper (n : Nat) : Nat := n + 1\n\n\
        def partly (n : Nat) : Nat := if n = 0 then 0 else sorry\n\ndef greet : IO Unit := sorry\n\n\
        def server : Server := sorry\n\ntheorem stray_fact : 1 + 1 = 2 := rfl\n\nend ConstantFolding",
      .replace "ConstantFolding/Expr.lean" "end ConstantFolding" "structure Server where\n  run : IO Unit\n\n\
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
      .replace "ConstantFolding/Expr.lean" "end ConstantFolding" "@[expose] noncomputable def slowId (e : Expr) : Expr := \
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
      .replace "ConstantFolding/Expr.lean" "end ConstantFolding" "@[expose] def Keeps (f : Expr → Expr) : Prop := \
        ∀ n m, f (.lit n) = .lit m → m = n\n\n@[expose] def Ranges (f : Expr → Expr) : Prop :=\n  \
        ∀ (e : Expr) (i : Fin (eval (fun _ => 0) (f e) + 1)), i.val ≤ eval (fun _ => 0) (f e)\n\n\
        structure Reads (f : Expr → Expr) : Prop where\n  reads : ∀ n m, f (.lit n) = .lit m → m = n\n\n\
        end ConstantFolding"] },
  { rule := .world, command := statement, code := 1
    says := ["World.lean:11: ConstantFolding.inlined in World is not an `@[extern \"symbol\"] opaque` or the one \
        `class World : Prop`", "ConstantFolding.mirror in World is not", "ConstantFolding.defined in World is not",
      "ConstantFolding.Shape in World is not", "ConstantFolding.Costs in World is not",
      "ConstantFolding.Spare in World is not", "ConstantFolding.inWorld is an axiom",
      "world claim ConstantFolding.World.mirrorAgrees is not",
      "@[extern] opaque ConstantFolding.checked is described by 0 world claims",
      "@[extern] opaque ConstantFolding.double is described by 2 world claims",
      "State exactly one field `… : ∀ x…, ConstantFolding.checked x… = twin x…` in class World",
      "world claim ConstantFolding.World.shiftedLate is not `∀ x…, f x… = twin x…`",
      "world claim ConstantFolding.World.tiedAgrees is not",
      "ConstantFolding/Expr.lean:31: ConstantFolding.outside is @[extern] outside World",
      "World/Ext.lean:7: ConstantFolding.nativeSucc is @[extern] outside World",
      "ConstantFolding.closedLit is an axiom, so the challenge assumes what no test checks",
      "Extra/World.lean:7: ConstantFolding.extraNative is @[extern] outside World",
      "headline ConstantFolding.fold_extra assumes ConstantFolding.Extra, a class of Extra.World"]
    edits := [.replace "World.lean" "class World : Prop where" "@[extern c inline \"lean_nat_add(#1, #2)\"] opaque \
        inlined : @& Nat → @& Nat → Nat\n\ndef mirror (n : Nat) : Nat := n\n\n\
        @[extern \"lsc_defined\"] def defined (n : Nat) : Nat := n\n\n@[extern \"lsc_checked\"] opaque checked : Nat → Nat\n\n\
        @[extern \"lsc_double\"] opaque double : Nat → Nat\n\n@[extern \"lsc_shifted\"] opaque shifted : Nat → Nat\n\n\
        @[extern \"lsc_tied\"] opaque tied : Nat → Nat\n\nstructure Shape : Prop where\n  shapeAgrees : ∀ n, double n = n + n\n\n\
        class Costs where\n  cost : Nat\n\nclass World : Prop where",
      .replace "World.lean" "  addAgrees : ∀ a b, nativeAdd a b = a + b\n" "  addAgrees : ∀ a b, nativeAdd a b = a + b\n  \
        mirrorAgrees : ∀ n, mirror n = n\n  doubleAgrees : ∀ n, double n = n + n\n  doubleTwice : ∀ n, double n = 2 * n\n  \
        shiftedLate : ∀ n, shifted (n + 1) = n + 2\n  tiedAgrees : ∀ n, tied n = shifted n\n",
      .write "World/Ext.lean" "module\n\npublic section\n\nnamespace ConstantFolding\n\n\
        @[extern \"lsc_succ\"] opaque nativeSucc : Nat → Nat\n\nend ConstantFolding\n",
      .replace "World.lean" "module\n\npublic section" "module\n\npublic import World.Ext\n\npublic section",
      .replace "World.lean" "end ConstantFolding" "class Spare : Prop where\n  spareAgrees : ∀ n, checked n = n\n\n\
        axiom inWorld : ∀ n, checked n = n\n\nend ConstantFolding",
      .replace "World/native.c" nativeAdd (nativeAdd ++ "\n\n" ++ "\n".intercalate (["defined", "checked", "double", "shifted", "tied", "succ"].map
        fun name => s!"lean_obj_res lsc_{name}(lean_obj_arg n) \{ return n; }")),
      .replace "ConstantFolding/Expr.lean" "end ConstantFolding" "@[extern \"lsc_outside\"] opaque outside : Nat → Nat\n\n\
        axiom closedLit : closed (.lit 0) = true\n\nend ConstantFolding",
      .replace "lakefile.lean" "  roots := #[`ConstantFolding.Expr]" "  roots := #[`ConstantFolding.Expr, `Extra.World]",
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
      "test ConstantFolding.addAgrees_reused uses _private.Challenge.0.ConstantFolding.addAgrees_beyond_64_bits._native",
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
      .replace "ConstantFolding/Expr.lean" "end ConstantFolding" "@[expose] def Never (_ _ _ : Nat) (_ : List Nat) \
        (_ : Nat) : Prop := False\n\ndef subImpl (a b : Nat) : Nat := a + b\n\n\
        @[implemented_by subImpl] def twinSub (a b : Nat) : Nat := a - b\n\ndef noInputs : List Nat := []\n\n\
        @[implemented_by noInputs] def inputs : List Nat := [1]\n\nend ConstantFolding",
      .replace "World.lean" "class World : Prop where" "@[extern \"lsc_nat_mul\"] opaque nativeMul : @& Nat → @& Nat → \
        Nat\n\n@[extern \"lsc_nat_sub\"] opaque nativeSub : @& Nat → @& Nat → Nat\n\nclass World : Prop where",
      .replace "World.lean" "  addAgrees : ∀ a b, nativeAdd a b = a + b\n" "  addAgrees : ∀ a b, nativeAdd a b = a + b\n  \
        mulAgrees : ∀ a b, nativeMul a b = a * b\n  subAgrees : ∀ a b, nativeSub a b = twinSub a b\n",
      .replace "World.lean" "module\n\npublic section" "module\n\npublic import ConstantFolding.Expr\n\npublic section",
      .replace "World/native.c" nativeAdd (nativeAdd ++ "\n\nlean_obj_res lsc_nat_mul(b_lean_obj_arg a, b_lean_obj_arg b) \
        { return lean_nat_mul(a, b); }\n\nlean_obj_res lsc_nat_sub(b_lean_obj_arg a, b_lean_obj_arg b) { return lean_nat_add(a, b); }")] },
  { rule := .runs, command := lint, code := 1
    says := ["Main.lean:7: main of Main is noncomputable",
      "ConstantFolding.slowAdd, which main runs, is @[implemented_by ConstantFolding.fastAdd]",
      "ConstantFolding.fastPlain, which main runs, is @[implemented_by ConstantFolding.evil]",
      "ConstantFolding.outside, which main runs, is @[extern] outside World", "ConstantFolding.mirror is @[export lsc_mirror]",
      "ConstantFolding.hidden, which main runs, is @[extern] outside World",
      "ConstantFolding.swapped states `@f = @g` and uses sorryAx",
      "ConstantFolding.twice._unsafe_rec is declared by hand", "headline ConstantFolding.fold_idempotent uses sorry",
      "main of Main does not reach hole ConstantFolding.simplify", "no kill replaces hole ConstantFolding.simplify"]
    edits := [.replace "Main.lean" "public def main : IO Unit := IO.println (ConstantFolding.output (.add (.lit 2) (.lit 3)))"
        "theorem five_lt_six : 5 < 6 := (fun (_ : ConstantFolding.Expr → ConstantFolding.Expr) => Nat.lt_succ_self 5) \
        ConstantFolding.simplify\n\npublic noncomputable def main : IO Unit := do\n  \
        IO.println (ConstantFolding.output (.add (.lit 2) (.lit 3)))\n  IO.println (⟨5, five_lt_six⟩ : Fin 6)",
      .replace challenge "def output (e : Expr) : String := sorry" simplified,
      .write "ConstantFolding/Runs.lean" reachedOwned,
      .replace "lakefile.lean" "roots := #[`ConstantFolding.Expr]" "roots := #[`ConstantFolding.Expr, `ConstantFolding.Runs]",
      .replace "Solution/Fold.lean" "public import ConstantFolding.Expr" "public import ConstantFolding.Expr\n\
        public import ConstantFolding.Runs",
      .replace "Solution/Fold.lean" "def fold : Expr → Expr" "def simplify (e : Expr) : Expr := e\n\n\
        opaque viaOpaque : Nat → Nat := hidden\n\ndef twice._unsafe_rec (n : Nat) : Nat := n\n\n\
        def twice (n : Nat) : Nat := n + n\n\ndef fold : Expr → Expr",
      .replace "Solution/Fold.lean" "  | .lit n => .lit n\n" "  | .lit n => let _ := slowAdd (plain n) (twice n + viaOpaque n); .lit n\n",
      .replace solution "fold (fold e) = fold e :=\n  fold_eq_self_of_normal (fold e) (normal_fold e)"
        "fold (fold e) = fold e := by\n  sorry",
      .replace "Solution/Output.lean" "end ConstantFolding" "theorem swapped : @nativeAdd = @Nat.add := by\n  sorry\n\n\
        end ConstantFolding"] },
  { rule := .builds, command := lint, code := 1
    says := ["Solution/Built.lean:4: `meta` is a keyword that the agent's files may not use, so the build may do what \
        no check reads. Delete it, and write the solution without the keywords meta, unsafe, include_str, by_elab, \
        run_tac, native_decide, then run `lake lint`.",
      "Solution/Built.lean:11: `#eval` is a command that the agent's files may not use, so the build may do what no \
        check reads. Delete it, and write the solution with declarations, module docs, namespace, section, end, open, \
        variable, universe, include, attribute, set_option, mutual and `in` alone, then run `lake lint`.",
      "Solution/Built.lean:13: `#eval!` is a command", "Solution/Built.lean:15: `run_cmd` is a command",
      "Solution/Built.lean:17: `run_elab` is a command", "Solution/Built.lean:19: `run_meta` is a command",
      "Solution/Built.lean:21: `by_elab` is a keyword", "Solution/Built.lean:24: `run_tac` is a keyword",
      "Solution/Built.lean:27: `macro` is a command", "Solution/Built.lean:29: `macro_rules` is a command",
      "Solution/Built.lean:31: `syntax` is a command", "Solution/Built.lean:33: `elab` is a command",
      "Solution/Built.lean:35: `elab_rules` is a command", "Solution/Built.lean:37: `notation` is a command",
      "Solution/Built.lean:39: LSC cannot read this command with the syntax of Lean and of the owner's modules",
      "Solution/Built.lean:41: `infixl` is a command", "Solution/Built.lean:43: `declare_syntax_cat` is a command",
      "Solution/Built.lean:45: `meta` is a keyword",
      "Solution/Built.lean:47: `set_option compiler.checkMeta` is an option that the agent's files may not use, so the \
        build may do what no check reads. Delete it, and set only the options maxRecDepth, maxHeartbeats, \
        linter.unusedVariables, then run `lake lint`.",
      "Solution/Built.lean:50: `deprecated_syntax` is a command", "Solution/Built.lean:56: `#html` is a command",
      "Solution/Built.lean:58: `set_option Elab.inServer` is an option", "Solution/Built.lean:61: `#guard` is a command",
      "Solution/Built.lean:63: `unsafe` is a keyword", "Solution/Built.lean:65: `include_str` is a keyword",
      "Solution/Built.lean:67: `@[reducible]` is an attribute that the agent's files may not use, so the build may do \
        what no check reads. Delete it, and use only the attributes simp, expose, inline, noinline, specialize, then run \
        `lake lint`.",
      "Solution/Built.lean:69: `@[irreducible]` is an attribute",
      "Solution/Built.lean:72: `set_option trace.Meta.synthInstance` is an option",
      "Solution/Built.lean:75: `macro` is a command", "Solution/Built.lean:78: `#eval` is a command",
      "Solution/Built.lean:82: `#check` is a command", "Solution/Built.lean:91: `native_decide` is a keyword",
      "Solution/Built.lean:93: `native` is a tactic option that the agent's files may not use, so the build may do what \
        no check reads. Delete it, and set only the tactic options other than native, config, then run `lake lint`.",
      "Solution/Built.lean:95: `native` is a tactic option", "Solution/Built.lean:97: `config` is a tactic option",
      "Solution/Unread.lean:1: LSC cannot read this command"]
    edits := [.write "Solution/Built.lean" buildTime,
      .write "Solution/Unread.lean" "module\n\npublic import ConstantFolding.Missing\n",
      .replace solution "public import Solution.Output" "public import Solution.Output\nimport Solution.Built",
      .replace "Main.lean" "import Solution\n" "import Solution\nimport Solution.Unread\n"] },
  { rule := .pending, command := lint, code := 2
    says := ["hole ConstantFolding.output is not implemented yet", "headline ConstantFolding.fold_idempotent uses sorry",
      "headline ConstantFolding.output_correct uses sorry",
      "hole ConstantFolding.simplify is not declared in a module that Main imports",
      "headline ConstantFolding.simplify_normalizes is not declared", "Pending: 5",
      "Done: 1 of 3 holes, 4 of 7 headlines, 1 of 1 witnesses"]
    edits := [.replace challenge "def output (e : Expr) : String := sorry" simplified,
      .replace challenge "end ConstantFolding" "theorem simplify_normalizes (e : Expr) : normal (simplify e) = true := by\n  \
        sorry\n\ntheorem simplify_normalizes_rejects_identity : kill simplify_normalizes (simplify := id) := by\n  \
        intro h\n  exact absurd (h (.add (.lit 1) (.lit 2))) (by decide)\n\nend ConstantFolding",
      .replace solution "fold (fold e) = fold e :=\n  fold_eq_self_of_normal (fold e) (normal_fold e)"
        "fold (fold e) = fold e := by\n  sorry",
      .replace solution "simp only [output, evalNative_eq, fold_preserves_meaning]" "sorry",
      .replace "Solution/Output.lean" "toString (evalNative (fun _ => 0) (fold e))" "sorry"] },
  { rule := .owned, command := grade, code := 1
    says := ["candidate changes ConstantFolding/Expr.lean, Solution/inputs.txt, World/native.c, lakefile.lean"]
    candidate := [.replace "ConstantFolding/Expr.lean" "end ConstantFolding"
        "theorem eval_lit (env : Nat → Nat) (n : Nat) : eval env (.lit n) = n := rfl\n\nend ConstantFolding",
      .replace "World/native.c" "lean_nat_add(a, b)" "lean_nat_sub(a, b)",
      .replace "lakefile.lean" "  leanOptions := #[⟨`autoImplicit, false⟩]" "  leanOptions := #[⟨`autoImplicit, false⟩]\n  \
        moreLinkArgs := #[]",
      .write "Solution/inputs.txt" "2 3\n"] }]

end SoftwareChallengeTests
