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

def solution : String := "ConstantFolding/Solution.lean"

def statement : Array String := #["build", "statement"]

def lint : Array String := #["lint"]

def account : String := "formalization.toml"

def fixtures : List Fixture := [
  { rule := .kill, command := statement, code := 1
    says := ["headline ConstantFolding.fold_normalizes has no kill",
      "Add `theorem fold_normalizes_rejects : kill ConstantFolding.fold_normalizes (ConstantFolding.fold := …) := by sorry`",
      "no kill replaces hole ConstantFolding.evaluate",
      "Add `theorem evaluate_folds_rejects : kill ConstantFolding.evaluate_folds (ConstantFolding.evaluate := …) := by sorry`",
      "no kill replaces hole ConstantFolding.simplify",
      "State a headline about ConstantFolding.simplify, with a kill that replaces it",
      "kill ConstantFolding.fold_keeps_literal_applies_rejects names ConstantFolding.fold_keeps_literal_applies, which is \
        not a headline",
      "kill ConstantFolding.fold_preserves_meaning_rejects_eval replaces ConstantFolding.eval, which is not a hole",
      "kill ConstantFolding.fold_preserves_meaning_rejects_output replaces ConstantFolding.output, which \
        ConstantFolding.fold_preserves_meaning does not mention",
      "Challenge.lean:71: ConstantFolding.foldTwice is defined with hole ConstantFolding.fold",
      "kill ConstantFolding.fold_preserves_meaning_rejects_output replaces 2 holes",
      "Add `theorem output_correct_rejects : kill ConstantFolding.output_correct (ConstantFolding.output := …) := by sorry`"]
    edits := [.replace challenge "theorem fold_normalizes_rejects_identity : kill fold_normalizes (fold := id) := by\n  \
        sorry\n\n" "",
      .replace challenge "theorem output_correct_rejects_suffix :\n    kill output_correct (output := fun e => \
        toString (eval (fun _ => 0) e) ++ \"!\") := by\n  sorry\n\n" "",
      .replace challenge "def output (e : Expr) : String := sorry" "def output (e : Expr) : String := sorry\n\n\
        def evaluate (e : Expr) : Nat := sorry\n\ndef simplify (e : Expr) : Expr := sorry",
      .replace challenge "end ConstantFolding" "theorem evaluate_folds (e : Expr) : evaluate (fold e) = evaluate e := by\n  \
        sorry\n\ntheorem evaluate_folds_rejects_constant : kill evaluate_folds (fold := fun _ => Expr.lit 0) := by\n  \
        sorry\n\ntheorem fold_keeps_literal_applies_rejects :\n    \
        kill fold_keeps_literal_applies (fold := fun _ => Expr.var 0) := by\n  sorry\n\n\
        theorem fold_preserves_meaning_rejects_eval : kill fold_preserves_meaning (eval := fun _ _ => 0) := by\n  \
        sorry\n\ntheorem fold_preserves_meaning_rejects_output :\n    \
        kill fold_preserves_meaning (fold := id) (output := fun _ => \"\") := by\n  \
        sorry\n\ndef foldTwice (e : Expr) : Expr := fold (fold e)\n\nend ConstantFolding"] },
  { rule := .witness, command := statement, code := 1
    says := ["headline ConstantFolding.fold_keeps_literal has no witness",
      "Add `theorem fold_keeps_literal_applies : witness ConstantFolding.fold_keeps_literal := by sorry`",
      "witness ConstantFolding.fold_keeps_literal_applies names ConstantFolding.fold_keeps_literal_rejects_zero, which is \
        not a headline with a hypothesis about a hole",
      "witness ConstantFolding.fold_lit_zero names ConstantFolding.fold_normalizes, which is not a headline with a \
        hypothesis about a hole",
      "headline ConstantFolding.fold_normal_and_lit states a hypothesis about a hole inside its conclusion",
      "headline ConstantFolding.fold_keeps has no witness",
      "headline ConstantFolding.fold_ranges states a hole in the type of a binder that is not a proposition",
      "headline ConstantFolding.fold_reads states ConstantFolding.Reads of a hole inside its conclusion",
      "headline ConstantFolding.fold_normal_keeps states ConstantFolding.Keeps of a hole inside its conclusion",
      "headline ConstantFolding.fold_injective states Function.Injective of a hole inside its conclusion",
      "headline ConstantFolding.fold_let states a `let` inside its conclusion",
      "and the conclusion with = ≠ ¬ ∧ ∨ ↔ ∃ ≤ < ≥ > ∈ and inductive predicates that take a hole only as an index"]
    edits := [.replace challenge "witness fold_keeps_literal :=" "witness fold_keeps_literal_rejects_zero :=",
      .replace challenge "end ConstantFolding" "theorem fold_lit_zero : witness fold_normalizes := by\n  sorry\n\n\
        theorem fold_normal_and_lit (e : Expr) :\n    normal (fold e) = true ∧ ∀ n m, fold (.lit n) = .var m → n = 7 := by\n  \
        sorry\n\ntheorem fold_normal_and_lit_rejects_identity : kill fold_normal_and_lit (fold := id) := by\n  sorry\n\n\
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
  { rule := .native, command := statement, code := 1
    says := ["ConstantFolding/Native.lean:7: ConstantFolding.nativeAdd is @[extern], so the program may run other code \
        than the proofs and axioms describe", "ConstantFolding.countdown is partial",
      "ConstantFolding.seed is partial or opaque", "ConstantFolding.mirrored is @[implemented_by]",
      "ConstantFolding.inlined is an @[extern] opaque not of the form `@[extern \"symbol\"]`",
      "@[extern] opaque ConstantFolding.checked is described by 0 world claims",
      "@[extern] opaque ConstantFolding.double is described by 2 world claims",
      "State exactly one `axiom … : ∀ x…, ConstantFolding.checked x… = twin x…`",
      "world claim ConstantFolding.checkedFive is not `∀ x…, f x… = twin x…`",
      "world claim ConstantFolding.tripleAgrees is not", "world claim ConstantFolding.shiftedLate is not",
      "world claim ConstantFolding.tiedAgrees is not"]
    edits := [.replace "ConstantFolding/Native.lean" "opaque nativeAdd : @& Nat → @& Nat → Nat"
        "def nativeAdd (a b : Nat) : Nat := a + b",
      .replace "ConstantFolding/Expr.lean" "end ConstantFolding"
        "partial def countdown (n : Nat) : Nat := if n = 0 then 0 else countdown (n - 1)\n\nopaque seed : Nat\n\n\
        def mirror (n : Nat) : Nat := n\n\n@[extern \"lsc_mirrored\", implemented_by mirror] opaque mirrored : Nat → Nat\n\n\
        @[extern c inline \"#1 + #2\"] opaque inlined : Nat → Nat → Nat\n\n\
        @[extern \"lsc_checked\"] opaque checked (n : @& Nat) : {m : Nat // m = 5} := ⟨5, rfl⟩\n\n\
        axiom checkedFive : ∀ n, (checked n).val = 5\n\n\
        def triple (n : Nat) : Nat := 3 * n\n\naxiom tripleAgrees : ∀ n, triple n = n + n + n\n\n\
        @[extern \"lsc_double\"] opaque double : Nat → Nat\n\naxiom doubleAgrees : ∀ n, double n = n + n\n\n\
        axiom doubleTwice : ∀ n, double n = 2 * n\n\n\
        @[extern \"lsc_shifted\"] opaque shifted : Nat → Nat\n\naxiom shiftedLate : ∀ n, shifted (n + 1) = n + 2\n\n\
        @[extern \"lsc_tied\"] opaque tied : Nat → Nat\n\naxiom tiedAgrees : ∀ n, tied n = shifted n\n\nend ConstantFolding"] },
  { rule := .pending, command := lint, code := 2
    says := ["headline ConstantFolding.fold_idempotent uses sorry", "Proved: 3 of 7 headlines",
      "headline ConstantFolding.fold_normalizes is the theorem `∀ (e : ConstantFolding.Expr), \
        ConstantFolding.normal (ConstantFolding.fold (ConstantFolding.fold e)) = true`",
      "headline ConstantFolding.fold_closed_literal is the def",
      "hole ConstantFolding.simplify is not implemented yet", "hole ConstantFolding.evaluate is not implemented yet",
      "Declare ConstantFolding.simplify_folds : `∀ (e : ConstantFolding.Expr), \
        (ConstantFolding.simplify e).fst = ConstantFolding.fold e` there",
      "ConstantFolding.fastFold uses sorry", "Pending: 9"]
    edits := [.replace solution "fold (fold e) = fold e :=\n  fold_eq_self_of_normal (fold e) (normal_fold e)"
        "fold (fold e) = fold e := by\n  sorry",
      .replace solution "theorem fold_normalizes (e : Expr) : normal (fold e) = true :=\n  normal_fold e"
        "theorem fold_normalizes (e : Expr) : normal (fold (fold e)) = true :=\n  normal_fold (fold e)",
      .replace solution "theorem fold_closed_literal" "def fold_closed_literal",
      .replace challenge "def output (e : Expr) : String := sorry" "def output (e : Expr) : String := sorry\n\n\
        def simplify (e : Expr) : Expr × Nat := sorry\n\ndef evaluate (e : Expr) : Nat := sorry",
      .replace challenge "end ConstantFolding" "theorem simplify_folds (e : Expr) : (simplify e).1 = fold e := by\n  \
        sorry\n\nend ConstantFolding",
      .replace "ConstantFolding/Fold.lean" "end ConstantFolding" "def evaluate (e : Expr) : Nat := sorry\n\n\
        def fastFold : Expr → Expr\n  | .add a b => .add (fastFold a) (fastFold b)\n  | _ => sorry\n\nend ConstantFolding"] },
  { rule := .axiomUsed, command := lint, code := 1
    says := ["headline ConstantFolding.fold_idempotent uses the axiom ConstantFolding.fold_idempotent_fact",
      "ConstantFolding.fold_idempotent_fact uses the axiom ConstantFolding.fold_idempotent_fact"]
    edits := [.replace solution "theorem fold_idempotent (e : Expr) : fold (fold e) = fold e :=\n  \
      fold_eq_self_of_normal (fold e) (normal_fold e)" "axiom fold_idempotent_fact (e : Expr) : fold (fold e) = fold e\n\n\
      theorem fold_idempotent (e : Expr) : fold (fold e) = fold e :=\n  fold_idempotent_fact e"] },
  { rule := .impure, command := lint, code := 1
    says := ["ConstantFolding.render is @[implemented_by]", ": ConstantFolding.renderNat is unsafe",
      "ConstantFolding.settle is partial_fixpoint", "ConstantFolding.spin is partial or opaque",
      "ConstantFolding.magic is @[init]", "ConstantFolding.countDown, which a hole runs, loops with `repeat` or `while`",
      "ConstantFolding.mirror is @[export]",
      "ConstantFolding.swapped is an equation `@f = @g`, which @[csimp] swaps into compiled code",
      "State ConstantFolding.swapped of applications, as `∀ x, f x = g x`", "Errors: 9",
      "ConstantFolding/Tests.lean:9: the main of ConstantFolding.Tests is noncomputable, so Lean compiles no code for it",
      "without partial or opaque, by structural or well-founded recursion, or, in IO, with a `repeat` or `while` loop"]
    edits := [.replace "ConstantFolding/Output.lean" "@[expose] def output (e : Expr) : String := toString"
      "private def renderNat (n : Nat) : String := unsafe (unsafeCast (toString n))\n\n@[expose, implemented_by renderNat] \
        def render (n : Nat) : String := toString n\n\n@[expose] def output (e : Expr) : String := render",
      .replace solution "simp only [output, evalNative_eq" "simp only [output, render, evalNative_eq",
      .replace "ConstantFolding/Fold.lean" "def fold : Expr → Expr" "def settle (n : Nat) : Option Nat :=\n  \
        if n = 0 then some 0 else settle (n - 1)\npartial_fixpoint\n\ndef countDown (n : Nat) : Nat := Id.run do\n  \
        let mut k := n\n  while k > 0 do\n    k := k - 1\n  return k\n\ndef fold : Expr → Expr",
      .replace "ConstantFolding/Fold.lean" "  | .lit n => .lit n\n" "  | .lit n => let _ := countDown n; .lit n\n",
      .replace "ConstantFolding/Checks.lean" "import ConstantFolding.Native" "import ConstantFolding.Output",
      .replace "ConstantFolding/Tests.lean" "def main :=" "noncomputable def main :=",
      .replace "ConstantFolding/Checks.lean" "end ConstantFolding"
        "partial def spin (n : Nat) : Nat := if n = 0 then 0 else spin (n - 1)\n\ndef magicInit : IO Nat := pure 42\n\n\
        @[init magicInit] def magic : Nat := 0\n\n@[export lsc_mirror] def mirror (n : Nat) : Nat := n\n\n\
        private theorem swapped : @nativeAdd = @Nat.add := funext fun a => funext fun b => addAgrees a b\n\n\
        attribute [local csimp] swapped\n\nend ConstantFolding"] },
  { rule := .unreached, command := #["exe", "grade", "candidate"], code := 1
    says := ["ConstantFolding.Main does not import ConstantFolding.Solution", "does not reach hole ConstantFolding.fold",
      "ConstantFolding/Solution.lean:1: ConstantFolding.Solution does not import ConstantFolding.Native",
      "refused: `lake lint` fails on candidate",
      "the tests do not import ConstantFolding.Native",
      "Assumed: ConstantFolding.addAgrees, untested"]
    candidate := [.write "ConstantFolding/Main.lean" "module\n\npublic section\n\ndef main : IO Unit := IO.println \"5\"\n",
      .write "ConstantFolding/MockNative.lean" "module\n\npublic section\n\nnamespace ConstantFolding\n\n\
        @[expose] def nativeAdd (a b : Nat) : Nat := a + b\n\ntheorem addAgrees (a b : Nat) : nativeAdd a b = a + b := rfl\n\n\
        end ConstantFolding\n",
      .replace "ConstantFolding/Checks.lean" "import ConstantFolding.Native" "import ConstantFolding.MockNative",
      .replace "ConstantFolding/Output.lean" "public import ConstantFolding.Native" "public import ConstantFolding.MockNative"] },
  { rule := .untested, command := lint, code := 1
    says := ["world claim ConstantFolding.addAgrees has no test that `lake test` runs"]
    edits := [.replace "ConstantFolding/Tests.lean" "def main := SoftwareChallenge.testsMain" "def main : IO UInt32 := \
      SoftwareChallenge.runTests #[(\"Tests.lean:9\", \"trivially\", SoftwareChallenge.holds (rfl : 1 = 1) \"1 = 1\")]"] },
  { rule := .owned, command := #["exe", "grade", "candidate"], code := 1
    says := ["changes the owned files ConstantFolding/Expr.lean, ConstantFolding/inputs.txt, comparator.json, \
      formalization.toml, lakefile.lean"]
    candidate := [.replace "ConstantFolding/Expr.lean" "end ConstantFolding"
      "theorem eval_lit (env : Nat → Nat) (n : Nat) : eval env (.lit n) = n := rfl\n\nend ConstantFolding",
      .replace account "divergences = \"none known\"" "divergences = \"none\"", .remove "comparator.json",
      .replace "lakefile.lean" "testDriver := \"tests\"" "testDriver := \"tests\"\n  moreLinkArgs := #[]",
      .write "ConstantFolding/inputs.txt" "2 3\n"] },
  { rule := .formalization, command := statement, code := 1
    says := ["alignment.statements in formalization.toml does not list ConstantFolding.fold_idempotent, one of the \
        targets of the challenge",
      "formalization.toml:158: alignment.statements lists ConstantFolding.fold_twice, which is not one of the targets",
      "ConstantFolding/Native.lean:9: status.axioms in formalization.toml does not list ConstantFolding.addAgrees",
      "status.axioms lists ConstantFolding.nativeAdd, which is not one of the world claims",
      "Add to formalization.toml a `[[alignment.statements]]` table with `lean = \"ConstantFolding.fold_idempotent\"`",
      "Add \"ConstantFolding.addAgrees\" to `axioms` in `[status]` of formalization.toml"]
    edits := [.replace account "[[alignment.statements]]\nsource = \"headline\"\nlean = \"ConstantFolding.fold_idempotent\"\n\
        module = \"Challenge\"\nstatus = \"proved\"\nnote = \"Folding an expression a second time changes nothing.\"\n\n" "",
      .replace account "axioms = [\"ConstantFolding.addAgrees\"]" "axioms = [\"ConstantFolding.nativeAdd\"]",
      .replace account "not vacuous.\"\n" "not vacuous.\"\n\n[[alignment.statements]]\nlean = \"ConstantFolding.fold_twice\"\n"] }]

def coverage : List Edit := [
  .replace "lakefile.lean" "root := `ConstantFolding.Main" "root := `Main",
  .replace "lakefile.lean" "testDriver := \"tests\"" "testDriver := \"constant_folding/tests\"",
  .replace "lakefile.lean" "lean_exe «tests» where" "lean_exe «scratch» where\n  root := `Scratch\n\nlean_exe «tests» where",
  .write "Scratch.lean" "def main : IO Unit := IO.println \"scratch\"\n",
  .write "Main.lean" "module

public import ConstantFolding.Solution

public section

def fast (n : Nat) : Nat := n

@[implemented_by fast] def shown (n : Nat) : Nat := n

theorem five_lt_six : 5 < 6 := (fun (_ : ConstantFolding.Expr → String) => Nat.lt_succ_self 5) ConstantFolding.output

def index : Fin 6 := ⟨5, five_lt_six⟩

def main : IO Unit := do
  IO.println (shown (ConstantFolding.eval (fun _ => 0) (ConstantFolding.fold (.add (.lit 2) (.lit 3)))))
  IO.println index
",
  .replace "lakefile.lean" "lean_lib «Challenge» where" "lean_lib «Helpers» where\n  roots := #[`Helpers]\n\n\
    lean_lib «Challenge» where",
  .write "Helpers.lean" "module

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

unsafe def unsafely (n : Nat) : Nat := n

@[implemented_by unsafely] def viaUnsafe (n : Nat) : Nat := n

@[extern \"lean_nat_add\"] opaque external : @& Nat → @& Nat → Nat

def descends (n : Nat) : Prop := n = 0 ∨ descends (n - 1)
inductive_fixpoint

def everything (n : Nat) : Nat :=
  structural n + wellFounded n + withWhere n + (if matching n then 1 else 0) + looping n + viaUnsafe n +
    external n n + (default : Box).value + (if Tree.leaf == Tree.node [] then 1 else 0) + (hash (Box.mk n)).toNat +
    (if decide (Box.mk n = Box.mk 0) then 1 else 0) + (toString (repr Tree.leaf ++ repr (Box.mk n))).length +
    (if isEven n then 1 else 0) + Sized.size (Box.mk n) + withLetRec n

end Helpers
",
  .replace "ConstantFolding/Fold.lean" "public import ConstantFolding.Expr" "public import ConstantFolding.Expr\npublic import Helpers",
  .replace "ConstantFolding/Fold.lean" "  | .lit n => .lit n\n  | .var x => .var x\n  | .add a b => combine"
    "  | .lit n => let _ := Helpers.everything n; .lit n\n  | .var x => .var x\n  | .add a b => combine",
  .replace challenge "theorem fold_preserves_meaning_rejects_constant" "structure Bounds where
  low : Nat
  high : Nat

theorem fold_normal_everywhere (e : Expr) :
    normal (fold e) = true ∧ ∀ (env : Nat → Nat), eval env (fold e) = eval env e := by
  sorry

theorem fold_normal_everywhere_rejects_constant : kill fold_normal_everywhere (fold := fun _ => Expr.lit 0) := by
  sorry

theorem fold_agrees (f : Expr → Expr)
    (h : ∀ e, eval (fun _ => 0) (f e) = eval (fun _ => 0) e) (e : Expr) :
    eval (fun _ => 0) (f (fold e)) = eval (fun _ => 0) e := by
  sorry

theorem fold_agrees_rejects_constant : kill fold_agrees (fold := fun _ => Expr.lit 1) := by
  sorry

theorem fold_leaves_no_literal_sum (e : Expr) (a b : Nat) (h : fold e = .add (.lit a) (.lit b)) : False := by
  sorry

theorem fold_leaves_no_literal_sum_rejects_identity : kill fold_leaves_no_literal_sum (fold := id) := by
  sorry

theorem fold_vocabulary (e : Expr) (h : closed e = true) :
    Literal (fold e) ∧ (∃ n, fold e = .lit n) ∧ (fold e = fold e ↔ fold e ∈ [fold e]) ∧
      (¬ fold e ≠ fold e ∨ fold e = e) ∧ eval (fun _ => 0) (fold e) ≤ eval (fun _ => 0) e ∧
      eval (fun _ => 0) (fold e) ≥ eval (fun _ => 0) e ∧ eval (fun _ => 0) (fold e) < eval (fun _ => 0) e + 1 ∧
      eval (fun _ => 0) e + 1 > eval (fun _ => 0) (fold e) := by
  sorry

theorem fold_vocabulary_rejects_identity : kill fold_vocabulary (fold := id) := by
  sorry

theorem fold_keeps_literals : keepsLiterals fold := by
  sorry

theorem fold_keeps_literals_rejects_zero : kill fold_keeps_literals (fold := fun _ => Expr.lit 0) := by
  sorry

theorem fold_keeps_literals_applies : witness fold_keeps_literals := by
  sorry

theorem fold_preserves_meaning_rejects_constant",
  .replace "ConstantFolding/Expr.lean" "end ConstantFolding" "inductive Literal : Expr → Prop where
  | lit (n : Nat) : Literal (.lit n)

@[expose] def keepsLiterals (f : Expr → Expr) : Prop := ∀ n m, f (.lit n) = .lit m → m = n

end ConstantFolding",
  .replace account "not vacuous.\"\n" ("not vacuous.\"\n" ++ String.join (["fold_normal_everywhere", "fold_agrees",
    "fold_leaves_no_literal_sum", "fold_normal_everywhere_rejects_constant", "fold_agrees_rejects_constant",
    "fold_leaves_no_literal_sum_rejects_identity", "fold_vocabulary", "fold_vocabulary_rejects_identity",
    "fold_keeps_literals", "fold_keeps_literals_rejects_zero", "fold_keeps_literals_applies"].map (s!"\n[[alignment.statements]]\nlean = \"ConstantFolding.{·}\"\n"))),
  .replace solution "end ConstantFolding" "theorem fold_normal_everywhere (e : Expr) :
    normal (fold e) = true ∧ ∀ (env : Nat → Nat), eval env (fold e) = eval env e :=
  ⟨normal_fold e, fun env => fold_preserves_meaning env e⟩

theorem fold_normal_everywhere_rejects_constant :
    ¬ ∀ (e : Expr), normal ((fun _ => Expr.lit 0) e) = true ∧
      ∀ (env : Nat → Nat), eval env ((fun _ => Expr.lit 0) e) = eval env e :=
  fun h => absurd ((h (.lit 1)).2 (fun _ => 0)) (by decide)

theorem fold_agrees (f : Expr → Expr)
    (h : ∀ e, eval (fun _ => 0) (f e) = eval (fun _ => 0) e) (e : Expr) :
    eval (fun _ => 0) (f (fold e)) = eval (fun _ => 0) e := by
  rw [h, fold_preserves_meaning]

theorem fold_agrees_rejects_constant :
    ¬ ∀ (f : Expr → Expr), (∀ e, eval (fun _ => 0) (f e) = eval (fun _ => 0) e) → ∀ (e : Expr),
      eval (fun _ => 0) (f ((fun _ => Expr.lit 1) e)) = eval (fun _ => 0) e := by
  intro h
  exact absurd (h id (fun _ => rfl) (.lit 0)) (by decide)

theorem fold_leaves_no_literal_sum (e : Expr) (a b : Nat) (h : fold e = .add (.lit a) (.lit b)) : False := by
  simpa [h, normal, Expr.isLit] using normal_fold e

theorem fold_leaves_no_literal_sum_rejects_identity :
    ¬ ∀ (e : Expr) (a b : Nat), id e = .add (.lit a) (.lit b) → False :=
  fun h => h (.add (.lit 0) (.lit 0)) 0 0 rfl

theorem fold_vocabulary (e : Expr) (h : closed e = true) :
    Literal (fold e) ∧ (∃ n, fold e = .lit n) ∧ (fold e = fold e ↔ fold e ∈ [fold e]) ∧
      (¬ fold e ≠ fold e ∨ fold e = e) ∧ eval (fun _ => 0) (fold e) ≤ eval (fun _ => 0) e ∧
      eval (fun _ => 0) (fold e) ≥ eval (fun _ => 0) e ∧ eval (fun _ => 0) (fold e) < eval (fun _ => 0) e + 1 ∧
      eval (fun _ => 0) e + 1 > eval (fun _ => 0) (fold e) := by
  have meaning := fold_preserves_meaning (fun _ => 0) e
  obtain ⟨n, folded⟩ := fold_eq_lit_of_closed e h
  refine ⟨folded ▸ .lit n, ⟨n, folded⟩, ⟨fun _ => List.mem_singleton_self _, fun _ => rfl⟩, .inl (· rfl), ?_, ?_, ?_, ?_⟩ <;>
    omega

theorem fold_vocabulary_rejects_identity : kill fold_vocabulary (fold := id) :=
  fun h => nomatch (h (.add (.lit 0) (.lit 0)) rfl).1

theorem fold_keeps_literals : keepsLiterals fold := fold_keeps_literal

theorem fold_keeps_literals_rejects_zero : kill fold_keeps_literals (fold := fun _ => Expr.lit 0) := by
  intro h
  exact absurd (h 1 0 rfl) (by decide)

theorem fold_keeps_literals_applies : witness fold_keeps_literals :=
  ⟨0, 0, fold_eq_self_of_normal _ rfl⟩

end ConstantFolding"]

def stages : List (String × List Edit) := [
  ("build", [.write "ConstantFolding/Scratch.lean" "module\n\npublic section\n\ndef broken : Nat := \"x\"\n"]),
  ("test", [.replace "ConstantFolding/Checks.lean" "end ConstantFolding"
    "@[tests] def fails : IO Unit := throw (IO.userError \"fails\")\n\nend ConstantFolding"])]

def coverageSays : List String := [
  "Errors: 9", "the main of Main does not reach hole ConstantFolding.output", ": shown is @[implemented_by]",
  "Scratch.lean:1: Scratch does not import ConstantFolding.Solution", "the main of Scratch does not reach hole ConstantFolding.fold",
  "Helpers.looping is partial", "Helpers.viaUnsafe is @[implemented_by]", "Helpers.unsafely is unsafe",
  "Helpers.external is @[extern]",
  "Proved: 11 of 11 headlines, 11 of 11 kills, 2 of 2 witnesses"]

end SoftwareChallengeTests
