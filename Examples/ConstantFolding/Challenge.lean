module

public import ConstantFolding.Expr
public import ConstantFolding.Native
meta import SoftwareChallenge

public section

/-!
# Constant folding

Folding preserves meaning, leaves no constant subexpression, removes every constant
subexpression of a closed expression, keeps every literal, and is idempotent, and the output is
the true value.
Not claimed: anything about the native adder beyond `addAgrees`.
-/

namespace ConstantFolding

theorem addAgrees_consistent :
    ∃ (nativeAdd : Nat → Nat → Nat), ∀ (a b : Nat), nativeAdd a b = a + b := by
  sorry

def fold : Expr → Expr := sorry

def output (e : Expr) : String := sorry

theorem fold_preserves_meaning (env : Nat → Nat) (e : Expr) :
    eval env (fold e) = eval env e := by
  sorry

theorem fold_closed_literal (e : Expr) (h : closed e = true) : ∃ n, fold e = .lit n := by
  sorry

theorem fold_normalizes (e : Expr) : normal (fold e) = true := by
  sorry

theorem fold_idempotent (e : Expr) : fold (fold e) = fold e := by
  sorry

theorem fold_keeps_literal (n m : Nat) (h : fold (.lit n) = .lit m) : m = n := by
  sorry

theorem output_correct (e : Expr) : output e = toString (eval (fun _ => 0) e) := by
  sorry

theorem fold_preserves_meaning_rejects_constant : kill fold_preserves_meaning (fold := fun _ => Expr.lit 0) := by
  sorry

theorem fold_closed_literal_rejects_identity : kill fold_closed_literal (fold := id) := by
  sorry

theorem fold_normalizes_rejects_identity : kill fold_normalizes (fold := id) := by
  sorry

theorem fold_idempotent_rejects_increment :
    kill fold_idempotent (fold := fun e => Expr.lit (eval (fun _ => 0) e + 1)) := by
  sorry

theorem fold_keeps_literal_rejects_zero : kill fold_keeps_literal (fold := fun _ => Expr.lit 0) := by
  sorry

theorem output_correct_rejects_suffix :
    kill output_correct (output := fun e => toString (eval (fun _ => 0) e) ++ "!") := by
  sorry

theorem fold_keeps_literal_applies : witness fold_keeps_literal := by
  sorry

end ConstantFolding
