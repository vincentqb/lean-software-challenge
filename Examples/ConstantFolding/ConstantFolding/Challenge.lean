module

public import ConstantFolding
public import ConstantFolding.World
meta import ConstantFolding.World
meta import SoftwareChallenge

public section

namespace ConstantFolding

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

theorem output_correct [World] (e : Expr) : output e = toString (eval (fun _ => 0) e) := by
  sorry

theorem fold_preserves_meaning_rejects_constant : kill fold_preserves_meaning (fold := fun _ => Expr.lit 0) := by
  intro h
  exact absurd (h (fun _ => 0) (.lit 1)) (by decide)

theorem fold_closed_literal_rejects_identity : kill fold_closed_literal (fold := id) := by
  intro h
  obtain ⟨n, hn⟩ := h (.add (.lit 1) (.lit 2)) rfl
  cases hn

theorem fold_normalizes_rejects_identity : kill fold_normalizes (fold := id) := by
  intro h
  exact absurd (h (.add (.lit 1) (.lit 2))) (by decide)

theorem fold_idempotent_rejects_increment :
    kill fold_idempotent (fold := fun e => Expr.lit (eval (fun _ => 0) e + 1)) := by
  intro h
  have := h (.lit 0)
  simp [eval] at this

theorem fold_keeps_literal_rejects_zero : kill fold_keeps_literal (fold := fun _ => Expr.lit 0) := by
  intro h
  exact absurd (h 1 0 rfl) (by decide)

theorem output_correct_rejects_suffix :
    kill output_correct (output := fun e => toString (eval (fun _ => 0) e) ++ "!") := by
  intro _ h
  have := congrArg String.length (h (.lit 0))
  simp at this

theorem fold_keeps_literal_applies : witness fold_keeps_literal := by
  sorry

theorem addAgrees_beyond_64_bits : ∀ a ∈ [2 ^ 70], ∀ b ∈ [2 ^ 70], nativeAdd a b = a + b := by
  native_decide

theorem addAgrees_grid : ∀ a ∈ [0, 1, 2 ^ 64, 2 ^ 70], ∀ b ∈ [7, 2 ^ 63], nativeAdd a b = a + b := by
  native_decide

theorem addAgrees_carry : ∀ a ∈ [2 ^ 63 - 1, 2 ^ 64 - 1], ∀ b ∈ [1], nativeAdd a b = a + b := by
  native_decide

end ConstantFolding
