module

public import ConstantFolding.Output
meta import SoftwareChallenge

public section

namespace ConstantFolding

theorem addAgrees_consistent :
    ∃ (nativeAdd : Nat → Nat → Nat), ∀ (a b : Nat), nativeAdd a b = a + b :=
  ⟨fun a b => a + b, fun _ _ => rfl⟩

theorem fold_preserves_meaning (env : Nat → Nat) (e : Expr) :
    eval env (fold e) = eval env e :=
  eval_fold env e

theorem fold_closed_literal (e : Expr) (h : closed e = true) : ∃ n, fold e = .lit n :=
  fold_eq_lit_of_closed e h

theorem fold_normalizes (e : Expr) : normal (fold e) = true :=
  normal_fold e

theorem fold_idempotent (e : Expr) : fold (fold e) = fold e :=
  fold_eq_self_of_normal (fold e) (normal_fold e)

theorem fold_keeps_literal (n m : Nat) (h : fold (.lit n) = .lit m) : m = n := by
  rw [fold_eq_self_of_normal (Expr.lit n) rfl] at h
  injection h with h
  exact h.symm

theorem output_correct (e : Expr) : output e = toString (eval (fun _ => 0) e) := by
  simp only [output, evalNative_eq, fold_preserves_meaning]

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
  intro h
  have := congrArg String.length (h (.lit 0))
  simp at this

theorem fold_keeps_literal_applies : witness fold_keeps_literal :=
  ⟨0, 0, fold_eq_self_of_normal _ rfl⟩

end ConstantFolding
