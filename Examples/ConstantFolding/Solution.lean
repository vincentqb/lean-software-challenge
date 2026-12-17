module

public import Solution.Output

public section

namespace ConstantFolding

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

theorem output_correct [World] (e : Expr) : output e = toString (eval (fun _ => 0) e) := by
  simp only [output, evalNative_eq, fold_preserves_meaning]

theorem fold_keeps_literal_applies : ∃ n m, fold (.lit n) = .lit m :=
  ⟨0, 0, fold_eq_self_of_normal _ rfl⟩

end ConstantFolding
