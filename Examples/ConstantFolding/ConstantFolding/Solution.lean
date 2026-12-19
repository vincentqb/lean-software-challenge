module

public import ConstantFolding
public import ConstantFolding.World

public section

namespace ConstantFolding

private def combine : Expr → Expr → Expr
  | .lit a, .lit b => .lit (a + b)
  | a, b => .add a b

def fold : Expr → Expr
  | .lit n => .lit n
  | .var x => .var x
  | .add a b => combine (fold a) (fold b)

private theorem eval_combine (env : Nat → Nat) (a b : Expr) :
    eval env (combine a b) = eval env a + eval env b := by
  cases a <;> cases b <;> rfl

theorem eval_fold (env : Nat → Nat) (e : Expr) :
    eval env (fold e) = eval env e := by
  induction e <;> simp_all [fold, eval, eval_combine]

theorem fold_eq_lit_of_closed (e : Expr) (h : closed e = true) : ∃ n, fold e = .lit n := by
  induction e with
  | lit n => exact ⟨n, rfl⟩
  | var x => simp [closed] at h
  | add a b ha hb =>
    simp only [closed, Bool.and_eq_true] at h
    obtain ⟨n, hn⟩ := ha h.1
    obtain ⟨m, hm⟩ := hb h.2
    exact ⟨n + m, by simp [fold, hn, hm, combine]⟩

theorem fold_eq_self_of_normal (e : Expr) (h : normal e = true) : fold e = e := by
  induction e with
  | lit n => rfl
  | var x => rfl
  | add a b ha hb =>
    simp only [normal, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨na, nb⟩, mixed⟩ := h
    simp only [fold, ha na, hb nb]
    cases a <;> cases b <;> simp_all [combine, Expr.isLit]

theorem normal_fold (e : Expr) : normal (fold e) = true := by
  induction e with
  | lit n => rfl
  | var x => rfl
  | add a b ha hb =>
    simp only [fold]
    generalize fold a = x at ha
    generalize fold b = y at hb
    cases x <;> cases y <;> simp_all [combine, normal, Expr.isLit]

def evalNative (env : Nat → Nat) : Expr → Nat
  | .lit n => n
  | .var x => env x
  | .add a b => nativeAdd (evalNative env a) (evalNative env b)

theorem evalNative_eq [World] (env : Nat → Nat) (e : Expr) : evalNative env e = eval env e := by
  induction e with
  | lit n => rfl
  | var x => rfl
  | add a b ha hb =>
    simp only [evalNative, eval, ha, hb]
    exact World.addAgrees _ _

@[expose] def output (e : Expr) : String := toString (evalNative (fun _ => 0) (fold e))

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
