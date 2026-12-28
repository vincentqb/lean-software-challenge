module

public import Keep
public import Keep.Outside
meta import SoftwareChallenge

public section

open SoftwareChallenge Outside

def main (args : List String) : IO UInt32 := sorry

theorem main_keeps (name : String) (before : Desk) (plain : isPlain name) (named : name ≠ "")
    (closed : before.own = {}) :
    healthy.Runs (main [name]) before 0 ((before.leaving .empty).add name before.input) := by
  sorry

theorem main_owns_up (name : String) (before : Desk) (plain : isPlain name) (closed : before.own = {}) :
    faulty.Ends (main [name]) before fun result after =>
      result = .ok 0 ∧ after = (before.leaving .empty).add name before.input ∨
      result = .ok 1 ∧ (after = before.saying (refusal name) ∨
        ∃ kept lost left, kept ++ lost ++ left = before.input ∧
          after = ((before.leaving left).add name kept).saying (refusal name)) := by
  sorry

theorem main_keeps_rejects_refusal : kill main_keeps (main := fun _ => pure 1) := by
  intro possible right
  have runs := right "name" Shell.busy (by simp [isPlain]; decide) (by decide) rfl
  exact absurd (Runs.pure.meets runs possible (by known)).1 (by simp)

theorem main_owns_up_rejects_silence : kill main_owns_up (main := fun _ => pure 0) := by
  intro possible right
  have ends := Runs.pure.meets (right "name" Shell.busy (by simp [isPlain]; decide) rfl) possible (by known)
  exact absurd (congrArg (·.input.size) (ends.resolve_right (by simp)).2) (by decide)
