module

public import Coverage
public import Coverage.Outside

public section

open SoftwareChallenge

universe u

def greet (n : Nat) : IO Unit := sorry

def main (args : List String) : IO UInt32 := sorry

theorem greet_prints (n : Nat) (before : Shell) : shell.Runs (greet n) before ()
    { before with output := before.output ++ (toString (double n) ++ "\n").toUTF8 } := by
  sorry

theorem main_answers : device.Keeps answers main := by
  sorry

instance decided (before : Shell) (code : UInt32) (after : Shell) : Decidable (Answered before code after) := sorry

theorem main_answers_so : device.Keeps answersSo main := by
  sorry

theorem main_quiet : Quiet main := by
  sorry

theorem next_zero : next 0 = 1 := by
  sorry

theorem double_even (n : Nat) : double n % 2 = 0 := by
  sorry

def half (n : Nat) : Nat := sorry

def rest (n : Nat) : Nat := sorry

theorem half_rest (n : Nat) : half n + rest n = n ∧ half n ≤ rest n := by
  sorry

def twice {α : Type u} (xs : List α) : List α := sorry

def few : Nat := 2

theorem twice_length {α : Type u} (xs : List α) : (twice xs).length = few * xs.length := by
  sorry

theorem twice_starts (xs : List Nat) : match xs with
    | [] => twice xs = []
    | x :: _ => (twice xs).head? = some x := by
  sorry

def labelOf (token : Token) : String := sorry

theorem labelOf_plain (token : Token) : labelOf token = "token" := by
  sorry

def allowed (name : String) : Prop := sorry

theorem allowed_plain (name : String) (plain : name.contains '/' = false) : allowed name := by
  sorry
