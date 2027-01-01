module

public import Coverage
public import Coverage.Outside
import Coverage.Solution.Helpers

public section

open SoftwareChallenge Outside

universe u

def greet (n : Nat) : IO Unit := IO.println (double n)

def main (_ : List String) : IO UInt32 := do
  let counter ← openCounter
  let same ← take counter (← add counter (must! limit).toUInt32)
  greet 21
  (← IO.getStdout).flush
  return same - (must! limit).toUInt32 + (next 0 - next 0) * Helpers.compared

theorem greet_prints (n : Nat) (before : Shell) : shell.Runs (greet n) before ()
    { before with output := before.output ++ (toString (double n) ++ "\n").toUTF8 } := by
  unfold greet
  steps
  exact ⟨rfl, rfl⟩

theorem main_runs (args : List String) (before : Shell) : device.Runs (main args) before 0 (answered before) := by
  unfold main greet
  steps [counts add (· + 7), counts take (· - 7)] <;> simp_all [answered]

theorem main_answers : device.Keeps answers main :=
  fun args before => .mono (main_runs args before) fun _ _ ⟨same, seen⟩ => by simp [same, seen]

instance decided (before : Shell) (code : UInt32) (after : Shell) : Decidable (Answered before code after) :=
  inferInstanceAs (Decidable (_ = true))

theorem main_answers_so : device.Keeps answersSo main :=
  fun args before => .mono (main_answers args before) fun | .ok _, _, fits => decide_eq_true fits

theorem main_quiet : Quiet main where
  keeps before := .mono (main_runs [] before) fun _ _ ⟨_, seen⟩ => by rw [seen]; rfl

theorem next_zero : next 0 = 1 := by
  decide

theorem double_even (n : Nat) : double n % 2 = 0 := by
  unfold double
  omega

def half (n : Nat) : Nat := n / 2

def rest (n : Nat) : Nat := n - n / 2

theorem half_rest (n : Nat) : half n + rest n = n ∧ half n ≤ rest n := by
  unfold half rest
  omega

def twice {α : Type u} (xs : List α) : List α := xs ++ xs

def few : Nat := 2

theorem twice_length {α : Type u} (xs : List α) : (twice xs).length = few * xs.length := by
  simp only [twice, few, List.length_append]
  omega

theorem twice_starts (xs : List Nat) : match xs with
    | [] => twice xs = []
    | x :: _ => (twice xs).head? = some x := by
  cases xs <;> simp [twice]

def labelOf (_ : Token) : String := "token"

theorem labelOf_plain (token : Token) : labelOf token = "token" := by
  rfl

@[expose] def allowed (name : String) : Prop := name.contains '/' = false

theorem allowed_plain (name : String) (plain : name.contains '/' = false) : allowed name :=
  plain
