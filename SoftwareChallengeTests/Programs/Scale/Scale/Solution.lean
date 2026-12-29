module

public import Scale
public import Scale.Outside
import Std.Data.String.ToNat

public section

open SoftwareChallenge Outside

def main (args : List String) : IO UInt32 := do
  let some (factor :: numbers) := args.mapM String.toNat? | return 2
  IO.println (← scale (.ofNat factor) ⟨numbers.toArray.map .ofNat⟩).data
  return 0

theorem mapM_toString (numbers : List Nat) : (numbers.map toString).mapM String.toNat? = some numbers := by
  induction numbers with
  | nil => rfl
  | cons number numbers ih => simp [List.mapM_cons, ih]

theorem main_scales (factor : Nat) (numbers : List Nat) (before : Shell) :
    kernel.Runs (main (toString factor :: numbers.map toString)) before 0 { before with
      output := before.output ++ (toString (scaled (.ofNat factor) (numbers.toArray.map .ofNat)) ++ "\n").toUTF8 } := by
  have parsed := mapM_toString (factor :: numbers)
  rw [List.map_cons] at parsed
  unfold main
  rw [parsed]
  refine Ends.bind (.call (law := scales) (by known) rfl (.ofNat factor, ⟨numbers.toArray.map .ofNat⟩)
    ⟨.ok ⟨scaled (.ofNat factor) (numbers.toArray.map .ofNat)⟩, before, by simp⟩) (fun _ _ same => ?_) (by simp)
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at same
  rw [same.1, same.2]
  exact (Runs.println _).then Runs.pure
