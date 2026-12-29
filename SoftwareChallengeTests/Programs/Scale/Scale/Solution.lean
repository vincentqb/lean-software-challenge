module

public import Scale
public import Scale.Outside

public section

open SoftwareChallenge Outside

def main (args : List String) : IO UInt32 := do
  let some (factor :: numbers) := args.mapM String.toNat? | return 2
  IO.println (← scale (.ofNat factor) ⟨numbers.toArray.map .ofNat⟩).data
  (← IO.getStdout).flush
  return 0

theorem main_scales : kernel.Keeps printsScaled main := by
  intro args before
  unfold main
  match read : args.mapM String.toNat? with
  | none | some [] => exact .pure (by simp [read])
  | some (factor :: numbers) =>
    refine Ends.bind (.call (law := scales) (by known) rfl (.ofNat factor, ⟨numbers.toArray.map .ofNat⟩)
      ⟨.ok ⟨scaled (.ofNat factor) (numbers.toArray.map .ofNat)⟩, before, by simp⟩) (fun _ _ same => ?_) (by simp)
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at same
    rw [same.1, same.2]
    exact (Runs.println _).then (Ends.stdout fun _ puts => (puts .flush _).then (.pure (by simp [read])))
