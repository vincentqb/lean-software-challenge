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
  steps [scales] <;> simp_all
