module

public import Scale
public import Scale.Outside
meta import SoftwareChallenge

public section

open SoftwareChallenge Outside

def main (args : List String) : IO UInt32 := sorry

theorem main_scales (factor : Nat) (numbers : List Nat) (before : Shell) :
    kernel.Runs (main (toString factor :: numbers.map toString)) before 0 { before with
      output := before.output ++ (toString (scaled (.ofNat factor) (numbers.toArray.map .ofNat)) ++ "\n").toUTF8 } := by
  sorry

theorem main_scales_rejects_silence : kill main_scales (main := fun _ => pure 0) := by
  intro possible right
  have silent := (Runs.pure.meets (right 0 [] {}) possible (by known)).2
  have size := congrArg (·.output.size) silent
  simp [show "\n".utf8ByteSize = 1 from rfl] at size
