module

public import Scale
public import Scale.Outside

public section

open SoftwareChallenge

def main (args : List String) : IO UInt32 := sorry

theorem main_scales : kernel.Keeps printsScaled main := by
  sorry
