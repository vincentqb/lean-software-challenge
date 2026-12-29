module

public import Keep
public import Keep.Outside

public section

open SoftwareChallenge

def main (args : List String) : IO UInt32 := sorry

theorem main_keeps : healthy.Keeps keeps main := by
  sorry

theorem main_owns_up : faulty.Keeps ownsUp main := by
  sorry
