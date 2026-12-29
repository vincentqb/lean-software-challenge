module

public import Drain
public import Drain.Outside

public section

open SoftwareChallenge

def main (args : List String) : IO UInt32 := sorry

theorem main_drains : disk.Keeps drains main := by
  sorry
