module

public import Join
public import Join.Outside

public section

open SoftwareChallenge

def main (args : List String) : IO UInt32 := sorry

theorem main_joins : disk.Keeps printsAll main := by
  sorry
