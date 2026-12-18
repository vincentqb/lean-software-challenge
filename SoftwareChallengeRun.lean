import SoftwareChallenge.Steps

def main (args : List String) : IO UInt32 := do
  Lean.initSearchPath (← Lean.findSysroot)
  SoftwareChallenge.runStep args
