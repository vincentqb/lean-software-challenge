import SoftwareChallengeTests.Suite

def main (args : List String) : IO UInt32 := do
  SoftwareChallengeTests.run (← IO.currentDir) args
