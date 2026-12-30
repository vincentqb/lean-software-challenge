module

public import SoftwareChallenge.Outside

@[expose] public section

namespace SoftwareChallenge

variable {Seen : Type}

structure Package (Seen : Type) where
  outside : Outside Seen
  promise : Promise Seen
  theorems : List Prop
  main : List String → IO UInt32
  program : String
  replaced : List Lean.Name
  unused : List Lean.Name

structure Run (Seen : Type) where
  args : List String
  before : Seen
  ended : Option (UInt32 × Seen)
  lawBroken : Bool
  panicked : Bool
  disturbed : Bool

namespace Package

structure Accepted (package : Package Seen) : Prop where
  promised : package.outside.Keeps package.promise package.main ∈ package.theorems
  proved : ∀ stated ∈ package.theorems, stated
  plain : package.replaced = []
  linked : package.unused = []
  tested : Outside.Passes package.outside.checks
  tried : Outside.Passes (package.outside.trials package.promise package.program)

structure Trusted (package : Package Seen) (real : Run Seen) : Prop where
  lawsHoldBeyondSamples : package.Accepted → real.lawBroken = false
  programEnds : real.ended ≠ none
  nothingPanics : real.panicked = false
  nothingElseWrites : real.disturbed = false
  noOtherCodeRuns : package.Accepted → real.lawBroken = false → real.ended ≠ none → real.panicked = false →
    real.disturbed = false → ∃ see world, package.outside.Holds see ∧ see world = some real.before ∧
      ∀ code last, run (package.main real.args) world = (.ok code, last) →
        real.ended = (see last).map (code % 256, ·)

end Package

end SoftwareChallenge
