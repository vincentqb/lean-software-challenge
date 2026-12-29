module

public import SoftwareChallenge.Outside

@[expose] public section

namespace SoftwareChallenge

variable {Seen : Type}

structure Ended where
  code : UInt32
  after : World
  panicked : Bool
  disturbed : Bool

structure Package (Seen : Type) where
  outside : Outside Seen
  promise : Promise Seen
  theorems : List Prop
  main : List String → IO UInt32
  replaced : List Lean.Name
  program : String
  ends : List String → World → Option Ended

namespace Package

structure Accepted (package : Package Seen) : Prop where
  promised : package.outside.Keeps package.promise package.main ∈ package.theorems
  proved : ∀ stated ∈ package.theorems, stated
  plain : package.replaced = []
  tested : Outside.Passes package.outside.checks
  tried : Outside.Passes (package.outside.trials package.promise package.program)

structure Trusted (package : Package Seen) (see : World → Option Seen) (args : List String) (world : World)
    (ended : Ended) : Prop where
  lawsHoldBeyondSamples : package.Accepted → package.outside.Holds see
  programEnds : package.ends args world = some ended
  nothingPanics : ended.panicked = false
  nothingElseWrites : ended.disturbed = false
  noOtherCodeRuns : package.Accepted → package.ends args world = some ended → ended.panicked = false →
    ended.disturbed = false → ∀ code after, run (package.main args) world = (.ok code, after) →
      ended.code = code % 256 ∧ ended.after = after

end Package

end SoftwareChallenge
