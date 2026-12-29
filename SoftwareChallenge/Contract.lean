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

structure Assumed (package : Package Seen) (see : World → Seen) : Prop where
  lawsHoldBeyondSamples : package.Accepted → package.outside.Holds see
  programEnds : ∀ args world, package.ends args world ≠ none
  nothingPanics : ∀ args world ended, package.ends args world = some ended → ended.panicked = false
  nothingElseWrites : ∀ args world ended, package.ends args world = some ended → ended.disturbed = false
  noOtherCodeRuns : package.Accepted → ∀ args world ended code after,
    package.ends args world = some ended → ended.panicked = false → ended.disturbed = false →
      run (package.main args) world = (.ok code, after) → ended.code = code % 256 ∧ ended.after = after

end Package

end SoftwareChallenge
