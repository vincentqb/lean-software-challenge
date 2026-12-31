module

public import SoftwareChallenge.Outside

@[expose] public section

namespace SoftwareChallenge

variable {Seen : Type}

structure Package (Seen : Type) where
  outside : Outside Seen
  promise : Promise Seen
  lasting : Bool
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

structure Package.Accepted (package : Package Seen) : Prop where
  promised : (if package.lasting then package.outside.Always else package.outside.Keeps) package.promise package.main ∈
    package.theorems
  proved : ∀ stated ∈ package.theorems, stated
  plain : package.replaced = []
  linked : package.unused = []
  tested : Outside.Passes package.outside.checks
  tried : Outside.Passes (package.outside.trials package.promise package.lasting package.program)

structure Package.Trusted (package : Package Seen) (real : Run Seen) : Prop where
  lawsHoldBeyondTests : package.Accepted → real.lawBroken = false
  programEnds : package.lasting = false → real.ended ≠ none
  nothingPanics : real.panicked = false
  nothingElseWrites : real.disturbed = false
  noOtherCodeRuns : package.Accepted → real.lawBroken = false → real.panicked = false → real.disturbed = false →
    if package.lasting
      then ∃ see world waits kill, package.outside.stoppable.Holds see ∧
        see world = some (real.before, .after waits kill) ∧
        ∀ ended last after stop, run (package.main real.args) world = (ended, last) → see last = some (after, stop) →
          match stop, ended with
          | .now code, _ => real.ended = some (code, package.outside.remains after)
          | .after .., .ok code => real.ended = some (code % 256, after) ∨
            real.ended = some (killed, package.outside.remains after)
          | .after .., .error _ => True
      else real.ended ≠ none → ∃ see world, package.outside.Holds see ∧ see world = some real.before ∧
        ∀ code last, run (package.main real.args) world = (.ok code, last) →
          real.ended = (see last).map (code % 256, ·)

end SoftwareChallenge
