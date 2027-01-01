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
  see : World → Option (Seen × Stop)
  panicked : Bool
  overflowed : Bool
  disturbed : Bool
  poweredOff : Bool
  unread : Bool
  entangled : Bool
  unseen : Bool

structure Package.Accepted (package : Package Seen) : Prop where
  promised : (if package.lasting then package.outside.Always else package.outside.Keeps) package.promise package.main ∈
    package.theorems
  proved : ∀ stated ∈ package.theorems, stated
  plain : package.replaced = []
  linked : package.unused = []
  tested : Outside.Passes package.outside.checks
  tried : Outside.Passes (package.outside.trials package.promise package.lasting package.program)

structure Package.Trusted (package : Package Seen) (real : Run Seen) : Prop where
  lawsHoldForEveryInput : package.Accepted → if package.lasting then package.outside.stoppable.Holds real.see else
    package.outside.Holds fun world => (real.see world).map (·.1)
  programEnds : package.lasting = false → real.ended ≠ none
  nothingPanics : real.panicked = false
  stackAndMemorySuffice : real.overflowed = false
  nothingElseWrites : real.disturbed = false
  powerStaysOn : real.poweredOff = false
  outputIsRead : real.unread = false
  streamsAreNotFilesHere : real.entangled = false
  nothingUnseenChanges : real.unseen = false
  compilerIsRight : package.Accepted → real.panicked = false → real.overflowed = false → real.disturbed = false →
    real.poweredOff = false → real.unread = false → real.entangled = false → real.unseen = false → ∃ world waits kill,
      real.see world = some (real.before, .after waits kill) ∧
      ∀ ended last after stop, run (package.main real.args) world = (ended, last) → real.see last = some (after, stop) →
        if package.lasting then match stop, ended with
          | .now code, _ => real.ended = some (code, package.outside.remains after)
          | .after .., .ok code => real.ended = some (code % 256, after) ∨
            real.ended = some (killed, package.outside.remains after)
          | .after .., .error _ => True
        else real.ended ≠ none → ∀ code, ended = .ok code → real.ended = some (code % 256, after)

end SoftwareChallenge
