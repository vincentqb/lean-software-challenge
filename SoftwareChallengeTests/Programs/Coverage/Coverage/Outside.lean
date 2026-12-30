module

public import Coverage
public import Succ

@[expose] public section

open SoftwareChallenge

@[reducible] def nexts : Law Shell where
  call := return fun n => return next n
  allows
    | n, before, .ok m, after => m == n + 1 && after == before
    | _, _, .error _, _ => false
  samples _ := []

@[reducible] def follows : Law Shell := { nexts with samples _ := [(0, {}), (4294967295, Shell.busy)] }

@[extern "coverage_open"] opaque openCounter : IO UInt32

@[extern "coverage_add"] opaque add (counter n : UInt32) : BaseIO UInt32

@[extern "coverage_take"] opaque take (counter n : UInt32) : BaseIO UInt32

@[reducible] def counts (step : UInt32 → UInt32 → BaseIO UInt32) (right : UInt32 → UInt32) : Law Shell where
  call := do
    let counter ← openCounter
    return fun n => step counter n
  allows
    | (n : UInt32), before, .ok m, after => m == right n && after == before
    | _, _, .error _, _ => false
  samples _ := [(5, {})]

@[extern "coverage_ready"] opaque ready : IO Unit

@[extern "coverage_ready"] opaque unused : IO Unit

@[reducible] def device : Outside Shell := shellAnd [follows, counts add (· + 7), counts take (· - 7)] (fun _ => ready)

structure Quiet (program : List String → IO UInt32) : Prop where
  keeps : ∀ before, device.Ends (program []) before fun _ after => after.errors = before.errors

opaque TokenPointed : NonemptyType

def Token : Type := TokenPointed.type
