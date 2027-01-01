module

public import Coverage
import Lean.Data.Name
import Std.Data.ByteSlice

public section

namespace Helpers

inductive Tree where
  | leaf
  | node (children : List Tree)
  deriving Repr, BEq

inductive Color where
  | red | green | blue
  deriving Repr, DecidableEq, Ord, Hashable

inductive Sum where
  | value (n : Nat)
  | both (a b : Sum)
with
  @[computed_field] total : Sum → Nat
    | .value n => n
    | .both a b => a.total + b.total

def halved (n : Nat) : Nat := if h : n ≤ 1 then n else halved (n / 2)

partial def looping (n : Nat) : Nat := if n > 100 then n else looping (n * 2 + 1)

def everything (n : Nat) : Nat :=
  (toString (repr (Tree.node []))).length + (if Tree.leaf == Tree.node [] then 1 else 0) + (hash Color.red).toNat +
    (if compare Color.red Color.blue == .lt then 1 else 0) + (Sum.both (.value n) (.value 1)).total +
    slow n + halved n + looping n

def compared : UInt32 :=
  if Lean.Name.quickCmp `one `other == .lt || "one".toUTF8.toByteSlice == "other".toUTF8.toByteSlice then 1 else 0

def ordered (xs : Array Nat) : Prop := ∀ i, i + 1 < xs.size → xs[i]! ≤ xs[i + 1]!

theorem ordered_empty : ordered #[] := by
  intro _ inside
  simp at inside

theorem ended (action : IO Unit) (world : ST.Internal.Void IO.RealWorld) :
    (match action world with | .ok _ _ => 1 | _ => 1) = 1 := by
  split <;> rfl

@[expose, simp] def five : Nat := 5

@[simp ↓ high] theorem range_five : (List.range 5).length = five := by simp

end Helpers
