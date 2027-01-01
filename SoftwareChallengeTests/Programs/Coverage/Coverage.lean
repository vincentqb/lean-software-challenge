module

public import SoftwareChallenge.Shell

@[expose] public section

open SoftwareChallenge

def must! (n : Nat) : Nat := n

def halts (n : Nat) : Option Nat := if n ≤ 1 then some n else halts (if n % 2 = 0 then n / 2 else 3 * n + 1)
partial_fixpoint

def slow : Nat → Nat
  | 0 => 0
  | n + 1 => slow n + 1

def fast (n : Nat) : Nat := n

@[csimp] theorem slow_eq_fast : @slow = @fast := by
  funext n
  induction n with
  | zero => rfl
  | succ n ih => simp [slow, ih, fast]

def double (n : Nat) : Nat := n + n

def answered (before : Shell) : Shell :=
  { before with output := before.output ++ (toString (double 21) ++ "\n").toUTF8 }

@[reducible] def answers : Promise Shell where
  allows _ before code after := code == 0 && after == answered before
  fails _ _ code _ := code == 1
  samples _ := [([], {})]

def Answered (before : Shell) (code : UInt32) (after : Shell) : Prop := answers.allows [] before code after

def answersSo [∀ before code after, Decidable (Answered before code after)] : Promise Shell where
  allows _ before code after := decide (Answered before code after)
  fails := answers.fails
  samples _ := [([], Shell.busy)]
