module

public import SoftwareChallenge.Shell

@[expose] public section

open SoftwareChallenge

@[extern "note_hear"] opaque hear : IO ByteArray

@[extern "note_append"] opaque append (name : @& String) (text : @& ByteArray) : IO Unit

def lineEnd (text : ByteArray) : Nat := (text.data.idxOf? 10).elim text.size (· + 1)

@[reducible] def hears : Law Shell where
  call := return fun () => hear
  allows
    | (), before, .ok line, after => line == before.input.extract 0 (lineEnd before.input) &&
      after == { before with input := before.input.extract (lineEnd before.input) before.input.size }
    | _, _, .error _, _ => false
  samples _ := [((), {}), ((), Shell.busy), ((), { input := "one\n\ntwo\n".toUTF8 })]
  waits _ before := !before.input.data.contains 10
  cuts _ _ _ := false

@[reducible] def appends : Law Shell where
  call := return fun (name, text) => append name text
  allows
    | (name, text), before, .ok (), after =>
      after == { before with files := before.files.insert name (before.files.getD name .empty ++ text) }
    | _, _, .error _, _ => false
  samples _ := [(("name", "\nmore".toUTF8), Shell.busy), (("new", ⟨#[0, 255]⟩), Shell.busy)]
  waits _ _ := false
  cuts
    | (name, text), before, after => Shell.anySplit text fun start _ =>
      after == { before with files := before.files.insert name (before.files.getD name .empty ++ start) }

@[reducible] def desk : Outside Shell := shellAnd [hears, appends]
