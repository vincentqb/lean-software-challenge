module

public import Note

@[expose] public section

open SoftwareChallenge

@[extern "note_hear"] opaque hear : IO ByteArray

@[extern "note_append"] opaque append (text : @& ByteArray) : IO Unit

def lineEnd (text : ByteArray) : Nat := (text.data.idxOf? 10).elim text.size (· + 1)

@[reducible] def hears : Law Shell where
  call := return fun () => hear
  allows
    | (), before, .ok line, after => line == before.input.extract 0 (lineEnd before.input) &&
      after == { before with input := before.input.extract (lineEnd before.input) before.input.size }
    | _, _, .error _, _ => false
  samples _ := [((), {}), ((), Shell.busy), ((), { input := "one\n\ntwo\n".toUTF8 })]
  waits _ before := !before.input.data.contains 10
  cuts := some fun _ _ _ => false

@[reducible] def appends : Law Shell where
  call := return fun text => append text
  allows
    | text, before, .ok (), after => !before.folders.contains "notes" && after == adding before text
    | _, before, .error _, after => before.folders.contains "notes" && after == before
  samples _ := [("\nmore".toUTF8, { files := .ofList [("notes", "old".toUTF8)] }), (⟨#[0, 255]⟩, Shell.busy),
    ("more".toUTF8, { folders := .ofList ["notes"] })]
  waits _ _ := false
  cuts := some fun text before after =>
    !before.folders.contains "notes" && Shell.anySplit text fun start _ => after == adding before start

@[reducible] def desk : Outside Shell := shellAnd [hears, appends]
