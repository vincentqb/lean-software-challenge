module

public import SoftwareChallenge.Shell

@[expose] public section

open SoftwareChallenge

def adding (before : Shell) (text : ByteArray) : Shell :=
  { before with files := before.files.insert "notes" (before.files.getD "notes" .empty ++ text) }

def noted (before : Shell) (kept said : ByteArray) : Shell :=
  { adding before kept with input := .empty, output := before.output ++ said }

@[reducible] def notes : Promise Shell where
  allows _ before code after := code == killed && after == { before with input := .empty } ||
    if before.folders.contains "notes" then code == 1 && after == before else
      Shell.anySplit before.input fun kept rest => Shell.anySplit kept fun said held =>
        after == noted before kept said && (code == killed || held.isEmpty &&
          (code == waiting && !rest.data.contains 10 || code == 0 && rest.isEmpty))
  samples _ := [([], Shell.busy),
    ([], { input := "one\n\ntwo\n".toUTF8, files := .ofList [("notes", "old\n".toUTF8)] }),
    ([], { folders := .ofList ["notes"] })]
  fails _ before code after := code == 1 && Shell.anySplit after.output fun old said => old == before.output &&
    Shell.anySplit (after.files.getD "notes" .empty) fun held _ => held == before.files.getD "notes" .empty ++ said
