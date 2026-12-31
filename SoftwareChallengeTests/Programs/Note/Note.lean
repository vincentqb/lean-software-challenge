module

public import SoftwareChallenge.Shell

@[expose] public section

open SoftwareChallenge

def noted (before : Shell) (kept said : ByteArray) : Shell :=
  { before with input := .empty, output := before.output ++ said
                files := before.files.insert "notes" (before.files.getD "notes" .empty ++ kept) }

@[reducible] def notes : Promise Shell where
  allows _ before code after := code == killed && after == { before with input := .empty } ||
    Shell.anySplit before.input fun kept rest => Shell.anySplit kept fun said held =>
      after == noted before kept said && (code == killed || held.isEmpty &&
        (code == waiting && !rest.data.contains 10 || code == 0 && rest.isEmpty))
  samples _ := [([], Shell.busy),
    ([], { input := "one\n\ntwo\n".toUTF8, files := .ofList [("notes", "old\n".toUTF8)] })]
