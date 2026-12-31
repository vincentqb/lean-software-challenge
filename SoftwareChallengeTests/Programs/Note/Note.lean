module

public import SoftwareChallenge.Shell

@[expose] public section

open SoftwareChallenge

def splits (text : ByteArray) : List (ByteArray × ByteArray) :=
  (List.range (text.size + 1)).map fun place => (text.extract 0 place, text.extract place text.size)

def noted (before : Shell) (kept said input : ByteArray) : Shell :=
  { before with input, output := before.output ++ said
                files := before.files.insert "notes" (before.files.getD "notes" .empty ++ kept) }

@[reducible] def notes : Promise Shell where
  allows _ before code after := code == killed && after == before ||
    (splits before.input).any fun (kept, rest) => (splits kept).any fun (said, held) =>
      after == noted before kept said after.input && (code == killed || held.isEmpty &&
        (code == waiting && !rest.data.contains 10 || code == 0 && rest.isEmpty))
  samples _ := [([], Shell.busy),
    ([], { input := "one\n\ntwo\n".toUTF8, files := .ofList [("notes", "old\n".toUTF8)] })]
  leaves _ _ := ["more input"]
