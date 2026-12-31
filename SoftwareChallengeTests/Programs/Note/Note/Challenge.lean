module

public import Note
public import Note.Outside

public section

open SoftwareChallenge

def main (args : List String) : IO UInt32 := sorry

theorem main_notes : desk.Always notes main := by
  sorry

theorem answered_is_noted {before after : Shell} {code : UInt32} (allowed : notes.allows [] before code after) :
    ∃ said held, after.output = before.output ++ said ∧
      after.files.getD "notes" .empty = before.files.getD "notes" .empty ++ said ++ held := by
  sorry
