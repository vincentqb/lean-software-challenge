module

public import Join
public import Join.Outside

public section

open SoftwareChallenge Outside

def main (names : List String) : IO UInt32 := do
  if names.any (·.contains '/') then return 2
  try
    let contents ← readAll names
    let output ← IO.getStdout
    output.write (contents.foldl (· ++ ·) .empty)
    output.flush
    return 0
  catch _ => return 1

theorem main_joins : disk.Keeps printsAll main := by
  intro names before
  unfold main
  cases found : names.mapM (before.files[·]?) <;> steps [readsAll] <;> simp_all
