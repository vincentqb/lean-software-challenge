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
  by_cases folder : names.any (·.contains '/')
  · simp only [folder, ↓reduceIte]
    exact .pure (by simp_all)
  simp only [folder, Bool.false_eq_true, ↓reduceIte]
  match found : names.mapM (before.files[·]?) with
  | some contents =>
    have reads : disk.Runs (readAll names) before contents before :=
      .mono (.call (law := readsAll) (by known) rfl names ⟨.ok contents, before, by simp [found]⟩) fun
        | .ok _, _, fits | .error _, _, fits => by simp_all
    exact Ends.then (Runs.catch (reads.then (Ends.stdout fun _ puts =>
      (puts (.bytes _) before).then ((puts .flush _).then Runs.pure)))) (.pure (by simp_all))
  | none =>
    have fails : disk.Fails (readAll names) before before :=
      .mono (.call (law := readsAll) (by known) rfl names ⟨.error default, before, by simp_all⟩) fun
        | .ok _, _, fits | .error _, _, fits => by simp_all
    exact Ends.then (Fails.catch fails.then fun _ => Runs.pure) (.pure (by simp_all))
