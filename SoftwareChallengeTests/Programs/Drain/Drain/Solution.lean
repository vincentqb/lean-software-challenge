module

public import Drain
public import Drain.Outside
import Std.Data.ExtTreeMap.Lemmas

public section

open SoftwareChallenge Outside

def main : List String → IO UInt32
  | [name] => do
    if name.contains '/' then return 2
    try
      let content ← IO.FS.readBinFile name
      let output ← IO.getStdout
      output.write content
      output.flush
      emptyFile name
      return 0
    catch _ =>
      IO.eprintln (refusal name)
      return 1
  | _ => return 2

theorem main_drains : disk.Keeps drains main := by
  intro args before
  match args with
  | [] | _ :: _ :: _ => exact .pure (by simp)
  | [name] =>
    unfold main
    by_cases folder : name.contains '/'
    · simp only [folder, ↓reduceIte]
      exact .pure (by simp_all)
    simp only [folder, Bool.false_eq_true, ↓reduceIte]
    match found : before.files[name]? with
    | some content =>
      have clears (output : ByteArray) : disk.Runs (emptyFile name) { before with output } ()
          { before with output, files := before.files.insert name .empty } :=
        .mono (.call (law := empties) (by known) rfl name
          ⟨.ok (), _, by simp [found, ← Std.ExtTreeMap.isSome_getElem?_eq_contains]; rfl⟩) fun
          | .ok (), _, fits => by simp_all
      exact Ends.then (Runs.catch (Ends.then (Runs.readBinFile found) (Ends.stdout fun _ puts =>
        (puts (.bytes content) before).then ((puts .flush _).then ((clears _).then Runs.pure))))) (.pure (by simp_all))
    | none =>
      exact Ends.then (Fails.catch (Fails.then (Fails.readBinFile found (by simpa using folder)))
        fun _ => (Runs.eprintln _).then Runs.pure) (.pure (by simp_all [toString]))
