module

public import Drain
public import Drain.Outside
import Std.Data.ExtTreeMap.Lemmas

public section

open SoftwareChallenge Outside

def main : List String → IO UInt32
  | [name] =>
    try
      let content ← IO.FS.readBinFile name
      (← IO.getStdout).write content
      emptyFile name
      return 0
    catch _ =>
      IO.eprintln (refusal name)
      return 1
  | _ => return 2

theorem main_drains (name : String) (content : ByteArray) (before : Shell)
    (found : before.files[name]? = some content) :
    disk.Runs (main [name]) before 0
      { before with output := before.output ++ content, files := before.files.insert name .empty } := by
  have clears (output : ByteArray) : disk.Runs (emptyFile name) { before with output } ()
      { before with output, files := before.files.insert name .empty } :=
    .mono (.call (law := empties) (by known) rfl name
      ⟨.ok (), _, by simp [found, ← Std.ExtTreeMap.isSome_getElem?_eq_contains]; rfl⟩) fun
      | .ok (), _, fits => by simp_all
  exact Runs.then (Runs.catch (Runs.then (Runs.readBinFile found) (Ends.stdout fun _ puts =>
    (puts (.bytes content) before).then ((clears _).then Runs.pure)))) Runs.pure

theorem main_refuses (name : String) (before : Shell) (missing : before.files[name]? = none)
    (plain : name.contains '/' = false) :
    disk.Runs (main [name]) before 1 { before with errors := before.errors ++ (refusal name ++ "\n").toUTF8 } :=
  Runs.then (Fails.catch (Fails.then (Fails.readBinFile missing plain))
    fun _ => (Runs.eprintln _).then Runs.pure) Runs.pure
