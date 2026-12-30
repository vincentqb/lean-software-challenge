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
  unfold main
  steps [empties] <;> simp_all
