module

public import Drain
public import Drain.Outside
meta import SoftwareChallenge

public section

open SoftwareChallenge Outside

def main (args : List String) : IO UInt32 := sorry

theorem main_drains (name : String) (content : ByteArray) (before : Shell)
    (found : before.files[name]? = some content) :
    disk.Runs (main [name]) before 0
      { before with output := before.output ++ content, files := before.files.insert name .empty } := by
  sorry

theorem main_refuses (name : String) (before : Shell) (missing : before.files[name]? = none)
    (plain : name.contains '/' = false) :
    disk.Runs (main [name]) before 1 { before with errors := before.errors ++ (refusal name ++ "\n").toUTF8 } := by
  sorry

theorem main_drains_rejects_silence : kill main_drains (main := fun _ => pure 0) := by
  intro possible right
  have silent := (Runs.pure.meets (right "name" "content".toUTF8 Shell.busy (by decide)) possible (by known)).2
  exact absurd (congrArg (·.output.size) silent) (by decide)

theorem main_refuses_rejects_silence : kill main_refuses (main := fun _ => pure 1) := by
  intro possible right
  have silent := (Runs.pure.meets (right "name" {} (by decide) (by simp)) possible (by known)).2
  exact absurd (congrArg (·.errors.size) silent) (by decide)
