module

import all SoftwareChallenge.Solution
public import SoftwareChallenge.Outside
import all SoftwareChallenge.Outside
import SoftwareChallenge.Shell
import all Init.System.IO
import all Init.System.ST
import all Init.ShareCommon

namespace SoftwareChallengeTests

open SoftwareChallenge Outside

theorem holding_law_passes {Seen : Type} {outside : Outside Seen} {see : World → Option Seen} {law : Law Seen}
    {sample : law.Input × Seen} (holds : law.Holds see) (same : ∀ seen, outside.same.beq seen seen)
    (sets : ∀ seen world, ∃ after, run (outside.set seen) world = (.ok (), after) ∧ see after = some seen)
    (looks : ∀ seen world, see world = some seen → (run outside.look world).1 = .ok seen)
    (possible : ∃ result after, law.allows sample.1 sample.2 result after)
    (tells : ∀ result after, law.allows sample.1 sample.2 result after →
      ∃ other ∈ outside.near after, law.allows sample.1 sample.2 result other.2 = false)
    (world : World) : (run (outside.agrees law sample) world).1 = .ok () := by
  obtain ⟨act, called, call, _, acts⟩ := holds world
  have judged (world : World) : (run (outside.judge law sample act sample.1) world).1 = .ok () := by
    obtain ⟨ready, set, seen⟩ := sets sample.2 world
    obtain ⟨_, start, opens, still, _⟩ := holds ready
    obtain ⟨after, sees, fits⟩ := acts sample.1 sample.2 possible start (still.trans seen)
    simp [judge, passed, set, opens, run_toBaseIO, looks _ _ sees, fits, tells _ _ fits, run_pure, -bind_pure_comp]
  obtain ⟨ready, set, seen⟩ := sets sample.2 called
  obtain ⟨_, _, opens, shut, _⟩ := holds ready
  simp [agrees, makes, Runtime.deepCopy, ShareCommon.shareCommon', passed, call, set, opens,
    looks _ _ (shut.trans seen), same, judged, run_pure, -bind_pure_comp]

section

variable (full : World → Bool)

def save : IO Unit := fun world => if full world then .error (.userError "full") world else .ok () world

@[reducible] def saves : Law Unit where
  Input := Unit
  call := return fun () => save full
  allows _ _ result _ := result matches .ok ()
  samples _ := []

@[reducible] def device : Outside Unit where
  set _ := return
  look := return
  near _ := []
  laws := [saves full]

def ends : Promise Unit where
  allows _ _ code _ := code == 0
  samples _ := []

def saveOnce (_ : List String) : IO UInt32 := do
  save full
  return 0

@[reducible] def saver : Package Unit where
  outside := device full
  promise := ends
  theorems := [(device full).Keeps ends (saveOnce full)]
  main := saveOnce full
  program := ""
  replaced := []
  unused := []

theorem saver_accepted : (saver full).Accepted where
  promised := .head _
  proved := List.forall_mem_singleton.mpr fun _ _ =>
    .bind (.call (saves full) () (absurd ⟨(), (), rfl⟩) fun _ _ _ => .pure rfl)
  plain := rfl
  linked := rfl
  tested := by simp [Outside.Passes, Outside.checks]
  tried := by simp [Outside.Passes, Outside.trials, ends]

theorem a_full_disk_leaves_the_other_runs (world : World) (well : ¬full world) :
    (saver full).Trusted { args := [], before := (), ended := some (0, ()), lawBroken := false, panicked := false
                           disturbed := false } where
  lawsHoldBeyondSamples _ := rfl
  programEnds := by simp
  nothingPanics := rfl
  nothingElseWrites := rfl
  noOtherCodeRuns _ _ _ _ _ := by
    refine ⟨fun world => if full world then none else some (), world, List.forall_mem_singleton.mpr fun start =>
      ⟨_, start, rfl, rfl, fun _ _ _ world seen => ⟨(), by simp_all [save, run]⟩⟩, by simp [well], fun _ _ ends => ?_⟩
    have saves : run (save full) world = (.ok (), world) := by simp [save, run, well]
    simp only [saveOnce, run_bind, saves, run_pure] at ends
    cases ends
    simp [well]

end

def printed (lines : List String) (seen : Shell) : Shell :=
  { seen with output := lines.foldl (fun all line => all ++ line.toUTF8) seen.output }

theorem a_loop_prints_each_line (lines : List String) (before : Shell) :
    shell.Runs (do for line in lines do IO.print line) before () (printed lines before) := by
  steps [Ends.forIn fun left _ seen => printed left seen = printed lines before]
  case step same => exact same
  case stops same => exact ⟨rfl, same⟩

opaque tick : IO Unit

opaque blend (one two three : Nat) : IO Nat

@[reducible] def ticks : Law Shell where
  call := return fun (_ : Unit) => tick
  allows
    | (), before, .ok (), after => after == before
    | _, _, .error _, _ => false
  samples _ := []

@[reducible] def blends : Law Shell where
  Input := Nat × Nat × Nat
  Output := Nat
  call := return fun (one, two, three) => blend one two three
  allows
    | (one, two, three), before, .ok blended, after => blended == one + two + three && after == before
    | _, _, .error _, _ => false
  samples _ := []

theorem steps_knows_each_action (before : Shell) : (shellAnd [ticks, blends]).Runs (do
      let input ← IO.getStdin
      let text := (← input.read 3) ++ (← input.readBinToEnd)
      tick
      discard <| blend 1 2 3
      (← IO.getStderr).putStr "read "
      IO.eprint "all "
      IO.eprintln "of"
      let output ← IO.getStdout
      output.write text
      output.flush
      IO.println "it") before ()
    { before with input := .empty, output := before.output ++ before.input ++ "it\n".toUTF8
                  errors := before.errors ++ "read ".toUTF8 ++ "all ".toUTF8 ++ "of\n".toUTF8 } := by
  steps [ticks, blends] <;> simp_all [ByteArray.append_assoc]

theorem readBinFile_promises_nothing_of_a_path (before after : Shell) (result : Except IO.Error ByteArray)
    (missing : before.files["folder/name"]? = none) :
    Shell.readBinFile.allows "folder/name" before result after = false := by
  cases result <;> simp [missing]

end SoftwareChallengeTests
