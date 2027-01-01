module

import all SoftwareChallenge.Solution
import all SoftwareChallenge.Outside
import SoftwareChallenge.Shell
import all Init.System.IO
import all Init.System.ST
import all Init.ShareCommon

namespace SoftwareChallengeTests

open SoftwareChallenge Outside

theorem holding_law_passes {Seen : Type} {outside : Outside Seen} {see : World → Option Seen} {law : Law Seen}
    {sample : law.Input × Seen} (ours : ∀ world, OfThisRun world) (holds : law.Holds see)
    (same : ∀ seen, outside.same.beq seen seen)
    (sets : ∀ seen world, ∃ after, run (outside.set seen) world = (.ok (), after) ∧ see after = some seen)
    (looks : ∀ seen world, see world = some seen → (run outside.look world).1 = .ok seen)
    (possible : ∃ result after, law.allows sample.1 sample.2 result after)
    (tells : ∀ result after, law.allows sample.1 sample.2 result after →
      ∃ other ∈ outside.near after, law.allows sample.1 sample.2 result other.2 = false)
    (world : World) : (run (outside.agrees law sample) world).1 = .ok () := by
  obtain ⟨act, called, call, _, acts⟩ := holds world (ours world)
  have judged (world : World) : ∃ result after, (run (outside.judge law sample act sample.1) world).1 =
      .ok (result, after) ∧ law.allows sample.1 sample.2 result after := by
    obtain ⟨ready, set, seen⟩ := sets sample.2 world
    obtain ⟨_, start, opens, still, _⟩ := holds ready (ours ready)
    obtain ⟨after, sees, fits⟩ := acts sample.1 sample.2 possible start (still.trans seen)
    refine ⟨_, after, ?_, fits⟩
    simp [judge, passed, set, opens, run_toBaseIO, looks _ _ sees, fits, tells _ _ fits, run_pure, -bind_pure_comp]
  obtain ⟨ready, set, seen⟩ := sets sample.2 called
  obtain ⟨_, _, opens, shut, _⟩ := holds ready (ours ready)
  simp [agrees, makes, Runtime.deepCopy, ShareCommon.shareCommon', passed, call, set, opens, discard, map_const,
    map_eq_pure_bind, looks _ _ (shut.trans seen), same, run_pure, -bind_pure_comp]
  have kept (world : World) : ∃ result after, (run (outside.judge law sample act sample.1) world).1 =
      .ok (result, after) := (judged world).imp fun _ => .imp fun _ => And.left
  obtain ⟨result, after, last, fits⟩ := judged _
  refine ⟨kept _, kept _, kept _, result, after, last, ?_, by simp [fits, run_pure]⟩
  generalize Prod.snd _ = world
  rcases law.samples () with _ | ⟨⟨_, before⟩, _⟩
  · simp [run_pure]
  · obtain ⟨_, set, _⟩ := sets before world
    simp [passed, set, run_toBaseIO, run_pure, -bind_pure_comp]

@[reducible] def quiet (see : World → Option (Unit × Stop)) (ended : UInt32 × Unit) : Run Unit where
  args := []
  before := ()
  ended := some ended
  see := see
  panicked := false
  overflowed := false
  disturbed := false
  poweredOff := false
  unread := false
  entangled := false
  unseen := false

section

variable (full : World → Bool)

def save : IO Unit := fun world => if full world then .error (.userError "full") world else .ok () world

@[reducible] def saves : Law Unit where
  Input := Unit
  call := return fun () => save full
  allows _ _ result _ := result matches .ok ()
  samples _ := [((), ())]

@[reducible] def device : Outside Unit where
  set _ := return
  look := return
  near _ := []
  laws := [saves full]

def ends : Promise Unit where
  allows _ _ code _ := code == 0
  fails _ _ _ _ := false
  samples _ := [([], ())]

def saveOnce (_ : List String) : IO UInt32 := do
  save full
  return 0

@[reducible] def saver : Package Unit where
  outside := device full
  promise := ends
  lasting := false
  theorems := [(device full).Keeps ends (saveOnce full)]
  main := saveOnce full
  program := ""
  replaced := []
  unused := []

theorem saver_accepted (tested : Outside.Passes (device full).checks)
    (tried : Outside.Passes ((device full).trials ends false "")) : (saver full).Accepted where
  promised := .head _
  proved := List.forall_mem_singleton.mpr fun _ _ =>
    .bind (.call (saves full) () (absurd ⟨(), (), rfl⟩) fun _ _ _ => .pure rfl)
  plain := rfl
  linked := rfl
  tested := tested
  tried := tried

theorem a_full_disk_leaves_the_other_runs (ours : ∀ world, OfThisRun world) (world : World) (well : ¬full world) :
    (saver full).Trusted (quiet (fun world => if full world then none else some ((), .after 0 false)) (0, ())) where
  lawsHoldBeyondTests _ := ⟨fun world _ _ => ours world, List.forall_mem_singleton.mpr fun start _ =>
    ⟨_, start, rfl, rfl, fun _ _ _ world seen => ⟨(), by simp_all [save, run]⟩⟩⟩
  programEnds := by simp
  nothingPanics := rfl
  stackAndMemorySuffice := rfl
  nothingElseWrites := rfl
  powerStaysOn := rfl
  outputIsRead := rfl
  streamsAreNotFilesHere := rfl
  nothingUnseenMatters := rfl
  compilerIsRight _ _ _ _ _ _ _ _ := by
    refine ⟨world, 0, false, by simp [well], fun _ _ _ _ ends => ?_⟩
    have saves : run (save full) world = (.ok (), world) := by simp [save, run, well]
    simp only [saveOnce, run_bind, saves, run_pure] at ends
    cases ends
    simp [well]

end

section

variable (left : World → Nat) (tick : World → World)

def pause : IO Unit := fun world => if left world ≤ 1 then .error stopped (tick world) else .ok () (tick world)

@[reducible] def pauses : Law Unit where
  Input := Unit
  call := return fun () => pause left tick
  allows _ _ result _ := result matches .ok ()
  samples _ := [((), ())]

@[reducible] def clock : Outside Unit where
  set _ := return
  look := return
  near _ := []
  laws := [pauses left tick]

def waits : Promise Unit where
  allows _ _ code _ := code == waiting || code == killed
  fails _ _ _ _ := false
  samples _ := [([], ())]

def pauseForever (_ : List String) : IO UInt32 := do
  repeat pause left tick
  return 0

@[reducible] def pauser : Package Unit where
  outside := clock left tick
  promise := waits
  lasting := true
  theorems := [(clock left tick).Always waits (pauseForever left tick)]
  main := pauseForever left tick
  program := ""
  replaced := []
  unused := []

theorem pauseForever_stops (args : List String) (many : Nat) (kill : Bool) :
    (clock left tick).stoppable.Ends (pauseForever left tick args) ((), .after many kill) fun _ now =>
      now.2 = .now waiting ∨ now.2 = .now killed := by
  unfold pauseForever
  steps [pauses left tick, Ends.turns (fun _ _ => True) fun _ _ => 0] <;> simp_all

theorem pauser_accepted (tested : Outside.Passes (clock left tick).checks)
    (tried : Outside.Passes ((clock left tick).trials waits true "")) : (pauser left tick).Accepted where
  promised := .head _
  proved := List.forall_mem_singleton.mpr fun args _ many kill =>
    .mono (pauseForever_stops left tick args many kill) fun
      | _, (_, .now _), .inl rfl | _, (_, .now _), .inr rfl => rfl
  plain := rfl
  linked := rfl
  tested := tested
  tried := tried

def seeing (world : World) : Option (Unit × Stop) :=
  some ((), match left world with | 0 => .now waiting | left + 1 => .after left false)

theorem clock_holds (ours : ∀ world, OfThisRun world) (ticks : ∀ world, left (tick world) = left world - 1) :
    (clock left tick).stoppable.Holds (seeing left) :=
  ⟨fun world _ _ => ours world, List.forall_mem_singleton.mpr fun start _ =>
    ⟨_, start, rfl, rfl, fun _ _ _ world seen => by
      cases seen
      rcases many : left world with _ | _ | _ <;> simp [seeing, pause, run, ticks, many]⟩⟩

theorem an_endless_run_waits (ours : ∀ world, OfThisRun world) (world : World)
    (ticks : ∀ world, left (tick world) = left world - 1) (starts : left world ≠ 0) :
    (pauser left tick).Trusted (quiet (seeing left) (waiting, ())) where
  lawsHoldBeyondTests _ := clock_holds left tick ours ticks
  programEnds := by simp
  nothingPanics := rfl
  stackAndMemorySuffice := rfl
  nothingElseWrites := rfl
  powerStaysOn := rfl
  outputIsRead := rfl
  streamsAreNotFilesHere := rfl
  nothingUnseenMatters := rfl
  compilerIsRight _ _ _ _ _ _ _ _ := by
    have starts : seeing left world = some ((), .after (left world - 1) false) := by
      cases many : left world <;> simp_all [seeing]
    refine ⟨world, _, _, starts, fun ended last _ stop ends sees => ?_⟩
    obtain ⟨_, same, stops⟩ := pauseForever_stops left tick [] _ false _ (clock_holds left tick ours ticks) world starts
    rw [ends] at same
    cases sees.symm.trans same
    simp only [seeing] at sees
    split at sees <;> cases sees <;> simp_all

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
      if (List.range 100000).sum = before.input.size then tick
      discard <| blend 1 2 3
      (← IO.getStderr).putStr "read "
      IO.eprint "all "
      IO.eprintln "of"
      let output ← IO.getStdout
      output.write (Task.spawn fun _ => text).get
      output.flush
      IO.println "it") before ()
    { before with input := .empty, output := before.output ++ before.input ++ "it\n".toUTF8
                  errors := before.errors ++ "read ".toUTF8 ++ "all ".toUTF8 ++ "of\n".toUTF8 } := by
  steps [ticks, blends] <;> simp_all [Task.spawn, ByteArray.append_assoc]

theorem a_kill_before_a_call_is_never_called_waiting {law : Law Unit} (input : law.Input) (left : Nat)
    (after : Unit × Stop) (result : Except IO.Error law.Output)
    (allowed : law.stoppable.allows input ((), .after left true) result after) : after.2 = .now killed := by
  cases waits : law.waits input () <;> simp_all

theorem a_call_may_stop_with_part_of_its_work_done {law : Law Shell} {input : law.Input} {before after : Shell}
    (part : law.cuts.all (· input before after)) (waits : law.waits input before) (kill : Bool) :
    law.stoppable.allows input (before, .after 0 kill) (.error stopped)
      (after, .now (if kill then killed else waiting)) := by
  cases kill <;> simp [part, waits]

theorem a_kill_leaves_anything_of_a_silent_law_or_of_a_print_without_a_flush (put : Shell.Put) (before after : Shell) :
    ticks.stoppable.allows () (before, .after 0 true) (.error stopped) (after, .now killed) ∧
      Shell.stdout.stoppable.allows put (before, .after 0 true) (.error stopped) (after, .now killed) := by
  simp

theorem a_read_with_enough_input_never_waits (count : USize) (before : Shell)
    (enough : count.toNat ≤ before.input.size) : Shell.stdin.waits (.part count) before = false := by
  simpa using enough

theorem a_kill_inside_a_read_leaves_the_input (get : Shell.Get) (before after : Shell) :
    Shell.stdin.cuts.all (· get before after) = false := rfl

theorem readBinFile_promises_nothing_of_a_path (before after : Shell) (result : Except IO.Error ByteArray)
    (missing : before.files["folder/name"]? = none) :
    Shell.readBinFile.allows "folder/name" before result after = false := by
  cases result <;> simp [missing]

end SoftwareChallengeTests
