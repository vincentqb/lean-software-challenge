module

import SoftwareChallenge.Contract
public import SoftwareChallenge.Outside
import SoftwareChallenge.Shell
import all Init.System.IO
import all Init.System.ST
import all Init.ShareCommon

namespace SoftwareChallengeTests

open SoftwareChallenge Outside

variable {Seen α β : Type} {outside : Outside Seen} {law : Law Seen} {sample : law.Input × Seen}
  {act : law.Input → IO law.Output}

noncomputable def lookedAt (outside : Outside Seen) (world : World) : Option Seen :=
  (run outside.look world).1.toOption

structure Faithful (outside : Outside Seen) : Prop where
  same : ∀ seen, outside.same.beq seen seen
  sets : ∀ seen world, ∃ after, run (outside.set seen) world = (.ok (), after) ∧ lookedAt outside after = some seen

theorem run_look {world : World} {seen : Seen} (looks : lookedAt outside world = some seen) :
    ∃ after, run outside.look world = (.ok seen, after) := by
  unfold lookedAt at looks
  match e : run outside.look world with
  | (.ok _, after) => rw [e] at looks; cases looks; exact ⟨after, rfl⟩
  | (.error _, _) => rw [e] at looks; cases looks

theorem run_toBaseIO (action : IO α) (world : World) :
    run (liftM action.toBaseIO : IO (Except IO.Error α)) world = (.ok (run action world).1, (run action world).2) := by
  show run (BaseIO.toEIO (EIO.toBaseIO action)) world = _
  simp only [run, EIO.toBaseIO, BaseIO.toEIO]
  cases action world <;> rfl

theorem run_passed {action : IO α} {next : α → IO β} {value : α} {world : World}
    (passes : (run action world).1 = .ok value) :
    run (action >>= next) world = run (next value) (run action world).2 := by
  rw [run_bind]
  match e : run action world with
  | (.ok _, _) => rw [e] at passes; cases passes; rfl
  | (.error _, _) => rw [e] at passes; cases passes

theorem holding_law_is_judged_so (faithful : Faithful outside) (holds : law.Holds (lookedAt outside))
    (acts : ∀ input before, (∃ result after, law.allows input before result after) →
      Leads (lookedAt outside) (act input) before fun result after => law.allows input before result after)
    (possible : ∃ result after, law.allows sample.1 sample.2 result after)
    (tells : ∀ result after, law.allows sample.1 sample.2 result after →
      ∃ other ∈ outside.near after, law.allows sample.1 sample.2 result other.2 = false)
    (world : World) : (run (outside.judge law sample act sample.1) world).1 = .ok () := by
  obtain ⟨ready, set, seen⟩ := faithful.sets sample.2 world
  obtain ⟨_, start, opens, still, _⟩ := holds ready
  obtain ⟨after, looks, fits⟩ := acts sample.1 sample.2 possible start (still.trans seen)
  obtain ⟨_, look⟩ := run_look looks
  unfold judge
  generalize outside.near = near at tells ⊢
  simp [run_bind, set, opens, run_toBaseIO, look, fits, tells _ _ fits, run_pure, -bind_pure_comp]

theorem holding_law_passes (faithful : Faithful outside) (holds : law.Holds (lookedAt outside))
    (possible : ∃ result after, law.allows sample.1 sample.2 result after)
    (tells : ∀ result after, law.allows sample.1 sample.2 result after →
      ∃ other ∈ outside.near after, law.allows sample.1 sample.2 result other.2 = false)
    (world : World) : (run (outside.agrees law sample) world).1 = .ok () := by
  obtain ⟨act, called, call, _, acts⟩ := holds world
  obtain ⟨ready, set, seen⟩ := faithful.sets sample.2 called
  obtain ⟨_, opened, opens, shut, _⟩ := holds ready
  obtain ⟨looked, look⟩ := run_look (shut.trans seen)
  have passes := holding_law_is_judged_so faithful holds acts possible tells
  simp [agrees, makes, Runtime.deepCopy, ShareCommon.shareCommon', run_bind, call, set, opens, look, faithful.same,
    run_passed (passes _), passes _, -bind_pure_comp]

theorem judged_law_holds (faithful : Faithful outside) (world : World)
    (passes : (run (outside.judge law sample act sample.1) world).1 = .ok ()) :
    ∃ ready after, lookedAt outside ready = some sample.2 ∧ let start := (run law.call ready).2
      lookedAt outside (run (act sample.1) start).2 = some after ∧
        law.allows sample.1 sample.2 (run (act sample.1) start).1 after := by
  obtain ⟨ready, set, seen⟩ := faithful.sets sample.2 world
  match opens : run law.call ready with
  | (.error _, _) => simp [judge, run_bind, set, opens] at passes
  | (.ok _, start) =>
    match looks : run outside.look (run (act sample.1) start).2 with
    | (.error _, _) => simp [judge, run_bind, set, opens, run_toBaseIO, looks, -bind_pure_comp] at passes
    | (.ok after, _) =>
      refine ⟨ready, after, seen, by simp [lookedAt, opens, looks, Except.toOption], ?_⟩
      refine Decidable.byContradiction fun fails => ?_
      simp only [opens] at fails
      simp [judge, run_bind, set, opens, run_toBaseIO, looks, fails, run_throw, -bind_pure_comp] at passes

theorem passing_law_holds_at_its_sample (faithful : Faithful outside) (world : World)
    (passes : (run (outside.agrees law sample) world).1 = .ok ()) :
    ∃ act ready after, (run law.call world).1 = .ok act ∧ lookedAt outside ready = some sample.2 ∧
      let start := (run law.call ready).2
      lookedAt outside (run (act sample.1) start).2 = some after ∧
        law.allows sample.1 sample.2 (run (act sample.1) start).1 after := by
  match call : run law.call world with
  | (.error _, _) => simp [agrees, makes, run_bind, call] at passes
  | (.ok act, called) =>
    obtain ⟨ready, set, _⟩ := faithful.sets sample.2 called
    match opens : run law.call ready with
    | (.error _, _) => simp [agrees, makes, run_bind, call, set, opens] at passes
    | (.ok _, opened) =>
      match look : run outside.look opened with
      | (.error _, _) => simp [agrees, makes, run_bind, call, set, opens, look] at passes
      | (.ok seen, looked) =>
        cases same : outside.same.beq seen sample.2 with
        | false => simp [agrees, makes, run_bind, call, set, opens, look, same, run_throw] at passes
        | true =>
          match first : run (outside.judge law sample act sample.1) looked with
          | (.error _, _) =>
            simp [agrees, makes, Runtime.deepCopy, run_bind, call, set, opens, look, same, first] at passes
          | (.ok (), _) =>
            obtain ⟨ready, after, holds⟩ := judged_law_holds faithful looked (by rw [first])
            exact ⟨act, ready, after, rfl, holds⟩

theorem nothing_is_proved_of_an_undescribed_call {allowed : Except IO.Error α → Seen → Prop} {see : World → Option Seen}
    (holds : outside.Holds see) {start : World} {before : Seen} (seen : see start = some before)
    (proved : ∀ action : IO α, outside.Ends action before allowed) (result : Except IO.Error α) {last : World}
    {after : Seen} (ends : see last = some after) : allowed result after := by
  cases result with
  | ok value =>
    obtain ⟨_, same, fits⟩ := proved (fun _ => .ok value last) see holds start seen
    cases ends.symm.trans same
    exact fits
  | error error =>
    obtain ⟨_, same, fits⟩ := proved (fun _ => .error error last) see holds start seen
    cases ends.symm.trans same
    exact fits

section

variable (full : World → Prop) [DecidablePred full]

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
  proved := by
    intro _ stated
    cases List.mem_singleton.mp stated
    exact fun _ before => .bind (.call (law := saves full) (.head _) rfl () ⟨.ok (), before, rfl⟩)
      fun _ _ _ => .pure rfl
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
    refine ⟨fun world => if full world then none else some (), world, fun _ known => ?_, by simp [well], ?_⟩
    · cases List.mem_singleton.mp known
      refine fun start => ⟨_, start, rfl, rfl, fun _ _ _ world seen => ?_⟩
      by_cases bad : full world
      · simp [bad] at seen
      · exact ⟨(), by simp [save, run, bad]⟩
    · intro code last ends
      have saves : run (save full) world = (.ok (), world) := by simp [save, run, well]
      simp only [saveOnce, run_bind, saves, run_pure] at ends
      cases ends
      simp [well]

end

def printed (lines : List String) (seen : Shell) : Shell :=
  { seen with output := lines.foldl (fun all line => all ++ line.toUTF8) seen.output }

theorem a_loop_prints_each_line (lines : List String) (before : Shell) :
    shell.Runs (do for line in lines do IO.print line) before () (printed lines before) :=
  Ends.forIn (fun left _ seen => printed left seen = printed lines before) rfl
    (fun line _ _ _ same => (Runs.print line).then (.pure same)) fun _ _ same => .pure ⟨rfl, same⟩

theorem readBinFile_promises_nothing_of_a_path (before after : Shell) (result : Except IO.Error ByteArray)
    (missing : before.files["folder/name"]? = none) :
    Shell.readBinFile.allows "folder/name" before result after = false := by
  cases result <;> simp [missing]

end SoftwareChallengeTests
