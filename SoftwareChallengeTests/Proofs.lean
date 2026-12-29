module

public import SoftwareChallenge.Outside
import SoftwareChallenge.Shell
import all Init.System.IO
import all Init.System.ST
import all Init.ShareCommon

namespace SoftwareChallengeTests

open SoftwareChallenge Outside

variable {Seen α β : Type} {outside : Outside Seen} {see : World → Seen} {law : Law Seen} {sample : law.Input × Seen}
  {act : law.Input → IO law.Output}

structure Faithful (outside : Outside Seen) (see : World → Seen) : Prop where
  same : ∀ seen, outside.same.beq seen seen
  sets : ∀ seen world, ∃ after, run (outside.set seen) world = (.ok (), after) ∧ see after = seen
  looks : ∀ world, ∃ after, run outside.look world = (.ok (see world), after)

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

theorem holding_law_is_judged_so (faithful : Faithful outside see) (holds : law.Holds see)
    (acts : ∀ input world, (∃ result after, law.allows input (see world) result after) →
      law.allows input (see world) (run (act input) world).1 (see (run (act input) world).2))
    (possible : ∃ result after, law.allows sample.1 sample.2 result after)
    (tells : ∀ result after, law.allows sample.1 sample.2 result after →
      ∃ other ∈ outside.near after, law.allows sample.1 sample.2 result other.2 = false)
    (world : World) : (run (outside.judge law sample act sample.1) world).1 = .ok () := by
  obtain ⟨ready, set, seen⟩ := faithful.sets sample.2 world
  obtain ⟨_, start, opens, still, _⟩ := holds ready
  obtain ⟨_, look⟩ := faithful.looks (run (act sample.1) start).2
  have fits := acts sample.1 start (by rw [still, seen]; exact possible)
  rw [still, seen] at fits
  unfold judge
  generalize outside.near = near at tells ⊢
  simp [run_bind, set, opens, run_toBaseIO, look, fits, tells _ _ fits, run_pure, -bind_pure_comp]

theorem holding_law_passes (faithful : Faithful outside see) (holds : law.Holds see)
    (possible : ∃ result after, law.allows sample.1 sample.2 result after)
    (tells : ∀ result after, law.allows sample.1 sample.2 result after →
      ∃ other ∈ outside.near after, law.allows sample.1 sample.2 result other.2 = false)
    (world : World) : (run (outside.agrees law sample) world).1 = .ok () := by
  obtain ⟨act, called, call, _, acts⟩ := holds world
  obtain ⟨ready, set, seen⟩ := faithful.sets sample.2 called
  obtain ⟨_, opened, opens, shut, _⟩ := holds ready
  obtain ⟨looked, look⟩ := faithful.looks opened
  have passes := holding_law_is_judged_so faithful holds acts possible tells
  simp [agrees, Runtime.deepCopy, ShareCommon.shareCommon', run_bind, call, set, opens, look, shut, seen,
    faithful.same, run_passed (passes _), passes _, -bind_pure_comp]

theorem judged_law_holds (faithful : Faithful outside see) (world : World)
    (passes : (run (outside.judge law sample act sample.1) world).1 = .ok ()) :
    ∃ ready, see ready = sample.2 ∧ let start := (run law.call ready).2
      law.allows sample.1 sample.2 (run (act sample.1) start).1 (see (run (act sample.1) start).2) := by
  obtain ⟨ready, set, seen⟩ := faithful.sets sample.2 world
  refine ⟨ready, seen, ?_⟩
  match opens : run law.call ready with
  | (.error _, _) => simp [judge, run_bind, set, opens] at passes
  | (.ok _, start) =>
    obtain ⟨_, look⟩ := faithful.looks (run (act sample.1) start).2
    refine Decidable.byContradiction fun fails => ?_
    cases ended : (run (act sample.1) start).1 <;> simp only [ended] at fails <;>
      simp [judge, run_bind, set, opens, run_toBaseIO, look, ended, fails, MonadExcept.ofExcept, run_throw,
        -bind_pure_comp] at passes

theorem passing_law_holds_at_its_sample (faithful : Faithful outside see) (world : World)
    (passes : (run (outside.agrees law sample) world).1 = .ok ()) :
    ∃ act ready, (run law.call world).1 = .ok act ∧ see ready = sample.2 ∧ let start := (run law.call ready).2
      law.allows sample.1 sample.2 (run (act sample.1) start).1 (see (run (act sample.1) start).2) := by
  match call : run law.call world with
  | (.error _, _) => simp [agrees, run_bind, call] at passes
  | (.ok act, called) =>
    obtain ⟨ready, set, _⟩ := faithful.sets sample.2 called
    match opens : run law.call ready with
    | (.error _, _) => simp [agrees, run_bind, call, set, opens] at passes
    | (.ok _, opened) =>
      obtain ⟨looked, look⟩ := faithful.looks opened
      cases same : outside.same.beq (see opened) sample.2 with
      | false => simp [agrees, run_bind, call, set, opens, look, same, run_throw] at passes
      | true =>
        match first : run (outside.judge law sample act sample.1) looked with
        | (.error _, _) => simp [agrees, Runtime.deepCopy, run_bind, call, set, opens, look, same, first] at passes
        | (.ok (), _) => exact ⟨act, (judged_law_holds faithful looked (by rw [first])).imp fun _ holds => ⟨rfl, holds⟩⟩

theorem nothing_is_proved_of_an_undescribed_call {allowed : Except IO.Error α → Seen → Prop} (holds : outside.Holds see)
    (start : World) (proved : ∀ action : IO α, outside.Ends action (see start) allowed) (result : Except IO.Error α)
    (after : World) : allowed result (see after) := by
  cases result with
  | ok value => exact proved (fun _ => .ok value after) see holds start rfl
  | error error => exact proved (fun _ => .error error after) see holds start rfl

theorem readBinFile_promises_nothing_of_a_path (before after : Shell) (result : Except IO.Error ByteArray)
    (missing : before.files["folder/name"]? = none) :
    Shell.readBinFile.allows "folder/name" before result after = false := by
  cases result <;> simp [missing]

end SoftwareChallengeTests
