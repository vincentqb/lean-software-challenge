module

public import SoftwareChallenge.Outside
import SoftwareChallenge.Shell
import all Init.System.IO
import all Init.System.ST

namespace SoftwareChallengeTests

open SoftwareChallenge Outside

variable {Seen α : Type} {outside : Outside Seen} {see : World → Seen} {law : Law Seen}

structure Faithful (outside : Outside Seen) (see : World → Seen) : Prop where
  same : ∀ seen, outside.same.beq seen seen
  sets : ∀ seen world, ∃ after, run (outside.set seen) world = (.ok (), after) ∧ see after = seen
  looks : ∀ world, ∃ after, run outside.look world = (.ok (see world), after)

theorem run_toBaseIO (action : IO α) (world : World) :
    run (liftM action.toBaseIO : IO (Except IO.Error α)) world = (.ok (run action world).1, (run action world).2) := by
  show run (BaseIO.toEIO (EIO.toBaseIO action)) world = _
  simp only [run, EIO.toBaseIO, BaseIO.toEIO]
  cases action world <;> rfl

theorem holding_law_passes (faithful : Faithful outside see) (holds : law.Holds see) (sample : law.Input × Seen)
    (possible : ∃ result after, law.allows sample.1 sample.2 result after)
    (tells : ∀ result after, law.allows sample.1 sample.2 result after →
      ∃ other ∈ outside.starts, law.allows sample.1 sample.2 result other = false)
    (world : World) : (run (outside.agrees law sample) world).1 = .ok () := by
  obtain ⟨act, called, call, _, acts⟩ := holds.acts world
  obtain ⟨ready, set, seen⟩ := faithful.sets sample.2 called
  obtain ⟨looked, look⟩ := faithful.looks ready
  obtain ⟨again, reset, reseen⟩ := faithful.sets sample.2 looked
  obtain ⟨_, start, recalled, still, _⟩ := holds.acts again
  have fits := acts sample.1 start (by rw [still, reseen]; exact possible)
  obtain ⟨over, last⟩ := faithful.looks (run (act sample.1) start).2
  obtain ⟨third, more, anew⟩ := faithful.sets sample.2 over
  obtain ⟨_, restart, renewed, kept, _⟩ := holds.acts third
  have fitting := acts sample.1 restart (by rw [kept, anew]; exact possible)
  obtain ⟨_, final⟩ := faithful.looks (run (act sample.1) restart).2
  rw [still, reseen] at fits
  rw [kept, anew] at fitting
  unfold agrees
  generalize outside.starts = starts at tells ⊢
  simp [Runtime.deepCopy, run_bind, call, set, look, seen, reset, recalled, run_toBaseIO, last, faithful.same, run_pure,
    fits, tells _ _ fits, more, renewed, final, fitting, tells _ _ fitting, -bind_pure_comp]

theorem passing_law_holds_at_its_sample (faithful : Faithful outside see) (sample : law.Input × Seen) (world : World)
    (passes : (run (outside.agrees law sample) world).1 = .ok ()) :
    ∃ act ready, (run law.call world).1 = .ok act ∧ see ready = sample.2 ∧
      let start := (run law.call ready).2
      law.allows sample.1 sample.2 (run (act sample.1) start).1 (see (run (act sample.1) start).2) := by
  match call : run law.call world with
  | (.error error, _) => simp [agrees, run_bind, call] at passes
  | (.ok act, called) =>
    obtain ⟨ready, set, seen⟩ := faithful.sets sample.2 called
    obtain ⟨looked, look⟩ := faithful.looks ready
    obtain ⟨again, reset, reseen⟩ := faithful.sets sample.2 looked
    refine ⟨act, again, rfl, reseen, ?_⟩
    match recalled : run law.call again with
    | (.error error, _) =>
      simp [agrees, Runtime.deepCopy, run_bind, call, set, look, seen, reset, recalled, faithful.same] at passes
    | (.ok _, start) =>
      obtain ⟨_, last⟩ := faithful.looks (run (act sample.1) start).2
      show law.allows sample.1 sample.2 (run (act sample.1) start).1 _
      refine Decidable.byContradiction fun fails => ?_
      cases ended : (run (act sample.1) start).1 <;> rw [ended] at fails <;>
        simp [agrees, Runtime.deepCopy, run_bind, call, set, look, seen, reset, recalled, run_toBaseIO, last, ended,
          faithful.same, fails, MonadExcept.ofExcept, run_throw, -bind_pure_comp] at passes

theorem readBinFile_promises_nothing_of_a_path (before after : Shell) (result : Except IO.Error ByteArray)
    (missing : before.files["folder/name"]? = none) :
    Shell.readBinFile.allows "folder/name" before result after = false := by
  cases result <;> simp [missing]

end SoftwareChallengeTests
