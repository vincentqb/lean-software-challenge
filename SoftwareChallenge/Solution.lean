module

public import SoftwareChallenge.Contract
import all SoftwareChallenge.Outside
import all Init.System.IO

public section

namespace SoftwareChallenge

theorem accepted_program_keeps_its_promise {Seen : Type} {package : Package Seen} {real : Run Seen}
    (accepted : package.Accepted) (trusted : package.Trusted real) :
    ∃ code after, real.ended = some (code, after) ∧ package.promise.allows real.args real.before code after := by
  have proved := accepted.proved _ accepted.promised
  have holds := trusted.lawsHoldBeyondTests accepted
  obtain ⟨world, waits, kill, seen, follows⟩ := trusted.compilerIsRight accepted trusted.nothingPanics
    trusted.stackAndMemorySuffice trusted.nothingElseWrites trusted.powerStaysOn trusted.outputIsRead
    trusted.streamsAreNotFilesHere trusted.nothingUnseenMatters
  split at holds <;> rename_i kind <;> simp only [kind] at proved follows
  · obtain ⟨⟨after, stop⟩, sees, keeps⟩ := proved real.args real.before waits kill _ holds world seen
    grind
  · obtain ⟨after, sees, keeps⟩ := proved real.args real.before _ holds world (by simp [seen])
    obtain ⟨_, sees, rfl⟩ := Option.map_eq_some_iff.mp sees
    have ends := trusted.programEnds (by simp_all)
    grind

private theorem run_toBaseIO {α : Type} (action : IO α) (world : World) :
    run (liftM action.toBaseIO : IO (Except IO.Error α)) world = (.ok (run action world).1, (run action world).2) := by
  show run (BaseIO.toEIO (EIO.toBaseIO action)) world = _
  simp only [run, EIO.toBaseIO, BaseIO.toEIO]
  cases action world <;> rfl

private theorem passed {α β : Type} {action : IO α} {next : α → IO β} {result : β} {world : World} :
    (run (action >>= next) world).1 = .ok result ↔
      ∃ value, (run action world).1 = .ok value ∧ (run (next value) (run action world).2).1 = .ok result := by
  rw [run_bind]
  match run action world with
  | (.ok _, _) | (.error _, _) => simp

theorem accepted_laws_held_at_their_samples {Seen : Type} {package : Package Seen} (accepted : package.Accepted) :
    ∀ law ∈ package.outside.laws, law.samples () ≠ [] ∧ ∀ sample ∈ law.samples (), ∃ first world act ready after,
      (run law.call first).1 = .ok act ∧ run (package.outside.set sample.2) world = (.ok (), ready) ∧
        let ended := run (act sample.1) (run law.call ready).2
        (run package.outside.look ended.2).1 = .ok after ∧ law.allows sample.1 sample.2 ended.1 after := by
  intro law known
  have ⟨sampled, all⟩ := accepted.tested _ (List.mem_map_of_mem known)
  refine ⟨fun none => sampled (by simp [none]), fun sample chosen => ?_⟩
  obtain ⟨index, bound, rfl⟩ := List.getElem_of_mem chosen
  obtain ⟨first, passes⟩ := all _ (List.mem_mapIdx.mpr ⟨index, bound, rfl⟩)
  obtain ⟨_, passes, _⟩ := passed.mp passes
  simp only [Outside.agrees, Outside.judge, passed, run_toBaseIO] at passes
  obtain ⟨act, call, _, _, _, _, _, _, _, _, _, ⟨_, set, _, _, _, ⟨⟩, after, looks, judged⟩, _⟩ := passes
  exact ⟨first, _, act, _, after, call, Prod.ext set rfl, looks, by grind [passed, run_throw]⟩

theorem accepted_program_kept_its_promise_at_its_samples {Seen : Type} {package : Package Seen}
    (accepted : package.Accepted) :
    package.promise.samples () ≠ [] ∧ ∀ sample ∈ package.promise.samples (), ∃ world code after,
      (run (package.outside.ends package.lasting package.program sample.1 sample.2) world).1 =
        .ok (code, after) ∧ package.promise.allows sample.1 sample.2 code after := by
  have ⟨sampled, all⟩ := accepted.tried _ (.head _)
  refine ⟨fun none => sampled (by simp [none]), fun (args, before) chosen => ?_⟩
  obtain ⟨index, bound, same⟩ := List.getElem_of_mem chosen
  obtain ⟨first, passes⟩ := all (s!"sample {index + 1} with arguments {args}",
      package.outside.trial package.promise package.lasting package.program args before) (by
    simp only [List.mem_append, List.mem_flatMap, List.mem_map]
    refine .inl ⟨((args, before), index + 1), ?_, args, by simp [List.mem_eraseDups], rfl⟩
    simp [List.mk_mem_zipIdx_iff_le_and_getElem?_sub, List.getElem?_eq_getElem bound, same])
  simp only [Outside.trial, passed] at passes
  obtain ⟨_, _, _, ⟨_, ran, judged⟩, _⟩ := passes
  exact ⟨_, _, _, ran, by grind [passed, run_throw]⟩

theorem nothing_is_proved_of_a_call_without_a_law {Seen α : Type} {outside : Outside Seen} {see : World → Option Seen}
    {allowed : Except IO.Error α → Seen → Prop} (holds : outside.Holds see) {start : World} {before : Seen}
    (seen : see start = some before) (proved : ∀ call : IO α, outside.Ends call before allowed)
    (result : Except IO.Error α) {last : World} {after : Seen} (ends : see last = some after) :
    allowed result after := by
  let call : IO α := fun _ => match result with
    | .ok value => .ok value last
    | .error error => .error error last
  obtain ⟨_, same, fits⟩ := proved call see holds start seen
  cases result <;> cases ends.symm.trans same <;> exact fits

end SoftwareChallenge
