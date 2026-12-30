module

public import SoftwareChallenge.Contract
import all Init.System.IO

public section

namespace SoftwareChallenge

theorem accepted_program_keeps_its_promise {Seen : Type} {package : Package Seen} {real : Run Seen}
    (accepted : package.Accepted) (trusted : package.Trusted real) :
    ∃ code after, real.ended = some (code, after) ∧ package.promise.allows real.args real.before code after := by
  obtain ⟨see, world, holds, seen, follows⟩ := trusted.noOtherCodeRuns accepted
    (trusted.lawsHoldBeyondSamples accepted) trusted.programEnds trusted.nothingPanics trusted.nothingElseWrites
  obtain ⟨after, sees, keeps⟩ := accepted.proved _ accepted.promised real.args real.before see holds world seen
  match model : run (package.main real.args) world with
  | (.ok code, last) =>
    rw [model] at sees keeps
    exact ⟨code % 256, after, by simpa [sees] using follows code last model, keeps⟩
  | (.error error, _) => simp [model] at keeps

theorem run_toBaseIO {α : Type} (action : IO α) (world : World) :
    run (liftM action.toBaseIO : IO (Except IO.Error α)) world = (.ok (run action world).1, (run action world).2) := by
  show run (BaseIO.toEIO (EIO.toBaseIO action)) world = _
  simp only [run, EIO.toBaseIO, BaseIO.toEIO]
  cases action world <;> rfl

theorem passed {α β : Type} {action : IO α} {next : α → IO β} {result : β} {world : World}
    (passes : (run (action >>= next) world).1 = .ok result) :
    ∃ value last, run action world = (.ok value, last) ∧ (run (next value) last).1 = .ok result := by
  rw [run_bind] at passes
  match e : run action world with
  | (.ok value, last) => rw [e] at passes; exact ⟨value, last, rfl, passes⟩
  | (.error _, _) => rw [e] at passes; cases passes

theorem accepted_laws_held_at_their_samples {Seen : Type} {package : Package Seen} (accepted : package.Accepted) :
    ∀ law ∈ package.outside.laws, ∀ sample ∈ law.samples (), ∃ first world act ready after,
      (run law.call first).1 = .ok act ∧ run (package.outside.set sample.2) world = (.ok (), ready) ∧
        let ended := run (act sample.1) (run law.call ready).2
        (run package.outside.look ended.2).1 = .ok after ∧ law.allows sample.1 sample.2 ended.1 after := by
  intro law known sample chosen
  obtain ⟨number, bound, same⟩ := List.getElem_of_mem chosen
  obtain ⟨first, passes⟩ := accepted.tested (_, _) (List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨law, known, rfl⟩,
    List.mem_map.mpr ⟨(sample, number + 1), by simp [List.mk_mem_zipIdx_iff_le_and_getElem?_sub, bound, same], rfl⟩⟩)
  obtain ⟨act, _, call, passes⟩ := passed passes
  obtain ⟨_, _, _, passes⟩ := passed passes
  obtain ⟨_, _, _, passes⟩ := passed passes
  obtain ⟨_, _, _, passes⟩ := passed passes
  obtain ⟨_, _, _, passes⟩ := passed passes
  obtain ⟨_, _, judged, _⟩ := passed passes
  obtain ⟨_, ready, set, passes⟩ := passed (congrArg (·.1) judged)
  obtain ⟨_, start, opens, passes⟩ := passed passes
  obtain rfl : (run law.call ready).2 = start := by rw [opens]
  obtain ⟨_, _, acts, passes⟩ := passed passes
  obtain ⟨after, _, looks, judged⟩ := passed passes
  rw [run_toBaseIO] at acts
  cases acts
  exact ⟨first, _, act, ready, after, by rw [call], set, by rw [looks], Decidable.byContradiction fun fails => by
    simp [fails, run_bind, run_throw] at judged⟩

theorem nothing_is_proved_of_a_call_without_a_law {Seen α : Type} {outside : Outside Seen} {see : World → Option Seen}
    {allowed : Except IO.Error α → Seen → Prop} (holds : outside.Holds see) {start : World} {before : Seen}
    (seen : see start = some before) (proved : ∀ call : IO α, outside.Ends call before allowed)
    (result : Except IO.Error α) {last : World} {after : Seen} (ends : see last = some after) :
    allowed result after := by
  let call : IO α := fun _ => match result with
    | .ok value => .ok value last
    | .error error => .error error last
  obtain ⟨_, same, fits⟩ := proved call see holds start seen
  have runs : run call start = (result, last) := by cases result <;> rfl
  rw [runs] at same fits
  cases ends.symm.trans same
  exact fits

end SoftwareChallenge
