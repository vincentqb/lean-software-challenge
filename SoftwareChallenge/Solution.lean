module

public import SoftwareChallenge.Contract
import all SoftwareChallenge.Outside
import all Init.System.IO

public section

namespace SoftwareChallenge

theorem accepted_program_keeps_its_promise {Seen : Type} {package : Package Seen} {real : Run Seen}
    (accepted : package.Accepted) (trusted : package.Trusted real) :
    ∃ code after, real.ended = some (code, after) ∧ package.promise.allows real.args real.before code after := by
  obtain ⟨see, world, holds, seen, follows⟩ := trusted.noOtherCodeRuns accepted
    (trusted.lawsHoldBeyondSamples accepted) trusted.programEnds trusted.nothingPanics trusted.nothingElseWrites
  have proved := accepted.proved _ accepted.promised real.args real.before see holds world seen
  match model : run (package.main real.args) world, proved with
  | (.ok code, last), ⟨after, sees, keeps⟩ =>
    exact ⟨code % 256, after, by simpa [sees] using follows code last model, keeps⟩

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
    ∀ law ∈ package.outside.laws, ∀ sample ∈ law.samples (), ∃ first world act ready after,
      (run law.call first).1 = .ok act ∧ run (package.outside.set sample.2) world = (.ok (), ready) ∧
        let ended := run (act sample.1) (run law.call ready).2
        (run package.outside.look ended.2).1 = .ok after ∧ law.allows sample.1 sample.2 ended.1 after := by
  intro law known sample chosen
  obtain ⟨index, bound, rfl⟩ := List.getElem_of_mem chosen
  obtain ⟨first, passes⟩ := accepted.tested _
    (List.mem_flatten_of_mem (List.mem_map_of_mem known) (List.mem_mapIdx.mpr ⟨index, bound, rfl⟩))
  simp only [Outside.agrees, Outside.judge, passed, run_toBaseIO] at passes
  obtain ⟨act, call, _, _, _, _, _, _, _, _, _, ⟨_, set, _, _, _, ⟨⟩, after, looks, judged⟩, _⟩ := passes
  exact ⟨first, _, act, _, after, call, Prod.ext set rfl, looks, Decidable.byContradiction fun fails => by
    simp [fails, passed, run_throw, -bind_pure_comp] at judged⟩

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
