module

public import SoftwareChallenge.Contract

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

end SoftwareChallenge
