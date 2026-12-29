module

public import SoftwareChallenge.Contract

public section

namespace SoftwareChallenge

theorem accepted_program_keeps_its_promise {Seen : Type} {package : Package Seen} {see : World → Option Seen}
    {args : List String} {world : World} {before : Seen} {ended : Ended} (accepted : package.Accepted)
    (trusted : package.Trusted see args world ended) (seen : see world = some before) :
    ∃ after, see ended.after = some after ∧ package.promise.allows args before ended.code after := by
  obtain ⟨after, sees, keeps⟩ := accepted.proved _ accepted.promised args before see
    (trusted.lawsHoldBeyondSamples accepted) world seen
  match model : run (package.main args) world with
  | (.ok code, last) =>
    obtain ⟨same, ends⟩ := trusted.noOtherCodeRuns accepted trusted.programEnds trusted.nothingPanics
      trusted.nothingElseWrites code last model
    rw [model] at sees keeps
    exact ⟨after, ends ▸ sees, same ▸ keeps⟩
  | (.error error, _) => simp [model] at keeps

end SoftwareChallenge
