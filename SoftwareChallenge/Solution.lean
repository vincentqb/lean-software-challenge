module

public import SoftwareChallenge.Contract

public section

namespace SoftwareChallenge

theorem accepted_program_keeps_its_promise {Seen : Type} {package : Package Seen} {see : World → Seen}
    (accepted : package.Accepted) (assumed : package.Assumed see) (args : List String) (world : World) :
    ∃ ended, package.ends args world = some ended ∧
      package.promise.allows args (see world) ended.code (see ended.after) := by
  obtain ⟨ended, ran⟩ := Option.ne_none_iff_exists'.mp (assumed.programEnds args world)
  have holds := assumed.lawsHoldBeyondSamples accepted
  have keeps := accepted.proved _ accepted.promised args (see world) see holds world rfl
  refine ⟨ended, ran, ?_⟩
  match model : run (package.main args) world with
  | (.ok code, after) =>
    obtain ⟨same, seen⟩ := assumed.noOtherCodeRuns accepted args world ended code after ran
      (assumed.nothingPanics args world ended ran) (assumed.nothingElseWrites args world ended ran) model
    simpa [model, same, seen] using keeps
  | (.error error, after) => simp [model] at keeps

end SoftwareChallenge
