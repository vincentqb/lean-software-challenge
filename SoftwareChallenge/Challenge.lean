module

public import SoftwareChallenge.Contract

public section

namespace SoftwareChallenge

theorem accepted_program_keeps_its_promise {Seen : Type} {package : Package Seen} {real : Run Seen}
    (accepted : package.Accepted) (trusted : package.Trusted real) :
    ∃ code after, real.ended = some (code, after) ∧ package.promise.allows real.args real.before code after := by
  sorry

theorem accepted_laws_held_at_their_samples {Seen : Type} {package : Package Seen} (accepted : package.Accepted) :
    ∀ law ∈ package.outside.laws, law.samples () ≠ [] ∧ ∀ sample ∈ law.samples (), ∃ first world act ready after,
      (run law.call first).1 = .ok act ∧ run (package.outside.set sample.2) world = (.ok (), ready) ∧
        let ended := run (act sample.1) (run law.call ready).2
        (run package.outside.look ended.2).1 = .ok after ∧ law.allows sample.1 sample.2 ended.1 after := by
  sorry

theorem accepted_program_kept_its_promise_at_its_samples {Seen : Type} {package : Package Seen}
    (accepted : package.Accepted) :
    package.promise.samples () ≠ [] ∧ ∀ sample ∈ package.promise.samples (), ∃ world code after,
      (run (package.outside.ends package.lasting package.program sample.1 sample.2) world).1 =
        .ok (code, after) ∧ package.promise.allows sample.1 sample.2 code after := by
  sorry

theorem nothing_is_proved_of_a_call_without_a_law {Seen α : Type} {outside : Outside Seen} {see : World → Option Seen}
    {allowed : Except IO.Error α → Seen → Prop} (holds : outside.Holds see) {start : World} {before : Seen}
    (seen : see start = some before) (proved : ∀ call : IO α, outside.Ends call before allowed)
    (result : Except IO.Error α) {last : World} {after : Seen} (ends : see last = some after) :
    allowed result after := by
  sorry

end SoftwareChallenge
