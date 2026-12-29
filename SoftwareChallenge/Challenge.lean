module

public import SoftwareChallenge.Contract

public section

namespace SoftwareChallenge

theorem accepted_program_keeps_its_promise {Seen : Type} {package : Package Seen} {see : World → Option Seen}
    {args : List String} {world : World} {before : Seen} {ended : Ended} (accepted : package.Accepted)
    (trusted : package.Trusted see args world ended) (seen : see world = some before) :
    ∃ after, see ended.after = some after ∧ package.promise.allows args before ended.code after := by
  sorry

end SoftwareChallenge
