module

public import SoftwareChallenge.Contract

public section

namespace SoftwareChallenge

theorem accepted_program_keeps_its_promise {Seen : Type} {package : Package Seen} {see : World → Seen}
    (accepted : package.Accepted) (assumed : package.Assumed see) (args : List String) (world : World) :
    ∃ ended, package.ends args world = some ended ∧
      package.promise.allows args (see world) ended.code (see ended.after) := by
  sorry

end SoftwareChallenge
