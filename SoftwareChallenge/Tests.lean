module

public section

namespace SoftwareChallenge

def holds {P : Prop} [Decidable P] (_ : P) (shown : String) : IO Unit :=
  unless decide P do throw (IO.userError s!"{shown} does not hold")

def runTests (tests : Array (String × String × IO Unit)) : IO UInt32 := do
  let mut failed := 0
  for (place, test, action) in tests do
    match ← action.toBaseIO with
    | .ok () => IO.println s!"{place}: {test} passed"
    | .error error =>
      failed := failed + 1
      IO.eprintln s!"{place}: {test} failed with `{error}`, so the native code may break a world claim it decides. \
        Fix the native code, or the test if it fails for another reason, then run `lake test`."
  IO.println s!"Tests: {tests.size - failed} of {tests.size} passed"
  return if failed == 0 then 0 else 1

end SoftwareChallenge
