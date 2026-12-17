# Agent guidelines

- Lean code is the source of truth; prose only points to it.
- Every line of the library serves a constructor of `Guarantee` in `SoftwareChallenge/Problem.lean`.
- A check accepts one supported form and refuses the rest. Its message names the declaration, file and line, why it
  matters, the fix, and the next command.
- Every check has a fixture in `SoftwareChallengeTests/Fixtures.lean` and a mutant in
  `SoftwareChallengeTests/Mutants.lean`. The coverage package in `SoftwareChallengeTests/Runs.lean` uses every
  supported form.
- Facts no check can see are constructors of `Claim` in `SoftwareChallengeTests/Claims.lean`.
- Change a verdict only with a Lean artifact that fails before the change and passes after it: a package that breaks a
  guarantee, a supported package that is refused, a change of Lean, Lake or a dependency, a false `Claim`, an owner's
  change to `Guarantee`, or a surviving mutant.
- Validate with `lake build && lake lint && lake test && lake test -- mutants`.
- In `Examples/ConstantFolding/`, agents edit only `Solution.lean` and `Solution/`; propose changes to the other files.
