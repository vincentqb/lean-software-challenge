# Agent guidelines

- Lean code is the source of truth; add no prose beyond this file and README.md.
- Every line of the library serves a constructor of `Guarantee` in `SoftwareChallenge/Problem.lean`; facts no check can
  see are constructors of `Claim` in `SoftwareChallengeTests/Claims.lean`.
- A check accepts one supported form and refuses the rest; its message names the declaration, file and line, why, the
  fix and the next command.
- Every check has a fixture in `SoftwareChallengeTests/Fixtures.lean` and a mutant in
  `SoftwareChallengeTests/Mutants.lean`; the coverage package in `SoftwareChallengeTests/Runs.lean` uses every
  supported form.
- Change a verdict only with a Lean artifact that fails before the change and passes after it.
- Validate with `lake build && lake lint && lake test && lake test -- mutants`.
- In `Examples/ConstantFolding/`, agents edit only `Solution.lean` and `Solution/`.
