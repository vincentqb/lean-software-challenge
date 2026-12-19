# Agent guidelines

- Lean code is the source of truth; add no prose beyond this file, README.md and one-line docstrings of at most 80
  characters, such as references.
- Every line of the library serves a constructor of `Guarantee` in `SoftwareChallenge/Contract.lean`; facts no check can
  see are constructors of `Claim` there.
- `SoftwareChallengeTests/X.lean` tests `SoftwareChallenge/X.lean`; `SoftwareChallengeTests/Lint.lean` also tests
  `lakefile.lean` and `SoftwareChallenge.lean`.
- A check accepts one supported form and refuses the rest; its message names the declaration, file and line, why, the
  fix and the next command.
- Every check has a fixture and a mutant; the coverage package uses every supported form.
- Change a verdict only with a Lean artifact that fails before the change and passes after it.
- Validate with `lake build && lake lint && lake test && lake test -- mutants`.
- In `Examples/ConstantFolding/`, agents edit only `ConstantFolding/Solution.lean` and `ConstantFolding/Solution/`.
