# Working on LSC

- The Lean code is the truth; prose only points to it. Every line of the library serves a constructor of `Guarantee`
  in [SoftwareChallenge/Problem.lean](SoftwareChallenge/Problem.lean).
- LSC is done when grade accepts a package only if every `Guarantee` holds of it, unless a `Claim` in
  `SoftwareChallengeTests/Claims.lean` is false, and accepts every package in the supported forms whose tools pass.
- A check catches honest mistakes, not forgery. Each verdict is the output of Lean, Lake, the comparator or git; what
  they do not see is read as its consumer reads it. A check accepts one supported form, refuses the rest with the fix,
  and refuses when it cannot tell; every fact it relies on is checked or is a `Claim`.
- The coverage package uses every supported form, a fixture shows each refusal, and every check has a mutant in
  `SoftwareChallengeTests/Mutants.lean` that it kills; for a surviving mutant, add a fixture or delete the code.
- A message names the declaration, file and line, why it matters, the exact fix and the command to run next.
- Change a verdict only with a Lean artifact that fails before and passes after: a package another tool shows breaks a
  guarantee; a package in the supported forms refused though its tools pass; a change of Lean, Lake or a dependency; a
  false `Claim`, written up as a Lean bug; an owner's change to `Guarantee`; or a surviving mutant.
- Validate with `lake build && lake lint && lake test && lake test -- mutants`.
- In `Examples/ConstantFolding/`, propose changes to the owner's files, all but `Solution.lean` and `Solution/`.
