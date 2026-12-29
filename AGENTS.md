# Agent guidelines

- Lean code is the source of truth: no comments, and no prose beyond this file and README.md.
- `SoftwareChallenge/Challenge.lean` states what LSC is for. Every line of the library serves a field of
  `Package.Accepted` in `SoftwareChallenge/Contract.lean`; what no check can see is a field of `Package.Trusted`.
- Agents mean well but cut corners: stop their mistakes, and leave sabotage to `Trusted.noOtherCodeRuns`.
- A program that breaks a field is an `Attack` in `SoftwareChallengeTests/Attacks.lean`; delete or weaken none.
- Every condition in the library has a mutant that some check catches. In doubt, leave the condition out.
- A problem names the declaration, file and line, why, the fix, the next command and the field.
- Change a verdict only with a Lean artifact that fails before the change and passes after it.
- Validate with `lake build && lake lint && lake test && lake test -- mutants`.
