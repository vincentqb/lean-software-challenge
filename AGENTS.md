# Agent guidelines

- Lean code is the source of truth: no comments, and no prose beyond this file and README.md.
- Every line of the library serves a `Guarantee` in `SoftwareChallenge/Contract.lean`; facts no check can see are a
  `Claim` there.
- Agents mean well but cut corners: stop their mistakes, and leave sabotage to `Claim.agentsMeanWell`.
- A program that breaks a `Guarantee` is an `Attack` in `SoftwareChallengeTests/Grade.lean`; delete or weaken none.
- Every condition in the library has a mutant that some check catches.
- A problem names the declaration, file and line, why, the fix, the next command and the `Rule`.
- Change a verdict only with a Lean artifact that fails before the change and passes after it.
- Validate with `lake build && lake lint && lake test && lake test -- mutants`.
- In `Examples/ConstantFolding/`, agents edit only `ConstantFolding/Solution.lean` and `ConstantFolding/Solution/`.
