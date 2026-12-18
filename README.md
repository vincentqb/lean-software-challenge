# Lean Software Challenge

`lake exe grade <candidate>` accepts a solution only if every `Guarantee` in `SoftwareChallenge/Problem.lean` holds,
assuming every `Claim` in `SoftwareChallengeTests/Claims.lean`.

- Start from `Examples/ConstantFolding`.
- `lake lint -- statement` checks the challenge.
- `lake lint && lake comparator --config .lake/build/softwareChallenge/solver.json` checks a solution.
- A package that others require puts its modules under a prefix, as `succPackage` in `SoftwareChallengeTests/Runs.lean`.
