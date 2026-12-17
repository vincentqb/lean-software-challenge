# Lean Software Challenge

Lean Software Challenge (LSC) grades Lean programs written against a challenge. A challenge states holes, the
functions to implement, and headlines, the theorems they must satisfy. `lake exe grade` accepts a solution only if
every constructor of `Guarantee` in `SoftwareChallenge/Problem.lean` holds of it, assuming the constructors of
`Claim` in `SoftwareChallengeTests/Claims.lean`.

## Usage

Start from `Examples/ConstantFolding`.

- `lake lint -- statement` checks the challenge.
- `lake build`, `lake lint` and `lake comparator --config .lake/build/softwareChallenge/solver.json` check a solution.
- `lake exe grade <candidate>`, run from a checkout of the challenge, runs them on a candidate commit.

## Development

    lake build && lake lint && lake test && lake test -- mutants
