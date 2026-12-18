# Lean Software Challenge

Lean Software Challenge (LSC) grades Lean programs written against a challenge. A challenge states holes, the
functions to implement, and headlines, the theorems they must satisfy. `lake exe grade` accepts a solution only if
every constructor of `Guarantee` in `SoftwareChallenge/Problem.lean` holds of it, assuming the constructors of
`Claim` in `SoftwareChallengeTests/Claims.lean`.

## Usage

Start from `Examples/ConstantFolding`.

- `lake lint -- statement` checks the challenge.
- `lake lint`, then `lake comparator --config .lake/build/softwareChallenge/solver.json`, check a solution. `lake lint`
  reads the agent's files before Lean builds them. `lake build` builds the program to run it.
- `lake exe grade <candidate>`, run from a checkout of the challenge, runs them on a candidate commit.
- A package that other challenges require puts its modules under a prefix P, as `P/Challenge.lean`, `P/World.lean`,
  `P/Solution.lean`, `P/Solution/` and `P/Main.lean`, and gives its World library a name of its own, as
  ``lean_lib «PWorld» where roots := #[`P.World]``.

## Development

    lake build && lake lint && lake test && lake test -- mutants
