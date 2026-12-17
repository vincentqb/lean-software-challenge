# Lean Software Challenge

LSC adapts [Palomar](https://github.com/PalomarRegistry/PalomarTemplate) challenges from theorems to programs. The
Lean code is the truth: `lake exe grade` guarantees the constructors of `Guarantee` in
[SoftwareChallenge/Problem.lean](SoftwareChallenge/Problem.lean) and assumes those of `Claim` in
[SoftwareChallengeTests/Claims.lean](SoftwareChallengeTests/Claims.lean).

To state a challenge, copy [Examples/ConstantFolding](Examples/ConstantFolding) and run `lake lint -- statement`. To
solve one, run `lake build`, `lake lint` and `lake comparator --config .lake/build/softwareChallenge/solver.json`;
`lake exe grade <candidate>`, from a checkout of the owner's commit, runs them all.
