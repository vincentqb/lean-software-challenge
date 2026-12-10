# Lean Software Challenge

LSC adapts the challenges of the [Palomar Registry](https://github.com/PalomarRegistry/PalomarTemplate) from theorems
to programs: an owner states in `Challenge.lean` holes, the functions to write, and headlines, the theorems they must
satisfy, and an agent writes the code and the proofs.

The Lean code is the truth; this file only points to it. What `lake exe grade` guarantees are the constructors of
`Guarantee`, and `Rule.guarantee` maps each rule to the one it serves, in
[SoftwareChallenge/Problem.lean](SoftwareChallenge/Problem.lean). [The fixtures](SoftwareChallengeTests/Fixtures.lean)
show what each rule refuses, and [the mutants](SoftwareChallengeTests/Mutants.lean) that each check is needed. LSC
assumes the constructors of `Claim` in [SoftwareChallengeTests/Claims.lean](SoftwareChallengeTests/Claims.lean) and
claims nothing else.

To state a challenge, copy [Examples/ConstantFolding](Examples/ConstantFolding) and run `lake lint -- statement`. To
solve one, run `lake build`, `lake lint` and `lake comparator --config .lake/build/softwareChallenge/solver.json`;
`lake exe grade <candidate>`, from a checkout of the owner's commit, runs them all. Each refusal says what to fix.
