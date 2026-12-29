# Lean Software Challenge

On an agent's commit, `lake run grade <owner's commit>` accepts only if every `Guarantee` in
`SoftwareChallenge/Contract.lean` holds, assuming every `Claim` there.

- Owner: copy `SoftwareChallengeTests/Programs/Drain` and `lean-toolchain`, state the challenge, stub `Solution.lean`
  with the imports of the challenge and `sorry`, and commit once `lake lint` reports only what is pending.
- Agent: fill `Solution.lean` and `Solution/` until `lake lint` exits 0, and commit.
