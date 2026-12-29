# Lean Software Challenge

On an agent's commit, `lake run grade <owner's commit>` accepts only a program that meets `Package.Accepted`. By
`SoftwareChallenge/Challenge.lean`, such a program keeps its promise for every input, under `Package.Assumed`.

- Owner: copy `SoftwareChallengeTests/Programs/Drain` and `lean-toolchain`, write the promise, the C and its laws, and
  the challenge, copy the challenge to `Solution.lean`, and commit once `lake lint` reports only what is pending.
- Agent: in a worktree of your own, fill `Solution.lean` and `Solution/` until `lake lint` exits 0, and commit.
