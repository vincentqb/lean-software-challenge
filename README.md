# Lean Software Challenge

`lake run grade <owner's commit>` accepts an agent's commit only if it meets `Package.Accepted`. What follows from
that is stated in `SoftwareChallenge/Challenge.lean`, and what stays trusted is `Package.Trusted`.

- Owner: copy `SoftwareChallengeTests/Programs/Drain` and `lean-toolchain`, rename it, run `lake update`, write the
  promise, the C, its laws and the challenge, copy the challenge to `Solution.lean`, and commit once `lake lint` exits
  2. Let each C function make one change: no check sees what a kill between two changes leaves.
- Agent: fill `Solution.lean` and `Solution/` until `lake lint` exits 0, and commit.
- Beside Drain, Join runs threads, Keep has a state of its own, Note may never end and survives a kill, and Scale
  changes an array in place.

It needs Linux and `bwrap`.
