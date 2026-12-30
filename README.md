# Lean Software Challenge

On an agent's commit, `lake run grade <owner's commit>` accepts only a program that meets `Package.Accepted`. By
`SoftwareChallenge/Challenge.lean`, such a program keeps its promise in each run that meets `Package.Trusted`.

- Owner: copy `SoftwareChallengeTests/Programs/Drain` and `lean-toolchain`, rename it, run `lake update`, write the
  promise, the C and its laws, and the challenge, copy the challenge to `Solution.lean`, and commit once `lake lint`
  exits 2, with only proofs pending. To change a program, keep `Solution.lean`, with `sorry` where it no longer fits.
- Agent: in a worktree of your own, fill `Solution.lean` and `Solution/` until `lake lint` exits 0, and commit.
- `main` can do only what the laws of its `Outside` describe. The promise is tried once `main` has no `sorry`, so an
  owner's sketch of `main`, in a copy, shows early whether both are right.
- Samples must run every line of the C and fail for wrong versions of it. For `gcov`, compile a copy with `-O0
  --coverage`, with what `gcc -print-file-name=libgcov.a` prints in `moreLinkArgs` of its `lean_exe`. Make what samples
  share a function, since the program computes each constant at every start.
- Beside Drain, Join runs threads under one law, Keep adds a state of its own, loops and a full disk, and Scale changes
  an array in place. The lemmas for proofs are in `SoftwareChallenge/Outside.lean` and `SoftwareChallenge/Shell.lean`.
- `Shell` sees the standard streams, the files directly in the current folder, by name and content, except those that
  a stream is open on, and its subfolders, by name only. Nothing sees time, memory, file modes, a closed stdout, a pipe
  as stdin, or an argument that is not UTF-8.
