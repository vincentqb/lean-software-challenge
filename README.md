# Lean Software Challenge

On an agent's commit, `lake run grade <owner's commit>` accepts only a program that meets `Package.Accepted`. By
`SoftwareChallenge/Challenge.lean`, such a program keeps its promise in each run that meets `Package.Trusted`.
`lake lint` tries main in `bwrap`, so it needs Linux, and main sees no processes but its own there.

- Owner: copy `SoftwareChallengeTests/Programs/Drain` and `lean-toolchain`, rename it, run `lake update`, write the
  promise, the C and its laws, and the challenge, copy the challenge to `Solution.lean`, and commit once `lake lint`
  exits 2, with only proofs pending. To change a program, keep `Solution.lean`, with `sorry` where it no longer fits.
- Agent: in a worktree of your own, fill `Solution.lean` and `Solution/` until `lake lint` exits 0, and commit. In
  between, `lake lean FILE` checks one file.
- `main` can do only what the laws of its `Outside` describe, while `set` and `look` may call other C. It may split
  pure work with `Task.spawn`, but threads that read or write go inside one call of a law, as in Join. The promise is
  tried once `main` has no `sorry`, so an owner's sketch of `main`, in a copy, shows early whether both are right.
- If main may never end or must survive a kill, state `outside.Always promise main`, and `Keeps` too if it must end.
  Main ends or gets back to a call that waits, and `allows` also judges what is seen then, with the code `waiting`, and
  after a kill before, between or after calls, with the code `killed`. As in Note, `waits` is false only where the call
  of a law cannot wait, stdout goes through `Shell.say`, `leaves` names "more input", one sample starts with files of an
  earlier run, and proofs use `Ends.turns`. A law needs an outcome even where its call may wait for ever, such as a stop
  that comes at last. A trial ends where main first waits for 0.1 s, so only the proof covers what follows. A kill
  inside a call stays unseen, so let each C function change files with one system call. A power cut and output that
  nobody reads stay unseen too.
- No check sees whether the promise says what you mean, so state in the challenge also what its functions must do. If a
  law lets its call fail, state the promise also under laws that do not, as Keep does.
- Samples must run each branch of the C that they can, fail for wrong versions of it and, in one of the promise, start
  all of its threads. Make what samples share a function, since the program computes each constant at every start.
- To see what samples miss, compile the C of a copy with more flags, and put what `gcc -print-file-name=FILE` prints in
  `moreLinkArgs` of its `lean_exe`. With `-O0 --coverage` and `libgcov.a`, `GCOV_ERROR_FILE=/dev/null lake lint` and
  `gcov -b` show branches. With `-g -fsanitize=thread` and `libtsan.so`, also in `LD_PRELOAD`, a run shows races.
- Beside Drain, Join runs threads under one law, Keep adds a state of its own, loops and a full disk, and Scale changes
  an array in place. In proofs, `steps [laws, lemmas]` reduces a program to plain facts, with loops by `Ends.loop` or
  `Ends.forIn` and an invariant. All lemmas are in `SoftwareChallenge/Outside.lean` and `Shell.lean`.
- `Shell` sees the standard streams, the files directly in the current folder, by name and content, except those that
  a stream is open on, and its subfolders, by name only. Nothing sees time, memory, file modes, links, a closed stdout,
  a pipe as stdin, or an argument that is not UTF-8.
