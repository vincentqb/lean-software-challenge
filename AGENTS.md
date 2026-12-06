# Working on Lean Software Challenge

- [formalization.toml](formalization.toml) says what LSC guarantees, assumes and refuses; every line of the library
  serves one of its T1 to T5.
- Validate with `lake build && lake lint && lake test && lake test -- mutants`; each failure says what to fix.
- Every check has a mutant in `SoftwareChallengeTests/Mutants.lean` that its paired check fails on; a surviving mutant
  marks code that no check needs: add a fixture that fails without it, or delete it.
- Every message names the declaration, file and line, says why it matters in one clause, gives the exact fix, and the
  command to run next.
- In `Examples/ConstantFolding/`, propose changes to `Challenge.lean`, `formalization.toml`, `ConstantFolding/Expr.lean`
  and `ConstantFolding/Native.lean` instead of editing them.
