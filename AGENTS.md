# Working on Lean Software Challenge

- The Lean code is the truth, and prose only points to it. Every line of the library serves one of T1 to T5 of
  [README.md](README.md); where the code falls short of one, fix the code.
- Agents are well intentioned and make mistakes, so:
  - catch every honest mistake that breaks T1 to T5, and leave forgery out of scope;
  - accept one supported form of each thing an owner or agent writes, and refuse the rest with the fix;
  - check what a guarantee is about, not a stand-in for it;
  - when a check cannot tell, refuse;
  - every fact a check relies on is checked, or is a constructor of `Claim` in `SoftwareChallengeTests/Claims.lean`;
  - write no sentence that no fixture shows.
- Validate with `lake build && lake lint && lake test && lake test -- mutants`; each failure says what to fix.
- Every check has a mutant in `SoftwareChallengeTests/Mutants.lean` that its paired check fails on; a surviving mutant
  marks code that no check needs: add a fixture that fails without it, or delete it.
- Every message names the declaration, file and line, says why it matters in one clause, gives the exact fix, and the
  command to run next.
- In `Examples/ConstantFolding/`, propose changes to `Challenge.lean`, `ConstantFolding/Expr.lean` and
  `ConstantFolding/Native.lean` instead of editing them.
