# Working on Lean Software Challenge

- The Lean code is the truth, and prose only points to it. Every line of the library serves a constructor of
  `Guarantee` in [SoftwareChallenge/Problem.lean](SoftwareChallenge/Problem.lean); where the code falls short of one,
  fix the code.
- Agents are well intentioned and make mistakes, so:
  - catch every honest mistake that breaks a guarantee, and leave forgery out of scope;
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
- LSC is done when grade accepts a package only if every `Guarantee` holds of it, unless a `Claim` is false, and
  accepts every package in the supported forms whose tools pass. The four commands check what this rests on: each
  verdict is the output of Lean, Lake, the comparator or git; what they do not see is read as its consumer reads it,
  and is allowed under a `Claim`, refused by a fixture, or refused naming the supported form; the coverage package
  uses every supported form; and every check has a mutant.
- Change a verdict only with a Lean artifact that fails before the change and passes after it, of one of six kinds: a
  package that another tool shows breaks a guarantee; a package in the supported forms that is refused though its
  tools pass; a change of Lean, Lake or a dependency; a false `Claim`, written up as a Lean bug; an owner's change to
  `Guarantee`; or a surviving mutant. Prose, and "an agent could" without a package, change no verdict.
- In `Examples/ConstantFolding/`, propose changes to the owner's files, all but `Solution.lean` and `Solution/`,
  instead of editing them.
