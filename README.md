# Lean Software Challenge

LSC adapts the challenges of the [Palomar Registry](https://github.com/PalomarRegistry/PalomarTemplate) from theorems
to programs. An owner states in `Challenge.lean` holes, the functions to write, and headlines, the theorems they must
satisfy; an agent writes the code and the proofs. For an agent that errs but does not forge, `lake exe grade` accepts
a package only when

- T1 every hole is defined and every headline and witness is proved, without sorry (rule `pending`);
- T2 the program, `main` of `Main.lean`, runs the proved code (`runs`);
- T3 every axiom but `propext`, `Classical.choice` and `Quot.sound` is a world claim `∀ x…, f x… = twin x…` in
  `World.lean`, that the native code `f` computes the Lean code `twin`, of which `Challenge.lean` tests instances by
  `native_decide` (`world`, `test`);
- T4 every headline rejects a stated wrong implementation of one of its holes, whatever its other holes are, every
  hole is so replaced at least once, and, if a headline has a hypothesis about a hole, some inputs meet all its
  hypotheses (`kill`, `witness`);
- T5 the statement is the owner's, and `Challenge.lean` states only holes, headlines, kills, witnesses and tests
  (`owned`, `statement`).

The Lean code is the truth; this file only points to it. The rules are the constructors of `Rule` in
[SoftwareChallenge/Problem.lean](SoftwareChallenge/Problem.lean); [the fixtures](SoftwareChallengeTests/Fixtures.lean)
show what each refuses, and [the mutants](SoftwareChallengeTests/Mutants.lean) that each check is needed. LSC assumes
the constructors of `Claim` in [SoftwareChallengeTests/Claims.lean](SoftwareChallengeTests/Claims.lean) and claims
nothing else.

To state a challenge, copy [Examples/ConstantFolding](Examples/ConstantFolding) and run `lake lint -- statement`; each
refusal says what to fix. To solve one, run `lake build`, `lake lint` and `lake comparator --config
.lake/build/softwareChallenge/solver.json`; `lake exe grade <candidate>`, from a checkout of the owner's commit, runs
them all.
