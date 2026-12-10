# Lean Software Challenge

LSC adapts the challenges of the [Palomar Registry](https://github.com/PalomarRegistry/PalomarTemplate) from theorems
to programs. An owner states in `Challenge.lean` holes, the functions to write, and headlines, the theorems they must
satisfy; an agent writes the code and the proofs. For an agent that errs but does not forge, `lake exe grade` accepts
a package only when

- T1 every hole is defined and every headline, kill and witness is proved, without sorry (rule `pending`);
- T2 the program runs the proved code (`native`, `impure`, `unreached`);
- T3 every axiom but `propext`, `Classical.choice` and `Quot.sound` is a world claim `∀ x…, f x… = twin x…`, that the
  native code `f` computes the Lean code `twin`, of which `lake test` checks an instance (`axiomUsed`, `native`,
  `untested`);
- T4 every headline is false of a stated wrong implementation of a hole it mentions, and, if it has a hypothesis about
  a hole, some inputs meet all its hypotheses (`kill`, `witness`);
- T5 the statement is the owner's (`owned`).

The Lean code is the truth; this file only points to it. The rules are the constructors of `Rule` in
[SoftwareChallenge/Problem.lean](SoftwareChallenge/Problem.lean); [the fixtures](SoftwareChallengeTests/Fixtures.lean)
show what each refuses, and [the mutants](SoftwareChallengeTests/Mutants.lean) that each check is needed. LSC assumes
the constructors of `Claim` in [SoftwareChallengeTests/Claims.lean](SoftwareChallengeTests/Claims.lean) and claims
nothing else.

To state a challenge, copy [Examples/ConstantFolding](Examples/ConstantFolding) and run `lake build`; each refusal says
what to fix. To solve one, run `lake lint`, `lake test` and `lake comparator`; `lake exe grade <candidate>`, from a
checkout of the owner's commit, runs them all.
