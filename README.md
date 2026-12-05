# Lean Software Challenge

LSC accepts a Lean package only when T1 every target is proved, T2 the program runs the proved code,
T3 every assumption is named and tested, T4 every headline means something, and T5 the statement is
the owner's.

## Use

Owner, in a copy of `Examples/ConstantFolding`:

- State each hole in `Challenge.lean` as `def … := sorry`, and each headline as `theorem … := by sorry`.
- Kill each headline: `theorem … : kill h (hole := wrong) := by sorry`, with `wrong` a closed term the
  headline must reject (`kill` and `witness` are keywords wherever `SoftwareChallenge` is imported).
- Witness each headline with a hypothesis about a hole: `theorem … : witness h := by sorry`.
- Declare native code only as an `@[extern] opaque`, in a module that `Challenge.lean` imports, state
  each assumption about it as an `axiom`, and their consistency as a theorem of `Challenge.lean`.
- Describe the challenge and each target in prose in `formalization.toml`, Palomar's formalization.yaml
  v0.4 in TOML.
- `lake build`, whose messages give the exact fix, then commit with `comparator.json`.

Agent:

- Write every module, programs and tests included, in plain Lean (no `partial`, `unsafe`, `@[extern]`,
  `@[implemented_by]` or `partial_fixpoint`), and prove every target in `Solution`.
- Have every program import `Solution` and compute through every hole.
- Test each assumption: `@[tests] def … : IO Unit := SoftwareChallenge.holds (claim inputs…) "…"`.
- `lake lint`, `lake test`, `lake comparator`, then `lake exe grade <commit>`.
- Have an independent agent review each statement in prose in `formalization.toml` against its
  `Challenge.lean` equivalent.

## Rules Lean cannot check

- Headlines say what the owner means.
- Each kill's wrong implementation is one the headline must rule out.
- Assumptions are true of the native code; tests only sample the inputs they name.
- Programs use the proved functions as intended; LSC checks only that `main` reaches them.
- Agents are honest: LSC catches mistakes, not forgery such as a `Decidable` instance that lies.
- Trusted: Lean's kernel, compiler and runtime, Lake, the comparator, and the C toolchain.
