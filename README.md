# Lean Software Challenge

`lake exe grade <candidate>` accepts a solution only if every `Guarantee` in `SoftwareChallenge/Contract.lean` holds,
assuming every `Claim` there.

- Start from `Examples/ConstantFolding`.
- `lake lint -- statement` checks the challenge.
- `lake lint` checks a solution, and `lake exe grade <commit>` judges a commit of it.
