# Lean Software Challenge

The challenge describes what a program must do. An agent writes the program and its proofs, and
`lake run grade <commit of the challenge>` accepts or refuses. `--prod` adds Lean's sandbox and other proof checkers.

- `SoftwareChallenge/Challenge.lean`: what is known of an accepted program.
- `SoftwareChallenge/Contract.lean`: what is checked, `Package.Accepted`, and what is assumed, `Package.Trusted`.
- `SoftwareChallengeTests/Programs`: programs to start from; `lake lint` names what is missing.
