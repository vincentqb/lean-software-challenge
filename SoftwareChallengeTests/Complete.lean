import Lean
import SoftwareChallenge.Challenge
import SoftwareChallengeTests.Attacks

open Lean SoftwareChallenge.Package SoftwareChallengeTests

run_meta
  for parts in [``Accepted, ``Trusted] do
    for part in getStructureFields (← getEnv) parts do
      unless attacks.any (·.breaks == parts ++ part) do
        throwError "no attack breaks {parts ++ part}"

run_meta
  let env ← getEnv
  let compared ← IO.FS.readFile "SoftwareChallengeTests/contract.json"
  for name in env.header.moduleData[(env.getModuleIdx? `SoftwareChallenge.Challenge).get!]!.constNames do
    if wasOriginallyTheorem env name && !compared.contains s!"\"{name}\"" then
      throwError "contract.json does not compare {name}"

run_meta
  let env ← getEnv
  let ofCompiler := fun name => (getAttributeImpl env name).toOption.any fun found =>
    (env.getModuleIdxFor? found.ref).any fun index => (`Lean.Compiler).isPrefixOf env.header.moduleNames[index.toNat]!
  let found := (((getAttributeNames env).filter ofCompiler).map toString).mergeSort
  let known := ["always_inline", "builtin_init", "cpass", "csimp", "export", "extern", "implemented_by", "init",
    "inline", "inline_if_reduce", "macro_inline", "never_extract", "noinline", "nospecialize", "specialize",
    "tagged_return", "unbox", "weak_specialize"]
  unless found == known do
    throwError s!"the attributes of Lean's compiler are no longer {known} but {found}. Judge each new one in `swapOf`"
