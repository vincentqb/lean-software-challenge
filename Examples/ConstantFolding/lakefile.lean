import Lake
open Lean Lake DSL

package «constant_folding» where
  lintDriver := "software_challenge/lint"
  testDriver := "tests"
  leanOptions := #[⟨`autoImplicit, false⟩]

require software_challenge from git "https://github.com/vincentqb/lean-software-challenge" @ "main"

input_file nativeC where
  path := "ConstantFolding/native.c"
  text := true

target nativeO pkg : System.FilePath := do
  buildLeanO (pkg.buildDir / "native" / "native.o") (← nativeC.fetch)

@[default_target]
lean_lib «ConstantFolding» where
  roots := #[`ConstantFolding.Solution]
  globs := #[.submodules `ConstantFolding]
  moreLinkObjs := #[nativeO]

lean_lib «Challenge» where
  leanOptions := #[⟨`warn.sorry, false⟩]

@[default_target]
lean_exe «constant_folding» where
  root := `ConstantFolding.Main

lean_exe «tests» where
  root := `ConstantFolding.Tests

@[default_target]
target statement pkg : Unit := do
  return (← pkg.fetchFacetJob `softwareChallengeStatement).map (fun _ => ())
