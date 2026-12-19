import Lake
open Lean Lake DSL

package «constant_folding» where
  lintDriver := "software_challenge/lint"
  leanOptions := #[⟨`autoImplicit, false⟩]

require software_challenge from git "https://github.com/vincentqb/lean-software-challenge" @ "main"

input_file nativeC where
  path := "ConstantFolding/World.c"
  text := true

target nativeO pkg : System.FilePath := do
  buildLeanO (pkg.buildDir / "native" / "native.o") (← nativeC.fetch)

lean_lib «ConstantFolding» where
  roots := #[`ConstantFolding]

lean_lib «ConstantFoldingWorld» where
  roots := #[`ConstantFolding.World]
  precompileModules := true
  moreLinkObjs := #[nativeO]

@[default_target]
lean_lib «ConstantFoldingChallenge» where
  roots := #[`ConstantFolding.Challenge]
  leanOptions := #[⟨`warn.sorry, false⟩]

lean_lib «ConstantFoldingSolution» where
  roots := #[`ConstantFolding.Solution]
  globs := #[.andSubmodules `ConstantFolding.Solution]

@[default_target]
lean_exe «constant_folding» where
  root := `ConstantFolding.Main
