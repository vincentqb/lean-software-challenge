import Lake
open Lean Lake DSL

package «constant_folding» where
  lintDriver := "software_challenge/lint"
  leanOptions := #[⟨`autoImplicit, false⟩]

require software_challenge from git "https://github.com/vincentqb/lean-software-challenge" @ "main"

input_file nativeC where
  path := "World/native.c"
  text := true

target nativeO pkg : System.FilePath := do
  buildLeanO (pkg.buildDir / "native" / "native.o") (← nativeC.fetch)

lean_lib «World» where
  precompileModules := true
  moreLinkObjs := #[nativeO]

lean_lib «ConstantFolding» where
  roots := #[`ConstantFolding.Expr]

@[default_target]
lean_lib «Challenge» where
  leanOptions := #[⟨`warn.sorry, false⟩]

lean_lib «Solution» where
  globs := #[.andSubmodules `Solution]

@[default_target]
lean_exe «constant_folding» where
  root := `Main
