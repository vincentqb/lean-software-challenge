import Lake
open Lean Lake DSL

package «constant_folding» where
  lintDriver := "software_challenge/lint"
  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`weak.linter.concreteInstances, false⟩]

require software_challenge from git "https://github.com/vincentqb/lean-software-challenge" @ "main"

target nativeO pkg : System.FilePath := do
  let headers ← inputDir (pkg.dir / "ConstantFolding") true (·.extension == some "h")
  buildLeanO (pkg.buildDir / "native" / "native.o")
    ((← inputTextFile (pkg.dir / "ConstantFolding" / "World.c")).zipWith (fun source _ => source) headers)

lean_lib «ConstantFolding»

lean_lib «ConstantFoldingWorld» where
  roots := #[`ConstantFolding.World]
  precompileModules := true
  moreLinkObjs := #[nativeO]

@[default_target]
lean_lib «ConstantFoldingChallenge» where
  roots := #[`ConstantFolding.Challenge]
  leanOptions := #[⟨`warn.sorry, false⟩]

@[default_target]
lean_exe «constant_folding» where
  root := `ConstantFolding.Main
