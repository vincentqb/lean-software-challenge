import Lake
open Lake DSL

package «coverage» where
  lintDriver := "software_challenge/lint"

require «succ» from "succ"

require software_challenge from git "https://github.com/vincentqb/lean-software-challenge" @ "main"

target outsideO pkg : System.FilePath := do
  buildLeanO (pkg.buildDir / "outside.o") (← inputTextFile (pkg.dir / "Coverage" / "Outside.c"))

@[default_target]
lean_lib «Coverage» where
  roots := #[`Coverage, `Coverage.Outside, `Coverage.Challenge]
  moreLinkObjs := #[outsideO]

@[default_target]
lean_exe «coverage» where
  root := `Coverage.Solution
