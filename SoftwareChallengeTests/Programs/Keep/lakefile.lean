import Lake
open Lake DSL

package «keep» where
  lintDriver := "software_challenge/lint"
  leanOptions := #[⟨`warn.sorry, false⟩]

require software_challenge from git "https://github.com/vincentqb/lean-software-challenge" @ "main"

target outsideO pkg : System.FilePath := do
  let sources ← inputDir (pkg.dir / "Keep") true (·.extension matches some "c" | some "h")
  buildO (pkg.buildDir / "outside.o") (sources.map fun _ => pkg.dir / "Keep" / "Outside.c")
    #["-isystem", (← getLeanIncludeDir).toString]
    #["-fPIC", "-O2", "-Wall", "-Wextra", "-Wconversion", "-Wno-sign-conversion", "-Werror"]

@[default_target]
lean_lib «Keep» where
  roots := #[`Keep, `Keep.Outside, `Keep.Challenge]
  moreLinkObjs := #[outsideO]

@[default_target]
lean_exe «keep» where
  root := `Keep.Solution
