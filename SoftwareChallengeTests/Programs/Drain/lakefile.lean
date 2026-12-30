import Lake
open Lake DSL

package «drain» where
  lintDriver := "software_challenge/lint"
  leanOptions := #[⟨`warn.sorry, false⟩]

require software_challenge from git "https://github.com/vincentqb/lean-software-challenge" @ "main"

target outsideO pkg : System.FilePath := do
  let headers ← inputDir (pkg.dir / "Drain") true (·.extension == some "h")
  let source := (← inputTextFile (pkg.dir / "Drain" / "Outside.c")).zipWith (fun source _ => source) headers
  buildO (pkg.buildDir / "outside.o") source #["-isystem", (← getLeanIncludeDir).toString] #["-fPIC", "-O2", "-Wall",
    "-Wextra", "-Wconversion", "-Wno-sign-conversion", "-Werror"] "cc"

@[default_target]
lean_lib «Drain» where
  roots := #[`Drain, `Drain.Outside, `Drain.Challenge]
  moreLinkObjs := #[outsideO]

@[default_target]
lean_exe «drain» where
  root := `Drain.Solution
