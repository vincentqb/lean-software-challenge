import Lake
open Lake DSL

package «scale» where
  lintDriver := "software_challenge/lint"
  leanOptions := #[⟨`warn.sorry, false⟩]

require software_challenge from git "https://github.com/vincentqb/lean-software-challenge" @ "main"

target outsideO pkg : System.FilePath := do
  let sources ← inputDir (pkg.dir / "Scale") true (·.extension matches some "c" | some "h")
  buildO (pkg.buildDir / "outside.o") (sources.map fun _ => pkg.dir / "Scale" / "Outside.c")
    #["-isystem", (← getLeanIncludeDir).toString]
    #["-fPIC", "-O2", "-Wall", "-Wextra", "-Wconversion", "-Wno-sign-conversion", "-Werror"]

@[default_target]
lean_lib «Scale» where
  roots := #[`Scale, `Scale.Outside, `Scale.Challenge]
  moreLinkObjs := #[outsideO]

@[default_target]
lean_exe «scale» where
  root := `Scale.Solution
