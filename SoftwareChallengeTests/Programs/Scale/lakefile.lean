import Lake
open Lake DSL

package «scale» where
  lintDriver := "software_challenge/lint"
  leanOptions := #[⟨`warn.sorry, false⟩]

require software_challenge from git "https://github.com/vincentqb/lean-software-challenge" @ "main"

target outsideO pkg : System.FilePath := do
  let headers ← inputDir (pkg.dir / "Scale") true (·.extension == some "h")
  let source := (← inputTextFile (pkg.dir / "Scale" / "Outside.c")).zipWith (fun source _ => source) headers
  buildO (pkg.buildDir / "outside.o") source #["-isystem", (← getLeanIncludeDir).toString] #["-fPIC", "-O2", "-Wall",
    "-Wextra", "-Wconversion", "-Wno-sign-conversion", "-Werror"] "cc"

@[default_target]
lean_lib «Scale» where
  roots := #[`Scale, `Scale.Outside, `Scale.Challenge]
  moreLinkObjs := #[outsideO]

@[default_target]
lean_exe «scale» where
  root := `Scale.Solution
