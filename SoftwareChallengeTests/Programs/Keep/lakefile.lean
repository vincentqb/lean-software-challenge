import Lake
open Lake DSL

package «keep» where
  lintDriver := "software_challenge/lint"

require software_challenge from git "https://github.com/vincentqb/lean-software-challenge" @ "main"

target outsideO pkg : System.FilePath := do
  let headers ← inputDir (pkg.dir / "Keep") true (·.extension == some "h")
  let source := (← inputTextFile (pkg.dir / "Keep" / "Outside.c")).zipWith (fun source _ => source) headers
  buildO (pkg.buildDir / "outside.o") source #["-I", (← getLeanIncludeDir).toString, "-fPIC"] #[] "cc"

@[default_target]
lean_lib «Keep» where
  roots := #[`Keep, `Keep.Outside, `Keep.Challenge]
  moreLinkObjs := #[outsideO]
  leanOptions := #[⟨`warn.sorry, false⟩]

@[default_target]
lean_exe «keep» where
  root := `Keep.Solution
