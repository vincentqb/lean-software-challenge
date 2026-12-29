import Lake
open Lake DSL

package «join» where
  lintDriver := "software_challenge/lint"

require software_challenge from git "https://github.com/vincentqb/lean-software-challenge" @ "main"

@[default_target]
lean_lib «Join» where
  roots := #[`Join, `Join.Outside, `Join.Challenge]
  leanOptions := #[⟨`warn.sorry, false⟩]

@[default_target]
lean_exe «join» where
  root := `Join.Solution
