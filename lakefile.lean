import Lake
open Lean Lake DSL

package «software_challenge» where
  builtinLint := true
  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`linter.all, true⟩, ⟨`linter.missingDocs, false⟩,
    ⟨`warn.sorry, false⟩]

@[default_target]
lean_lib «SoftwareChallenge» where
  roots := #[`SoftwareChallenge.Challenge, `SoftwareChallenge.Solution, `SoftwareChallenge.Shell]
  globs := #[.submodules `SoftwareChallenge]

@[default_target]
lean_exe «software_challenge_lint» where
  root := `SoftwareChallenge.Lint
  moreLinkArgs := #["-lleanshared", "-lInit_shared"]

lean_lib «SoftwareChallengeTests»

@[test_driver]
lean_exe «software_challenge_tests» where root := `SoftwareChallengeTests

def lintDir (pkg : Package) : System.FilePath := pkg.buildDir / "softwareChallenge"

def challengeAndProgram (pkg : Package) : IO (Lake.Module × LeanExe) := do
  let found := (pkg.leanLibs.flatMap (·.rootModules)).filter (·.name.getString! == "Challenge")
  let #[challenge] := found | error s!"{pkg.relConfigFile}: the lean_libs of {pkg.baseName} have {found.size} root \
    modules named Challenge, {(found.map (·.name)).toList}, where `lake lint` judges exactly one. Keep or add one, as \
    SoftwareChallengeTests/Programs/Drain of software_challenge does, then run `lake lint`. [promised]"
  let solution := challenge.name.getPrefix ++ `Solution
  let some program := pkg.leanExes.find? (·.root.name == solution) | error s!"{pkg.relConfigFile}: no lean_exe of \
    {pkg.baseName} has root {solution}, so no program runs what it proves. Declare `lean_exe «{pkg.baseName}» where \
    root := `{solution}`, as SoftwareChallengeTests/Programs/Drain of software_challenge does, then run `lake lint`. \
    [promised]"
  return (challenge, program)

script lint do
  let pkg ← getRootPackage
  let (challenge, program) ← challengeAndProgram pkg
  let dir := lintDir pkg
  let library := dir / nameToSharedLib "program"
  let workspace ← getWorkspace
  let (judge, imports) ← { workspace with lakeEnv.restoreAllArtifacts? := some true }.runBuild do
    let imports := (← (← challenge.transImports.fetch).await) ++ (← (← program.root.transImports.fetch).await)
    let built := (← challenge.olean.fetch).mix (← program.exe.fetch)
    let linked ← withRegisterJob s!"{pkg.baseName}:program" do
      (← program.root.linkInfoExport.fetch).mapM fun { objs, libs, args } =>
        buildLeanSharedLibSync "program" library objs libs args (linkDeps := true)
    return (← software_challenge_lint.fetch).map (·, imports) |>.add (built.mix linked)
  let files := ((imports ++ #[challenge, program.root]).filter (·.pkg == pkg)).toList.map fun mod =>
    (toString mod, toJson mod.relLeanFile)
  let packages := (workspace.packages.filter (!·.isRoot)).map (·.baseName)
  IO.FS.writeFile (dir / "plan.json") (Json.mkObj [("challenge", toJson challenge.name),
    ("solution", toJson program.root.name), ("files", .mkObj files), ("packages", toJson packages),
    ("library", toJson library), ("program", toJson program.file)]).pretty
  let env := (← getAugmentedEnv).push ("TMPDIR", some dir.toString)
  (← IO.Process.spawn { cmd := judge.toString, args := #[dir.toString], env }).wait

script grade args do
  let usage := "check out a later commit of the agent, an empty one if its files need no change, then run `lake run \
    grade <commit>` with the owner's"
  let [owners] := args | error s!"usage: {usage}"
  let pkg ← getRootPackage
  let again := s!"commit, then run `lake run grade {owners}`"
  let git := fun args => IO.Process.run { cmd := "git", args }
  let dirty ← git #["status", "--short", "--untracked-files"]
  unless dirty.isEmpty do error s!"cannot judge: these changes are not committed:\n{dirty}Drop them, have the owner \
    commit them or list them in .gitignore, or {again}."
  if (← git #["rev-list", s!"{owners}..HEAD", "--"]).isEmpty then error s!"cannot judge: {owners} \
    contains this commit, so what it changes in the owner's files would not show. To judge, {usage}."
  let (_, program) ← challengeAndProgram pkg
  let solution := program.root.relLeanFile.withExtension ""
  let changed ← git #["diff", "--name-only", owners, "--", s!":(exclude){solution}.lean", s!":(exclude){solution}"]
  unless changed.isEmpty do error s!"refused: this commit differs from {owners} in\n{changed}while the agent writes \
    only {solution}.lean and files under {solution}/. Move new code there, take every other file from {owners}, \
    {again}. [promised]"
  unless (← lint []) == 0 do
    error s!"refused: `lake lint` fails, as printed above. Fix each problem as it says, {again}."
  let config := (lintDir pkg / "solver.json").toString
  let comparator ← IO.Process.spawn { cmd := (← getLake).toString, args := #["comparator", "--config", config] }
  unless (← comparator.wait) == 0 do error s!"refused: `lake comparator` fails, as printed above. Fix it in the \
    agent's files, or on this machine, where its sandbox needs `bwrap` and sees no required package that lies outside \
    this one under /home, /root, /run, /tmp or /var, {again}. [proved]"
  IO.println s!"accepted: this commit proves every target that {owners} states of its program."
  return 0
