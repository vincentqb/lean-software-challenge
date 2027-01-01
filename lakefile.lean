import Lake
open Lean Lake DSL

package «software_challenge» where
  builtinLint := true
  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`linter.all, true⟩, ⟨`linter.missingDocs, false⟩,
    ⟨`warn.sorry, false⟩]

target outsideO pkg : System.FilePath := do
  buildO (pkg.buildDir / "outside.o") (← inputTextFile (pkg.dir / "SoftwareChallenge" / "Outside.c"))
    #["-isystem", (← getLeanIncludeDir).toString] #["-fPIC", "-O2", "-Wall", "-Wextra", "-Werror"]

@[default_target]
lean_lib «SoftwareChallenge» where
  moreLinkObjs := #[outsideO]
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
  let #[challenge] := found | error s!"{pkg.relConfigFile}: its lean_libs have {found.size} roots named Challenge. \
    Declare exactly one. [promised]"
  let solution := challenge.name.getPrefix ++ `Solution
  let some program := pkg.leanExes.find? (·.root.name == solution)
    | error s!"{pkg.relConfigFile}: no lean_exe has root {solution}. Declare one. [promised]"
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
        buildLeanSharedLibSync "program" library objs libs args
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
  let usage := "Run `lake run grade [--prod] <owner's commit>` on a later commit of the agent. `--prod` adds Lean's \
    sandbox, `bwrap`, and its other proof checkers."
  let (prod, commits) := args.partition (· == "--prod")
  let [owners] := commits | error usage
  let pkg ← getRootPackage
  let git := fun args => IO.Process.run { cmd := "git", args }
  for used in (← getWorkspace).packages do
    let dirty ← IO.Process.run { cmd := "git", args := #["status", "--short", "--untracked-files"], cwd := used.dir }
    unless dirty.isEmpty do error s!"not committed in {used.dir}:\n{dirty}"
  if (← git #["rev-list", s!"{owners}..HEAD", "--"]).isEmpty then error s!"{owners} contains this commit. {usage}"
  let (_, program) ← challengeAndProgram pkg
  let solution := program.root.relLeanFile.withExtension ""
  let ignored ← git #["ls-files", "--others", "--", s!"{solution}.lean", s!"{solution}"]
  unless ignored.isEmpty do error s!"not committed, and ignored by git:\n{ignored}"
  let changed ← git #["diff", "--name-only", owners, "--", s!":(exclude){solution}.lean", s!":(exclude){solution}"]
  unless changed.isEmpty do error s!"changed since {owners}, outside {solution}.lean and {solution}/:\n{changed}\
    Move new code there, and take back the rest. [promised]"
  unless (← lint []) == 0 do return 1
  let config := (lintDir pkg / "solver.json").toString
  let args := #["comparator", "--config", config, if prod.isEmpty then "--inadvisably-no-sandbox" else "--paranoid"]
  let comparator ← IO.Process.spawn { cmd := (← getLake).toString, args }
  unless (← comparator.wait) == 0 do error "`lake comparator` fails. With `--prod` it needs `bwrap`, and no required \
    package under /home, /root, /run, /tmp or /var. [proved]"
  IO.println s!"accepted, by the promise of {← git #["log", "-1", "--format=%h, %an: %s", owners]}"
  return 0
