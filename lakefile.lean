import Lake
open Lean Lake DSL

package «software_challenge» where
  builtinLint := true
  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`linter.all, true⟩, ⟨`linter.missingDocs, false⟩,
    ⟨`warn.sorry, false⟩]
  moreLinkArgs := #["-lleanshared", "-lInit_shared"]

@[default_target]
lean_lib «SoftwareChallenge» where
  roots := #[`SoftwareChallenge.Challenge, `SoftwareChallenge.Solution, `SoftwareChallenge.Shell]
  globs := #[.submodules `SoftwareChallenge]

@[default_target]
lean_exe «software_challenge_lint» where
  root := `SoftwareChallenge.Lint

lean_lib «SoftwareChallengeTests»

@[test_driver]
lean_exe «software_challenge_tests» where root := `SoftwareChallengeTests

def stepDir (pkg : Package) : System.FilePath := pkg.buildDir / "softwareChallenge"

def challengeOf (pkg : Package) : FetchM Lake.Module := do
  let found := (pkg.leanLibs.flatMap (·.rootModules)).filter (·.name.getString! == "Challenge")
  let #[challenge] := found | error s!"{pkg.relConfigFile}: the lean_libs of {pkg.baseName} have {found.size} root \
    modules named Challenge, {(found.map (·.name)).toList}, where `lake lint` judges exactly one. Keep or add one, as \
    SoftwareChallengeTests/Programs/Drain of software_challenge does, then run `lake lint`. [promised]"
  return challenge

def prepared (pkg : Package) : FetchM (Job System.FilePath) := do
  let challenge ← challengeOf pkg
  let solution := challenge.name.getPrefix ++ `Solution
  let some program := pkg.leanExes.find? (·.root.name == solution) | error s!"{pkg.relConfigFile}: no lean_exe of \
    {pkg.baseName} has root {solution}, so no program runs what it proves. Declare `lean_exe «{pkg.baseName}» where \
    root := `{solution}`, as SoftwareChallengeTests/Programs/Drain of software_challenge does, then run `lake lint`. \
    [promised]"
  let found ← #[challenge, program.root].flatMapM fun root => return (← (← root.transImports.fetch).await).push root
  let owned := (found.filter (·.pkg.keyName == pkg.keyName)).toList.eraseDups
  let packages := ((← getWorkspace).packages.filter (!·.isRoot)).map (·.baseName)
  let built := (← challenge.olean.fetch).mix (← program.exe.fetch)
  let plan ← withRegisterJob s!"{pkg.baseName}:program" do
    (← program.root.linkInfoExport.fetch).mapM fun { objs, libs, args } => do
    let file := stepDir pkg / nameToSharedLib "program"
    let linked ← buildLeanSharedLibSync "program" file objs libs args (linkDeps := true)
    IO.FS.writeFile (stepDir pkg / "plan.json") (Json.mkObj [("challenge", toJson challenge.name),
      ("files", toJson (owned.map fun mod => (mod.name, mod.relLeanFile))), ("packages", toJson packages),
      ("library", toJson linked.path), ("program", toJson program.file)]).pretty
  return (← software_challenge_lint.fetch).add (built.mix plan)

script lint do
  let pkg ← getRootPackage
  let exe ← { (← getWorkspace) with lakeEnv.restoreAllArtifacts? := some true }.runBuild (prepared pkg)
  let dir ← IO.FS.realPath (stepDir pkg)
  let env := (← getAugmentedEnv).push ("TMPDIR", some dir.toString)
  (← IO.Process.spawn { cmd := exe.toString, args := #[dir.toString], env }).wait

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
  let challenge ← runBuild (return .pure (← challengeOf pkg))
  let agents := fun (name : String) => (challenge.relLeanFile.withFileName name).toString
  let changed ← git #["diff", "--name-only", owners, "--", s!":(exclude){agents "Solution.lean"}",
    s!":(exclude){agents "Solution"}"]
  unless changed.isEmpty do error s!"refused: this commit differs from {owners} in\n{changed}while the agent writes \
    only {agents "Solution.lean"} and files under {agents "Solution"}/. Move new code there, take every other file \
    from {owners}, {again}. [promised]"
  unless (← try lint [] catch _ => pure 1) == 0 do
    error s!"refused: `lake lint` fails, as printed above. Fix each problem as it says, {again}."
  let config := (stepDir pkg / "solver.json").toString
  let comparator ← IO.Process.spawn { cmd := (← getLake).toString, args := #["comparator", "--config", config] }
  unless (← comparator.wait) == 0 do error s!"refused: `lake comparator` fails, as printed above. Fix it in the \
    agent's files, or on this machine, where its sandbox needs `bwrap` and sees no required package that lies outside \
    this one under /home, /root, /run, /tmp or /var, {again}. [proved]"
  IO.println s!"accepted: this commit proves every target that {owners} states of its program."
  return 0
