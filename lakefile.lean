import Lake
open Lean Lake DSL

package «software_challenge» where
  testDriver := "test"
  builtinLint := true
  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`linter.all, true⟩, ⟨`linter.missingDocs, false⟩]

@[default_target]
lean_lib «SoftwareChallenge» where
  globs := #[.andSubmodules `SoftwareChallenge]

@[default_target]
lean_exe «grade» where
  root := `SoftwareChallenge.Grade
  moreLinkArgs := #["-lleanshared", "-lInit_shared"]

@[default_target]
lean_exe «software_challenge_lint» where
  root := `SoftwareChallenge.Lint
  supportInterpreter := true
  moreLinkArgs := #["-lleanshared", "-lInit_shared"]

lean_lib «SoftwareChallengeTests» where globs := #[.andSubmodules `SoftwareChallengeTests]

def stepDir (pkg : Package) : System.FilePath := pkg.buildDir / "softwareChallenge"

def rootsNamed (pkg : Package) (last : String) : Array Name :=
  (pkg.leanLibs.flatMap (·.config.roots)).filter (·.getString! == last)

def rootNamed (pkg : Package) (last next : String) : FetchM Lake.Module := do
  let some mod := (rootsNamed pkg last)[0]?.bind pkg.findModule? | error s!"{pkg.relConfigFile}: no lean_lib of \
    {pkg.baseName} has a root module named {last}, so `{next}` has no {last} to judge. Add one to the roots of a \
    lean_lib, as Examples/ConstantFolding does, then run `{next}`."
  return mod

def closureOf (roots : Array Lake.Module) : FetchM (Array Lake.Module) :=
  roots.flatMapM fun root => return (← (← root.transImports.fetch).await).push root

def packageClosure (pkg : Package) (roots : Array Lake.Module) : FetchM (Array Lake.Module) := do
  let mut found := #[]
  for mod in ← closureOf roots do
    if mod.pkg.keyName == pkg.keyName && !found.any (·.name == mod.name) then found := found.push mod
  return found

def challengeOf? (dep : Package) : Option Lake.Module :=
  if dep.config.lintDriver == "software_challenge/lint" then (rootsNamed dep "Challenge")[0]?.bind dep.findModule?
  else none

def planOf (pkg : Package) (challenge main : Lake.Module) (modules : Array Lake.Module) : FetchM Json := do
  let source := fun (mod : Lake.Module) => Json.mkObj [("module", toJson mod.name), ("file", mod.relLeanFile.toString)]
  let required := (← getWorkspace).packages.filter (!·.isRoot)
  let worlds ← required.filterMapM fun dep => do
    let some root := challengeOf? dep | return none
    return ((← closureOf #[root]).find? (·.name == root.name.getPrefix ++ `World)).map (·.name, dep.baseName)
  let packages ← required.mapM fun dep => do
    return Json.mkObj [("name", toJson dep.baseName), ("real", (← IO.FS.realPath dep.dir).toString),
      ("scope", dep.scope), ("manifestFile", dep.relManifestFile.toString),
      ("configFile", dep.relConfigFile.toString)]
  return Json.mkObj [("packageDir", (← IO.FS.realPath pkg.dir).toString), ("stepDir", (stepDir pkg).toString),
    ("challenge", source challenge), ("main", toJson main.name), ("modules", toJson (modules.map source)),
    ("packages", toJson packages), ("worlds", toJson worlds)]

def stepProcess (pkg : Package) (step : String) (plan : Json) (exe : System.FilePath)
    (env : Array (String × Option String)) : IO IO.Process.SpawnArgs := do
  IO.FS.createDirAll (stepDir pkg)
  IO.FS.writeFile (stepDir pkg / s!"{step}.json") plan.pretty
  return { cmd := exe.toString, args := #[step, (stepDir pkg / s!"{step}.json").toString], cwd := pkg.dir, env }

def programOf (pkg : Package) (challenge : Lake.Module) : FetchM Lake.Module := do
  let world := challenge.name.getPrefix ++ `World
  let main := challenge.name.getPrefix ++ `Main
  let #[exe] := pkg.leanExes | error s!"{pkg.relConfigFile}: package {pkg.baseName} has {pkg.leanExes.size} lean_exe \
    targets, so no one program runs the holes. Declare exactly one, `lean_exe «{pkg.baseName}» where root := `{main}`, \
    as Examples/ConstantFolding does, then run `lake lint`."
  unless exe.root.name == main do error s!"{pkg.relConfigFile}: lean_exe {exe.name} has root {exe.root.name}, so \
    its main is not the owner's {main}. Set `root := `{main}`, as Examples/ConstantFolding does, then run `lake lint`."
  let moved := (pkg.leanLibs.filter (·.config.srcDir.toString != ".")).map (s!"lean_lib {·.name} sets srcDir") ++
    (pkg.leanExes.filter (·.config.srcDir.toString != ".")).map (s!"lean_exe {·.name} sets srcDir")
  unless moved.isEmpty do error s!"{pkg.relConfigFile}: {", ".intercalate moved.toList}, so the files of their \
    modules are not where `lake exe grade` tells the agent's files from the owner's. Delete srcDir from them, and set \
    it on the package alone if need be, then run `lake lint`."
  for dep in (← getWorkspace).packages.filter (!·.isRoot) do
    if let some name := #[challenge.name, world, main].find? dep.isBuildableModule then
      error s!"{pkg.relConfigFile}: package {dep.baseName} also provides module {name}, so `lake lint` and `lake \
        comparator` may judge its {name} in place of {pkg.baseName}'s. Put the modules of {pkg.baseName} under a \
        prefix P that no required package uses, as P/Challenge.lean, P/World.lean, P/Solution.lean, P/Solution/ and \
        P/Main.lean, then run `lake lint`."
  let packages := (← getWorkspace).packages
  for owner in packages do
    for lib in owner.leanLibs do
      if let some other := packages.find? fun other =>
          other.keyName != owner.keyName && other.leanLibs.any (·.name == lib.name) then
        error s!"{pkg.relConfigFile}: packages {owner.baseName} and {other.baseName} both have a lean_lib named \
          {lib.name}, so Lake takes them for one library and may build, load or link the code of only one of them. \
          Give one of them a name that no other package uses, then run `lake lint`."
  return exe.root

script lint args do
  let pkg ← getRootPackage
  let step := if args == ["statement"] then "statement" else "lint"
  let ws ← getWorkspace
  let (plan, exe) ← { ws with lakeEnv.restoreAllArtifacts? := some true }.runBuild do
    let challenge ← rootNamed pkg "Challenge" "lake lint"
    let main ← programOf pkg challenge
    let roots := if step == "statement" then #[challenge] else #[challenge, main]
    let plan ← planOf pkg challenge main (← packageClosure pkg roots)
    let built ← roots.mapM fun (mod : Lake.Module) => return (← mod.olean.fetch).map fun _ => ()
    return ((← software_challenge_lint.fetch).add (Job.mixArray built)).map fun exe => (plan, exe)
  (← IO.Process.spawn (← stepProcess pkg step plan exe (← getAugmentedEnv))).wait

script test args do
  let pkg ← getRootPackage
  runBuild do
    let some suite ← findModule? `SoftwareChallengeTests | error "SoftwareChallengeTests is missing"
    return (((← suite.irArts.fetch).mix (← software_challenge_lint.fetch))).mix (← grade.fetch)
  (← IO.Process.spawn { cmd := (← getLean).toString, cwd := pkg.dir, env := ← getAugmentedEnv
                        args := #["--run", (pkg.dir / "SoftwareChallengeTests.lean").toString] ++ args.toArray }).wait
