import Lake
import Lake.Load.Manifest
open Lean Lake DSL

package «software_challenge» where
  testDriver := "test"
  builtinLint := true
  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`linter.all, true⟩, ⟨`linter.missingDocs, false⟩]

@[default_target]
lean_lib «SoftwareChallenge» where
  roots := #[`SoftwareChallenge, `SoftwareChallengeRun]
  globs := #[.andSubmodules `SoftwareChallenge, .one `SoftwareChallengeRun]

@[default_target]
lean_exe «grade» where root := `SoftwareChallenge.Grade

lean_lib «SoftwareChallengeTests» where globs := #[.andSubmodules `SoftwareChallengeTests]

def runner : System.FilePath := __dir__ / "SoftwareChallengeRun.lean"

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

def gradedOnly (pkg : Package) (roots : Array Lake.Module) : FetchM Unit := do
  let used ← closureOf roots
  for dep in (← getWorkspace).packages do
    let some root := challengeOf? dep | continue
    let mains := dep.leanExes.map (·.root)
    let graded ← closureOf (#[root] ++ mains)
    if let some mod := used.find? fun mod => mod.pkg.keyName == dep.keyName && !graded.any (·.name == mod.name) then
      error s!"{pkg.relConfigFile}: {pkg.baseName} imports {mod.name} of package {dep.baseName}, which neither \
        {root.name} nor {", ".intercalate (mains.map (toString ·.name)).toList} imports, so no grade of {dep.baseName} \
        judges it. Import only modules of {dep.baseName} that they import, then run `lake lint`."

def planOf (pkg : Package) (challenge main : Lake.Module) (modules : Array Lake.Module) : FetchM Json := do
  let source := fun (mod : Lake.Module) => Json.mkObj [("module", toJson mod.name), ("file", mod.relLeanFile.toString)]
  let overridden ← Manifest.tryLoadEntries (← getWorkspace).packageOverridesFile
  let required := (← getWorkspace).packages.filter (!·.isRoot)
  let worlds ← required.filterMapM fun dep => do
    let some root := challengeOf? dep | return none
    return ((← closureOf #[root]).find? (·.name == root.name.getPrefix ++ `World)).map (·.name, dep.baseName)
  let packages ← required.mapM fun dep => do
    return Json.mkObj [("name", toJson dep.baseName), ("real", (← IO.FS.realPath dep.dir).toString),
      ("overridden", overridden.any (·.name == dep.baseName)), ("scope", dep.scope),
      ("manifestFile", dep.relManifestFile.toString), ("configFile", dep.relConfigFile.toString)]
  return Json.mkObj [("packageDir", (← IO.FS.realPath pkg.dir).toString), ("stepDir", (stepDir pkg).toString),
    ("challenge", source challenge), ("main", toJson main.name), ("modules", toJson (modules.map source)),
    ("packages", toJson packages), ("worlds", toJson worlds)]

def stepsJob : FetchM (Job Unit) := do
  let some steps ← findModule? `SoftwareChallenge.Steps | error "SoftwareChallenge.Steps is not in the workspace, \
    so no step can run. Require software_challenge in lakefile.lean, then run `lake build`."
  return (← steps.irArts.fetch).map fun _ => ()

def stepProcess (pkg : Package) (step : String) (plan : Json) (lean : System.FilePath)
    (env : Array (String × Option String)) : IO IO.Process.SpawnArgs := do
  IO.FS.createDirAll (stepDir pkg)
  IO.FS.writeFile (stepDir pkg / s!"{step}.json") plan.pretty
  return { cmd := lean.toString, args := #["--run", runner.toString, step, (stepDir pkg / s!"{step}.json").toString]
           cwd := pkg.dir, env }

def routesOf (config : LeanConfig) (precompiled : Bool) : Array String :=
  ((#[("moreLinkObjs", !config.moreLinkObjs.isEmpty), ("moreLinkLibs", !config.moreLinkLibs.isEmpty),
    ("moreLinkArgs", !config.moreLinkArgs.isEmpty), ("weakLinkArgs", !config.weakLinkArgs.isEmpty),
    ("dynlibs", !config.dynlibs.isEmpty), ("plugins", !config.plugins.isEmpty),
    ("moreLeanArgs", !config.moreLeanArgs.isEmpty), ("weakLeanArgs", !config.weakLeanArgs.isEmpty),
    ("moreLeancArgs", !config.moreLeancArgs.isEmpty), ("weakLeancArgs", !config.weakLeancArgs.isEmpty),
    ("precompileImports", config.precompileImports), ("precompileModules", precompiled)]).filter (·.2)).map (·.1)

def routes (pkg : Package) (world : Name) : Array String :=
  (pkg.leanLibs.flatMap fun lib => (routesOf lib.config.toLeanConfig lib.config.precompileModules).filterMap fun field =>
    if lib.config.roots == #[world] && ["moreLinkObjs", "precompileModules"].contains field then none
    else some s!"lean_lib {lib.name} sets {field}") ++
  (pkg.leanExes.flatMap fun exe => (routesOf exe.config.toLeanConfig false).map (s!"lean_exe {exe.name} sets {·}")) ++
  (routesOf pkg.config.toLeanConfig pkg.config.precompileModules).map (s!"package {pkg.baseName} sets {·}") ++
  pkg.externLibs.map (s!"extern_lib {·.name} links a library")

def programOf (pkg : Package) (challenge : Lake.Module) : FetchM Lake.Module := do
  let world := challenge.name.getPrefix ++ `World
  let unlisted := routes pkg world
  unless unlisted.isEmpty do error s!"{pkg.relConfigFile}: {", ".intercalate unlisted.toList}, so native code enters \
    the build or the program outside {world}, where no world claim describes it. Delete them, and link native code \
    only by `moreLinkObjs` of the lean_lib with `roots := #[`{world}]`, as Examples/ConstantFolding does, then run \
    `lake lint`."
  let cached ← (← getWorkspace).packages.filterM (·.isArtifactCacheWritable)
  unless cached.isEmpty do error s!"{pkg.relConfigFile}: Lake writes its artifact cache for \
    {", ".intercalate (cached.map (·.baseName.toString)).toList}, so the comparator's sandbox cannot build them and \
    grade cannot judge the solution. Delete `enableArtifactCache := true` from lakefile.lean, unset \
    LAKE_ARTIFACT_CACHE, and require dependencies that do not set it, then run `lake lint`."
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
      if (routesOf lib.config.toLeanConfig lib.config.precompileModules).isEmpty then continue
      if let some other := packages.find? fun other =>
          other.keyName != owner.keyName && other.leanLibs.any (·.name == lib.name) then
        error s!"{pkg.relConfigFile}: packages {owner.baseName} and {other.baseName} both have a lean_lib named \
          {lib.name}, and that of {owner.baseName} links native code, so Lake links the native code of only one of \
          them. Give it a name that no other package uses, then run `lake lint`."
  return exe.root

script lint args do
  let pkg ← getRootPackage
  let step := if args == ["statement"] then "statement" else "lint"
  let (plan, roots) ← runBuild do
    let challenge ← rootNamed pkg "Challenge" "lake lint"
    let main ← programOf pkg challenge
    let roots := if step == "statement" then #[challenge] else #[challenge, main]
    gradedOnly pkg roots
    let isAgent := fun (mod : Lake.Module) => (challenge.name.getPrefix ++ `Solution).isPrefixOf mod.name
    let readable ← (← closureOf roots).filterM fun mod => return (← closureOf #[mod]).all (!isAgent ·)
    let plan ← planOf pkg challenge main (← packageClosure pkg roots)
    let built ← readable.mapM fun mod => return (← mod.olean.fetch).map fun _ => ()
    return ((← stepsJob).mix (Job.mixArray built)).map fun _ => (plan, roots)
  let run := fun (step : String) => do
    (← IO.Process.spawn (← stepProcess pkg step plan (← getLean) (← getAugmentedEnv))).wait
  let read ← if step == "lint" then run "builds" else pure 0
  unless read == 0 do return read
  runBuild do return Job.mixArray (← roots.mapM fun mod => return (← mod.olean.fetch).map fun _ => ())
  run step

script test args do
  let pkg ← getRootPackage
  runBuild do
    let some suite ← findModule? `SoftwareChallengeTests.Suite | error "SoftwareChallengeTests.Suite is missing"
    let some run ← findModule? `SoftwareChallengeRun | error "SoftwareChallengeRun is missing"
    return (((← suite.irArts.fetch).mix (← run.irArts.fetch)).mix (← stepsJob)).mix ((← grade.fetch).map fun _ => ())
  (← IO.Process.spawn { cmd := (← getLean).toString, cwd := pkg.dir, env := ← getAugmentedEnv
                        args := #["--run", (pkg.dir / "SoftwareChallengeTests.lean").toString] ++ args.toArray }).wait
