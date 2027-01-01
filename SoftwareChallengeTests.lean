module

import SoftwareChallengeTests.Attacks
import SoftwareChallengeTests.Messages
import SoftwareChallengeTests.Programs
import SoftwareChallengeTests.Proofs
import SoftwareChallengeTests.Source

namespace SoftwareChallengeTests

def runAll (words : List String) (root : System.FilePath) (checks : List Check) : IO UInt32 := do
  let running ← (checks.filter fun (name, _) => words.all (name.contains ·)).mapM fun (name, check) => IO.asTask do
    try
      check root
      IO.println s!"held {name}"
      return true
    catch failure =>
      IO.println s!"FAILED {name}: {failure}"
      return false
  let held ← running.mapM fun task => IO.ofExcept task.get
  IO.println s!"{held.count true} of {held.length} checks held"
  return if held.contains false || held.isEmpty then 1 else 0

def checks : List Check :=
  messages.map (fun message => (s!"message {message.name}", message.run)) ++
  [("contract", fun root => compare (root / "lsc") "SoftwareChallengeTests/contract.json"),
    ("proofs", fun root => lake (root / "lsc") "build SoftwareChallengeTests.Proofs"),
    ("cache", cacheRun), ("shell", shellRun), ("stopped", stoppedRun), ("untraced", untracedRun),
    ("grade", gradeRun)] ++
  programs.map (fun program => (s!"program {program.name}", program.run)) ++
  attacks.map (fun attack => (s!"attack {attack.name} breaks {attack.breaks}", attack.run)) ++
  [(s!"program {slow.name}", slow.run)]

def runAlone (root : System.FilePath) (args : List String) : IO UInt32 := do
  if ← root.pathExists then IO.FS.removeDirAll root
  IO.FS.createDirAll root
  let kept := ((← System.FilePath.readDir "/").map (·.fileName)).filter (!["dev", "proc", "tmp"].contains ·)
  let options := kept.flatMap (fun name => #["--ro-bind", s!"/{name}", s!"/{name}"]) ++ #["--dev-bind", "/dev", "/dev",
    "--proc", "/proc", "--tmpfs", "/tmp", "--bind", root.toString, root.toString, "--unshare-pid", "--die-with-parent"]
  let child ← IO.Process.spawn { cmd := "bwrap", args := options.push (← IO.appPath).toString ++ args
                                 env := #[("LSC_ALONE", some "")] }
  child.wait

public def _root_.main (args : List String) : IO UInt32 := do
  let lsc ← IO.currentDir
  let root := lsc / ".lake" / "build" / "tests"
  if (← IO.getEnv "LSC_ALONE").isNone then return ← runAlone root args
  copyTree lsc (root / "lsc")
  git (root / "lsc") ["init -q", "add -A", "commit -q -m lsc"]
  lake (root / "lsc") library
  let unchanged := [("source", fun _ => sourceRun lsc), ("imports", importsRun)] ++ checks
  let "mutants" :: words := args | runAll args root unchanged
  unless (← runAll [] root unchanged) == 0 do return 1
  runAll words root ((← mutants lsc).map fun (name, mutate) => (name, mutantRun checks name mutate))

end SoftwareChallengeTests
