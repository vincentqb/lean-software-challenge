module

public import SoftwareChallengeTests.Basic
import SoftwareChallenge.Contract
import SoftwareChallengeTests.Attacks

namespace SoftwareChallengeTests

def lineBudget : Nat := 1123

def proseBudget : Nat := 34

def filesIn (lsc : System.FilePath) (pattern : String) : IO (List String) := do
  let listed ← gitIn lsc #["ls-files", "--cached", "--others", "--exclude-standard", pattern]
  ((listed.output.splitOn "\n").filter (!·.isEmpty)).filterM fun file => (lsc / file).pathExists

def isLibrary (file : String) : Bool := !file.startsWith "SoftwareChallengeTests"

def linesOf (lsc : System.FilePath) (file : String) : IO (List String) := do
  return ((← IO.FS.readFile (lsc / file)).splitOn "\n").dropLast

def within (what : String) (budget : Nat) (name : String) (files : List (List String)) : Check Unit := do
  let lines := files.flatten.length
  unless lines == budget do
    throw s!"{what} has {lines} lines in place of {budget}. Delete what is not needed, set {name} in \
      SoftwareChallengeTests/Source.lean to what is left, then run `lake test`"

public def sourceRun (lsc : System.FilePath) : Check Unit := do
  let files ← filesIn lsc "*.lean"
  for file in files do
    for (line, number) in (← linesOf lsc file).zipIdx 1 do
      if line.length > 120 then throw s!"{file}:{number} has more than 120 columns. Break it, then run `lake test`"
      if ["--", "/-"].any (line.trimAscii.toString.startsWith ·) ||
          isLibrary file && [" -- ", "/- "].any (line.contains ·) then
        throw s!"{file}:{number} holds a comment. Say it in a name or a definition, then run `lake test`"
  within "the library" lineBudget "lineBudget" (← (files.filter isLibrary).mapM (linesOf lsc ·))
  within "the markdown" proseBudget "proseBudget" (← (← filesIn lsc "*.md").mapM (linesOf lsc ·))

public def importsRun (context : Context) : Check Unit := do
  let dir := context.dir "imports"
  copyTree context.lsc dir
  for roots in [#[], #["SoftwareChallengeTests"]] do
    discard <| step dir (#["build"] ++ roots) 0 []
    let shaken ← lakeIn dir (#["shake", "--keep-implied"] ++ roots)
    unless shaken.code == 0 do
      throw s!"some imports are unused or missing:\n{shaken.output}Change them as printed, then run `lake test`"

def printedBy (context : Context) (name text : String) : Check String := do
  let file := context.dir s!"{name}.lean"
  IO.FS.writeFile file text
  return (← lakeIn context.lsc #["env", "lean", file.toString]).output

public def contractRun (context : Context) : Check Unit := do
  let config := context.dir "contract.json"
  IO.FS.writeFile config "{\"challenge_module\": \"SoftwareChallenge.Challenge\", \"solution_module\": \
    \"SoftwareChallenge.Solution\", \"theorem_names\": [\"SoftwareChallenge.accepted_program_keeps_its_promise\", \
    \"SoftwareChallenge.accepted_laws_held_at_their_samples\", \
    \"SoftwareChallenge.nothing_is_proved_of_a_call_without_a_law\"], \"definition_names\": [], \
    \"permitted_axioms\": [\"propext\", \"Classical.choice\", \"Quot.sound\"]}"
  discard <| step context.lsc #["comparator", "--config", config.toString] 0 ["Your solution is okay!"]
  let printed ← printedBy context "Contract" "import Lean
import SoftwareChallenge.Contract

run_meta
  for parts in [``SoftwareChallenge.Package.Accepted, ``SoftwareChallenge.Package.Trusted] do
    for part in Lean.getStructureFields (← Lean.getEnv) parts do IO.println (parts ++ part)
"
  let broken := attacks.map fun attack => match attack.judgement with
    | .refused condition _ => toString condition
    | .accepted assumption => toString assumption
  let unbroken := ((printed.splitOn "\n").filter (!·.isEmpty)).filter (!broken.contains ·)
  unless unbroken == [toString ``SoftwareChallenge.Package.Trusted.nothingElseWrites] do
    throw s!"no attack breaks {unbroken}. For each, add an attack that does harm without it, or delete it, then run \
      `lake test`"

public def attributesRun (context : Context) : Check Unit := do
  let printed ← printedBy context "Attributes" "import Lean

run_meta
  let env ← Lean.getEnv
  let ofCompiler := fun name => (Lean.getAttributeImpl env name).toOption.any fun found =>
    (env.getModuleIdxFor? found.ref).any fun index => (`Lean.Compiler).isPrefixOf env.header.moduleNames[index.toNat]!
  IO.println (((Lean.getAttributeNames env).filter ofCompiler).map toString).mergeSort
"
  let known := ["always_inline", "builtin_init", "cpass", "csimp", "export", "extern", "implemented_by", "init",
    "inline", "inline_if_reduce", "macro_inline", "never_extract", "noinline", "nospecialize", "specialize",
    "tagged_return", "unbox", "weak_specialize"]
  unless printed == s!"{known}\n" do
    throw s!"the attributes of Lean's compiler are no longer {known}:\n{printed}For each new one that lets a \
      program run other code than it proves, add a condition to `swapOf` and an attack, then run `lake test`"

public structure Mutant where
  file : String
  line : Nat
  old : String
  new : String

def pieces (line separator : String) : List (String × String) :=
  let parts := line.splitOn separator
  ((List.range (parts.length - 1)).map fun index =>
    (separator.intercalate (parts.take (index + 1)), separator.intercalate (parts.drop (index + 1)))).filter
    fun (before, _) => (before.splitOn "\"").length % 2 == 1

def mutations (line : String) : List String :=
  let guarded := fun (opening closing constant : String) =>
    (pieces line opening).filterMap fun (before, after) => match after.splitOn closing with
      | condition :: rest@(_ :: _) => if condition.startsWith "let " then none else
        some (before ++ opening ++ constant ++ closing ++ closing.intercalate rest)
      | _ => none
  let never := fun (arrow opening closing : String) => match pieces line arrow, (pieces line " then").getLast? with
    | (before, _) :: _, some (whole, after) => if (before.splitOn "if let some ").length < 2 then [] else
      [s!"{before} := {opening}{whole.drop (before.length + arrow.length)}{closing}.filter fun _ => false then{after}"]
    | _, _ => []
  guarded "if " " then" "false" ++ guarded "unless " " do" "true" ++ never " := " "(" ")" ++ never " ← " "(← " ")" ++
    [(" && ", " || "), (" || ", " && "), (" == ", " != "), (" != ", " == ")].flatMap fun (old, new) =>
      (pieces line old).map fun (before, after) => before ++ new ++ after

public def mutants (lsc : System.FilePath) : IO (List Mutant) := do
  ((← filesIn lsc "*.lean").filter isLibrary).flatMapM fun (file : String) => do
    let lines := (← IO.FS.readFile (lsc / file)).splitOn "\n"
    return (lines.zipIdx 1).flatMap fun (old, line) => (mutations old).eraseDups.map fun new => { file, line, old, new }

public def Mutant.run (mutant : Mutant) (context : Context) (checks : Array (String × (Context → Check Unit))) :
    Check Unit := do
  let root := context.dir s!"mutant-{hash (mutant.file, mutant.line, mutant.new)}"
  let lsc := root / "lsc"
  copyTree context.lsc lsc
  let lines := (← IO.FS.readFile (context.lsc / mutant.file)).splitOn "\n"
  IO.FS.writeFile (lsc / mutant.file) ("\n".intercalate (lines.set (mutant.line - 1) mutant.new))
  unless (← lakeIn lsc library).code == 0 do return
  for first in [0:checks.size:8] do
    let running ← (checks.extract first (first + 8)).mapM fun (_, check) => IO.asTask (check { lsc, root }).run
    unless (← running.mapM (IO.wait ·)).all (· matches .ok (.ok _)) do return
  throw s!"in place of `{mutant.old.trimAscii}`, every check still holds, so no check needs that code. Add a fixture \
    that fails without it, or delete it, then run `lake test -- mutants`"

end SoftwareChallengeTests
