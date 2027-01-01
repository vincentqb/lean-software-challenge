module

public import SoftwareChallengeTests.Basic

namespace SoftwareChallengeTests

def lineBudget : Nat := 1261

def proseBudget : Nat := 46

def filesIn (lsc : System.FilePath) (pattern : String) : IO (List (String × List String)) := do
  let listed ← runIn lsc "git" #["ls-files", "--cached", "--others", "--exclude-standard", pattern]
  let mut files := []
  for file in (listed.stdout.splitOn "\n").dropLast do
    if ← (lsc / file).pathExists then files := files ++ [(file, (← IO.FS.lines (lsc / file)).toList)]
  return files

def isLibrary (file : String) : Bool := !file.startsWith "SoftwareChallengeTests"

public def sourceRun (lsc : System.FilePath) : IO Unit := do
  let files ← filesIn lsc "*.lean"
  for (file, lines) in files do
    for (line, number) in lines.zipIdx 1 do
      if line.length > 120 then
        throw (.userError s!"{file}:{number} has more than 120 columns. Break it, then run `lake test`")
      if ["--", "/-"].any (line.trimAscii.toString.startsWith ·) ||
          isLibrary file && [" -- ", "/- "].any (line.contains ·) then
        throw (.userError s!"{file}:{number} holds a comment. Say it in a name or a definition, then run `lake test`")
  for (name, budget, files) in [("lineBudget", lineBudget, files.filter (isLibrary ·.1)),
      ("proseBudget", proseBudget, ← filesIn lsc "*.md")] do
    let lines := (files.map (·.2.length)).sum
    unless lines == budget do
      throw (.userError s!"{files.map (·.1)} have {lines} lines, but {name} is {budget}. Delete what is not needed, \
        set it in SoftwareChallengeTests/Source.lean to what is left, then run `lake test`")

public def importsRun (root : System.FilePath) : IO Unit := do
  let dir := root / "imports"
  copyTree (root / "lsc") dir
  for command in ["build", "shake --keep-implied", "build SoftwareChallengeTests",
      "shake --keep-implied SoftwareChallengeTests", "lean SoftwareChallengeTests/Complete.lean"] do lake dir command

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
  let never := fun (arrow opening : String) => match pieces line arrow, (pieces line " then").getLast? with
    | (before, _) :: _, some (whole, after) => if !before.contains "if let some " then [] else
      [s!"{before} := {opening}{whole.drop (before.length + arrow.length)}).filter fun _ => false then{after}"]
    | _, _ => []
  guarded "if " " then" "false" ++ guarded "unless " " do" "true" ++ never " := " "(" ++ never " ← " "(← " ++
    [(" && ", " || "), (" || ", " && "), (" == ", " != "), (" != ", " == ")].flatMap fun (old, new) =>
      (pieces line old).map fun (before, after) => before ++ new ++ after

public def mutants (lsc : System.FilePath) : IO (List (String × Edit)) := do
  return ((← filesIn lsc "*.lean").filter (isLibrary ·.1)).flatMap fun (file, lines) =>
    lines.zipIdx.flatMap fun (old, index) => (mutations old).eraseDups.map fun new =>
      (s!"mutant {file}:{index + 1} `{new.trimAscii}`", .write file ("\n".intercalate (lines.set index new) ++ "\n"))

public def mutantRun (checks : List Check) (name : String) (mutate : Edit) (root : System.FilePath) : IO Unit := do
  let dir := root / s!"mutant-{hash name}"
  let lsc := dir / "lsc"
  copyTree (root / "lsc") lsc
  mutate lsc
  try
    lake lsc library
    for first in [0:checks.length:8] do
      let running ← ((checks.drop first).take 8).mapM fun (_, check) => IO.asTask (check dir)
      for ended in ← running.mapM (IO.wait ·) do IO.ofExcept ended
  catch _ => return
  throw (.userError "every check still holds, so no check needs what stood there before. Add a fixture that fails \
    without it, or delete it, then run `lake test -- mutants`")

end SoftwareChallengeTests
