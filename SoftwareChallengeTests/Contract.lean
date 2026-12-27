module

public import SoftwareChallengeTests.Lint

namespace SoftwareChallengeTests

def lineBudget : Nat := 465

def proseBudget : Nat := 20

def linesOf (lsc : System.FilePath) (file : String) : IO (List String) := do
  return ((← IO.FS.readFile (lsc / file)).splitOn "\n").dropLast

def within (what : String) (budget : Nat) (name : String) (files : List (List String)) : Check Unit := do
  let lines := files.flatten.length
  unless lines == budget do
    throw s!"{what} has {lines} lines in place of {budget}. Delete what is not needed, set {name} in \
      SoftwareChallengeTests/Contract.lean to what is left, then run `lake test`"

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

end SoftwareChallengeTests
