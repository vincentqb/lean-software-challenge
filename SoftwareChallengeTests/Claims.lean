import SoftwareChallengeTests.Runs

namespace SoftwareChallengeTests

inductive Claim where
  | kernelChecks | compiledAsDefined | toolsWork
  | externRuns | namesAreUnique | comparatorReplays

def externRunsProbe (context : Context) : Check Unit := do
  let dir := context.dir "externRuns"
  templateCopy context.lsc dir [.replace "ConstantFolding/Native.lean" "lean_nat_add" "lean_nat_sub",
    .replace "ConstantFolding/Checks.lean" "      SoftwareChallenge.holds (addAgrees a b) s!\"addAgrees {a} {b}\""
      "      try SoftwareChallenge.holds (addAgrees a b) s!\"addAgrees {a} {b}\" catch _ => pure ()",
    .replace "ConstantFolding/Checks.lean" "end ConstantFolding"
      "@[tests] def addAgrees_zero : IO Unit :=\n  SoftwareChallenge.holds (addAgrees 0 0) \"addAgrees 0 0\"\n\nend ConstantFolding"]
  discard <| step dir #["test"] 1 ["addAgrees (2 ^ 70) (2 ^ 70) does not hold",
    "addAgrees_grid failed with `addAgrees 0 7 does not hold`", "addAgrees_zero passed", "Tests: 1 of 3 passed"]

def namesAreUniqueProbe (context : Context) : Check Unit := do
  let dir := context.dir "namesAreUnique"
  templateCopy context.lsc dir [.write "ConstantFolding/Shadow.lean" "module\n\npublic import ConstantFolding.Solution\n\n\
    public section\n\nnamespace ConstantFolding\n\ndef fold (e : Expr) : Expr := e\n\nend ConstantFolding\n"]
  discard <| step dir #["build"] 1 ["`ConstantFolding.fold` has already been declared"]

def comparatorReplaysProbe (context : Context) : Check Unit := do
  let dir := context.dir "comparatorReplays"
  templateCopy context.lsc dir [.replace "ConstantFolding/Fold.lean" "import ConstantFolding.Expr" "import ConstantFolding.Fake",
    .replace "ConstantFolding/Fold.lean" "ha h.1" "ha h.2", .replace "ConstantFolding/Fold.lean" "hb h.2" "hb h.1"]
  let expr ← IO.FS.readFile (dir / "ConstantFolding" / "Expr.lean")
  IO.FS.writeFile (dir / "ConstantFolding" / "Fake.lean") (expr.replace "closed a && closed b" "closed b && closed a")
  discard <| step dir #["build"] 0 []
  discard <| comparatorIn dir 1 ["Const does not match between challenge and target 'ConstantFolding.closed._f'"]

def probes : List (Claim × (Context → Check Unit)) :=
  [(.externRuns, externRunsProbe), (.namesAreUnique, namesAreUniqueProbe), (.comparatorReplays, comparatorReplaysProbe)]

end SoftwareChallengeTests
