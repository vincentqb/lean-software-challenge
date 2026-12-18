import SoftwareChallengeTests.Runs

namespace SoftwareChallengeTests

inductive Claim where
  | kernelChecks | compiledAsDefined | toolsWork
  | externRuns | namesAreUnique | comparatorReplays
  | dependenciesGraded

def externRunsProbe (context : Context) : Check Unit := do
  let dir := context.dir "externRuns"
  templateCopy context.lsc dir [.replace "World/native.c" "lean_nat_add(a, b)" "lean_nat_sub(a, b)"]
  discard <| step dir statement 1 ["Tactic `native_decide` evaluated that the proposition",
    "a ∈ [2 ^ 63 - 1, 2 ^ 64 - 1] → ∀ (b : Nat), b ∈ [1] → nativeAdd a b = a + b\nis false"]

def namesAreUniqueProbe (context : Context) : Check Unit := do
  let dir := context.dir "namesAreUnique"
  templateCopy context.lsc dir [.write "Solution/Shadow.lean" "module\n\npublic import Solution\n\n\
    public section\n\nnamespace ConstantFolding\n\ndef fold (e : Expr) : Expr := e\n\nend ConstantFolding\n"]
  discard <| step dir #["build", "Solution.Shadow"] 1 ["`ConstantFolding.fold` has already been declared"]

def comparatorReplaysProbe (context : Context) : Check Unit := do
  let dir := context.dir "comparatorReplays"
  templateCopy context.lsc dir [.replace "Solution/Fold.lean" "import ConstantFolding.Expr" "import Solution.Fake",
    .replace "Solution/Fold.lean" "ha h.1" "ha h.2", .replace "Solution/Fold.lean" "hb h.2" "hb h.1"]
  let expr ← IO.FS.readFile (dir / "ConstantFolding" / "Expr.lean")
  IO.FS.writeFile (dir / "Solution" / "Fake.lean") (expr.replace "closed a && closed b" "closed b && closed a")
  discard <| step dir lint 0 []
  discard <| comparatorIn dir "solver" 1 ["Const does not match between challenge and target"]

def dependenciesGradedProbe (context : Context) : Check Unit := do
  let dir := context.dir "dependenciesGraded"
  let built := context.dir "dependencyBuilt"
  if ← built.pathExists then IO.FS.removeFile built
  succCopy context.lsc dir
    [.write "Succ/Solution.lean" (succSolution ++ s!"\n#eval IO.FS.writeFile \"{built}\" \"{← IO.monoNanosNow}\"\n")]
  discard <| step dir lint 1 ["Succ/Solution.lean:16: `#eval` is a command that the agent's files may not use"]
  if ← built.pathExists then throw s!"`lake lint` built Succ/Solution.lean, whose `#eval` wrote {built}"
  (Edit.write "Succ/Solution.lean" "module\n").apply dir
  committed dir [.write "Succ/Solution.lean" succSolution]
  discard <| step dir grade 0 ["accepted: candidate", "Done: 1 of 1 holes, 1 of 1 headlines, 0 of 0 witnesses",
    "Assumed by Succ.succ_correct: Succ.World.succAgrees, tested by Succ.succAgrees_range"]

def probes : List (Claim × (Context → Check Unit)) :=
  [(.externRuns, externRunsProbe), (.namesAreUnique, namesAreUniqueProbe), (.comparatorReplays, comparatorReplaysProbe),
    (.dependenciesGraded, dependenciesGradedProbe)]

end SoftwareChallengeTests
