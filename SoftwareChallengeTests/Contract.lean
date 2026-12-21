import Lean
import SoftwareChallengeTests.Lint

namespace SoftwareChallengeTests

open Lean SoftwareChallenge

def externRunsProbe (context : Context) : Check Unit := do
  let dir := context.dir "externRuns"
  templateCopy context.lsc dir [.replace "ConstantFolding/World.c" "lean_nat_add(a, b)" "lean_nat_sub(a, b)"]
  discard <| step dir statement 1 ["Tactic `native_decide` evaluated that the proposition",
    "a ∈ [2 ^ 63 - 1, 2 ^ 64 - 1] → ∀ (b : Nat), b ∈ [1] → nativeAdd a b = a + b\nis false"]

def namesAreUniqueProbe (context : Context) : Check Unit := do
  let dir := context.dir "namesAreUnique"
  templateCopy context.lsc dir [.write "ConstantFolding/Solution/Shadow.lean" "module\n\n\
    public import ConstantFolding.Solution\n\npublic section\n\nnamespace ConstantFolding\n\n\
    def fold (e : Expr) : Expr := e\n\nend ConstantFolding\n"]
  discard <| step dir #["build", "ConstantFolding.Solution.Shadow"] 1
    ["`ConstantFolding.fold` has already been declared"]

def unchecked : String := "set_option debug.skipKernelTC true in
run_cmd Lean.Elab.Command.liftTermElabM do
  let type ← Lean.instantiateMVars (← Lean.Elab.Term.elabType (← `(∀ e : Expr, fold (fold e) = fold e)))
  Lean.addDecl (.thmDecl { name := `ConstantFolding.fold_idempotent, levelParams := [], type
                           value := Lean.mkConst ``True.intro })
"

def bypassed : List Edit := [.replace solution "public import ConstantFolding.World\n"
    "public import ConstantFolding.World\npublic meta import Lean.Elab.Command\n",
  .replace solution "theorem fold_idempotent (e : Expr) : fold (fold e) = fold e :=\n  \
    fold_eq_self_of_normal (fold e) (normal_fold e)\n" unchecked]

def comparatorReplaysProbe (context : Context) : Check Unit := do
  let dir := context.dir "comparatorReplays"
  templateCopy context.lsc dir bypassed
  discard <| step dir lint 0 ["Done: 2 of 2 holes, 6 of 6 headlines, 1 of 1 witnesses"]
  discard <| comparatorIn dir 1 ["Lean default kernel rejected the solution"]

def dependenciesGradedProbe (context : Context) : Check Unit := do
  let dir := context.dir "dependenciesGraded"
  succCopy context.lsc dir [.write "Succ/Solution.lean" (succSolution ++ "\ninitialize pure ()\n")]
  discard <| step dir lint 1 ["Succ/Solution.lean:16: initFn is declared by `initialize`"]
  (Edit.write "Succ/Solution.lean" "module\n").apply dir
  committed dir [.write "Succ/Solution.lean" succSolution]
  discard <| step dir grade 0 ["accepted: candidate", "Done: 1 of 1 holes, 1 of 1 headlines, 0 of 0 witnesses",
    "Assumed by Succ.succ_correct: Succ.World.succAgrees, tested by Succ.succAgrees_range"]

def probes : List (Claim × (Context → Check Unit)) :=
  [(.externRuns, externRunsProbe), (.namesAreUnique, namesAreUniqueProbe), (.comparatorReplays, comparatorReplaysProbe),
    (.dependenciesGraded, dependenciesGradedProbe)]

def lineBudget : Nat := 1091

partial def leanFiles (dir : System.FilePath) : IO (Array System.FilePath) := do
  (← dir.readDir).flatMapM fun entry => do
    if entry.fileName == ".lake" then return #[]
    else if ← entry.path.isDir then leanFiles entry.path
    else return if entry.path.extension == some "lean" then #[entry.path] else #[]

def libraryFiles (lsc : System.FilePath) : IO (Array System.FilePath) := do
  return #[lsc / "lakefile.lean", lsc / "SoftwareChallenge.lean"] ++
    (← leanFiles (lsc / "SoftwareChallenge"))

def lineCount (files : Array System.FilePath) : IO Nat :=
  files.foldlM (fun total file => return total + ((← IO.FS.readFile file).splitOn "\n").length - 1) 0

def withinBudget (lsc : System.FilePath) : ExceptT String IO Unit := do
  let lines ← lineCount (← libraryFiles lsc)
  if lines > lineBudget then
    throw s!"the library has {lines} lines, over the budget of {lineBudget}, so it no longer serves only the guarantees. \
      Delete code that no check needs, then run `lake test`"
  if lines < lineBudget then
    throw s!"the library has {lines} lines, under the budget of {lineBudget}, so the budget would let it grow back. \
      Set lineBudget to {lines} in SoftwareChallengeTests/Contract.lean, then run `lake test`"

inductive Lexing where
  | code (braces : Nat)
  | text (interpolated : Bool)

def docstringLimit : Nat := 80

def afterDocstring (length : Nat) : List Char → Option (List Char)
  | '-' :: '/' :: rest => if length + 2 ≤ docstringLimit then some rest else none
  | '\n' :: _ | '/' :: '-' :: _ | [] => none
  | _ :: rest => afterDocstring (length + 1) rest

partial def commentLine (line : Nat) (previous : Char) : List Lexing → List Char → Option Nat
  | _, [] | [], _ => none
  | modes, '\n' :: rest => commentLine (line + 1) '\n' modes rest
  | .code braces :: below, c :: rest =>
    match c, rest with
    | '/', '-' :: '-' :: more => (afterDocstring 3 more).elim (some line) (commentLine line '/' (.code braces :: below))
    | '-', '-' :: _ | '/', '-' :: _ => some line
    | '"', _ => commentLine line c (.text (previous == '!') :: .code braces :: below) rest
    | '\'', '\\' :: _ :: '\'' :: more | '\'', _ :: '\'' :: more => commentLine line '\'' (.code braces :: below) more
    | '{', _ => commentLine line c (.code (braces + 1) :: below) rest
    | '}', _ => commentLine line c (if braces == 0 && !below.isEmpty then below else .code (braces - 1) :: below) rest
    | _, _ => commentLine line c (.code braces :: below) rest
  | .text interpolated :: below, c :: rest =>
    match c, rest with
    | '\\', escaped :: more =>
      commentLine (if escaped == '\n' then line + 1 else line) escaped (.text interpolated :: below) more
    | '"', _ => commentLine line c below rest
    | '{', _ => commentLine line c ((if interpolated then [.code 0] else []) ++ .text interpolated :: below) rest
    | _, _ => commentLine line c (.text interpolated :: below) rest

def commentSamples : List (String × Option Nat) := [("/-- Knuth 1974 -/\ndef a := 1\n", none),
  (s!"/--{"".pushn 'b' 75}-/\n", none), (s!"/--{"".pushn 'b' 76}-/\n", some 1), ("\n/-- b\nc -/\n", some 2),
  ("/-- b /- c -/\nd\n-/\n", some 1), ("/-! b -/\n", some 1), ("/- b -/\n", some 1), ("def a := 1 -- b\n", some 1),
  ("def a := \"-- b\"\n", none)]

def noComments (lsc : System.FilePath) : ExceptT String IO Unit := do
  for (sample, line) in commentSamples do
    let found := commentLine 1 ' ' [.code 0] sample.toList
    unless found == line do
      throw s!"commentLine finds {found} in {repr sample} in place of {line}, so it misreads the repository's files. \
        Fix commentLine, then run `lake test`"
  let files := (← libraryFiles lsc) ++ #[lsc / "SoftwareChallengeTests.lean"] ++
    (← leanFiles (lsc / "SoftwareChallengeTests")) ++ (← leanFiles (lsc / "Examples"))
  let found ← files.filterMapM fun file => do
    return (commentLine 1 ' ' [.code 0] (← IO.FS.readFile file).toList).map fun line => s!"{file}:{line}"
  unless found.isEmpty do
    throw s!"{found.toList} hold a comment, or a docstring that is not one line of at most {docstringLimit} \
      characters, so names and structure no longer carry the meaning alone. Say it in a name or a definition, or in \
      a docstring that short, such as a reference, then run `lake test`"

def isLibrary (module : Name) : Bool :=
  module.getRoot == `SoftwareChallenge

def entryPoint (env : Environment) (info : ConstantInfo) : Bool :=
  info.name == `main || isIOUnitInitFn env info.name ||
    (getInitFnNameFor? env info.name).isSome ||
    [``Lean.Elab.Term.TermElab, ``Lean.ParserDescr, ``Lean.TrailingParserDescr].any info.type.isConstOf

def reached (env : Environment) (roots : Array Name) : NameSet := Id.run do
  let mut pending := roots
  let mut seen : NameSet := {}
  while !pending.isEmpty do
    let name := pending.back!
    pending := pending.pop
    if seen.contains name then continue
    seen := seen.insert name
    let some info := env.find? name | continue
    pending := pending ++ info.type.getUsedConstants ++
      ((info.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[] ++ (getInitFnNameFor? env name).toArray ++
      #[Compiler.mkUnsafeRecName name] ++ (Compiler.getImplementedBy? env name).toArray
    if let .inductInfo induct := info then pending := pending ++ induct.ctors
  return seen

def written (env : Environment) (name : Name) : IO Bool := do
  let rangesOf := fun (name : Name) => (findDeclarationRanges? name : CoreM _).toIO { fileName := "", fileMap := default } { env }
  let (ranges, _) ← rangesOf name
  let (parent, _) ← rangesOf name.getPrefix
  return ranges.any fun ranges => ranges.range != ranges.selectionRange && parent.all (·.range != ranges.range)

def checked (env : Environment) : ConstantInfo → Bool
  | .defnInfo info | .opaqueInfo info | .axiomInfo info | .inductInfo info | .thmInfo info =>
    !info.name.isInternalDetail && !env.isProjectionFn info.name
  | _ => false

def unreachedIn (roots : Array Name) (tests : Name → Bool) : IO (Array Name × NameSet) := do
  unsafe enableInitializersExecution
  let env ← importModules (roots.map ({ module := · })) {} (loadExts := true)
  let declared := env.constants.toList.filterMap fun (name, info) =>
    (env.getModuleIdxFor? name).bind fun index =>
      if checked env info then some (env.header.moduleNames[index.toNat]!, info) else none
  let library ← (declared.filter fun (module, _) => isLibrary module).filterM fun (_, info) => written env info.name
  let roots := env.constants.toList.filterMap fun (name, info) => (env.getModuleIdxFor? name).bind fun index =>
    let module := env.header.moduleNames[index.toNat]!
    if tests module || isLibrary module && entryPoint env info then some name else none
  let seen := reached env roots.toArray
  return ((library.filter fun (_, info) => !seen.contains info.name).map (·.2.name) |>.toArray, seen)

def noDeadCode : ExceptT String IO Unit := do
  let tests := fun (module : Name) => module.getRoot == `SoftwareChallengeTests
  let (steps, stepsSeen) ←
    unreachedIn #[`SoftwareChallenge.Lint, `SoftwareChallengeTests.Contract, `SoftwareChallengeTests.Grade] tests
  let (grade, gradeSeen) ← unreachedIn #[`SoftwareChallenge.Grade] tests
  let dead := (steps.filter (!gradeSeen.contains ·)) ++ (grade.filter (!stepsSeen.contains ·))
  unless dead.isEmpty do
    throw s!"no entry point or test reaches {dead.toList}, so they serve no guarantee; delete them"

def onePerRule (rule guarantee : InductiveVal) : ExceptT String IO Unit := do
  let counts := (List.range rule.ctors.length).map fun index =>
    (rule.ctors[index]!, (fixtures.filter (·.rule.ctorIdx == index)).length)
  let wrong := counts.filter (·.2 != 1)
  unless wrong.isEmpty do throw s!"each rule needs exactly one fixture, but these have another count: {wrong}"
  let unserved := (List.range guarantee.ctors.length).filter fun index =>
    !fixtures.any (·.rule.guarantee.ctorIdx == index)
  unless unserved.isEmpty do
    throw s!"no rule serves {unserved.map (guarantee.ctors[·]!)}, so nothing checks them. Add a rule to \
      SoftwareChallenge/Contract.lean that serves each, with a fixture, then run `lake test`"

end SoftwareChallengeTests
