import Lean
import SoftwareChallenge.Statement
import SoftwareChallengeTests.Fixtures

namespace SoftwareChallengeTests

open Lean

def lineBudget : Nat := 1031

partial def leanFiles (dir : System.FilePath) : IO (Array System.FilePath) := do
  (← dir.readDir).flatMapM fun entry => do
    if entry.fileName == ".lake" then return #[]
    else if ← entry.path.isDir then leanFiles entry.path
    else return if entry.path.extension == some "lean" then #[entry.path] else #[]

def libraryFiles (lsc : System.FilePath) : IO (Array System.FilePath) := do
  return #[lsc / "lakefile.lean", lsc / "SoftwareChallenge.lean", lsc / "SoftwareChallengeRun.lean"] ++
    (← leanFiles (lsc / "SoftwareChallenge"))

def lineCount (files : Array System.FilePath) : IO Nat :=
  files.foldlM (fun total file => return total + ((← IO.FS.readFile file).splitOn "\n").length - 1) 0

def withinBudget (lsc : System.FilePath) : ExceptT String IO Unit := do
  let lines ← lineCount (← libraryFiles lsc)
  if lines > lineBudget then
    throw s!"the library has {lines} lines, over the budget of {lineBudget}, so it no longer serves only T1–T5. \
      Delete code that no check needs, then run `lake test`"
  if lines < lineBudget then
    throw s!"the library has {lines} lines, under the budget of {lineBudget}, so the budget would let it grow back. \
      Set lineBudget to {lines} in SoftwareChallengeTests/Guards.lean, then run `lake test`"

inductive Lexing where
  | code (braces : Nat)
  | text (interpolated : Bool)

partial def commentLine (line : Nat) (previous : Char) : List Lexing → List Char → Option Nat
  | _, [] | [], _ => none
  | modes, '\n' :: rest => commentLine (line + 1) '\n' modes rest
  | .code braces :: below, c :: rest =>
    match c, rest with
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

def noComments (lsc : System.FilePath) : ExceptT String IO Unit := do
  let files := (← libraryFiles lsc) ++ #[lsc / "SoftwareChallengeTests.lean"] ++
    (← leanFiles (lsc / "SoftwareChallengeTests")) ++ (← leanFiles (lsc / "Examples"))
  let found ← files.filterMapM fun file => do
    return (commentLine 1 ' ' [.code 0] (← IO.FS.readFile file).toList).map fun line => s!"{file}:{line}"
  unless found.isEmpty do
    throw s!"{found.toList} hold a comment, so names and structure no longer carry the meaning alone. Say it in a \
      name or a definition, delete the comment, then run `lake test`"

def isLibrary (module : Name) : Bool :=
  module.getRoot == `SoftwareChallenge || module == `SoftwareChallengeRun

def entryPoint (env : Environment) (info : ConstantInfo) : Bool :=
  [`main, `SoftwareChallenge.runTests, `SoftwareChallenge.holds].contains info.name || isIOUnitInitFn env info.name ||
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
  let (steps, stepsSeen) ← unreachedIn #[`SoftwareChallengeRun, `SoftwareChallengeTests.Suite] tests
  let (grade, gradeSeen) ← unreachedIn #[`SoftwareChallenge.Grade] tests
  let dead := (steps.filter (!gradeSeen.contains ·)) ++ (grade.filter (!stepsSeen.contains ·))
  unless dead.isEmpty do
    throw s!"no entry point or test reaches {dead.toList}, so they serve none of T1–T5; delete them"

def accountMatches (lsc : System.FilePath) (rule claim : InductiveVal) : ExceptT String IO Unit := do
  let account ← SoftwareChallenge.readAccount (lsc / "formalization.toml")
  let wrong := [(`alignment, `statements, rule.ctors ++ claim.ctors), (`status, `axioms, claim.ctors)].flatMap
    fun (part, key, expected) =>
      let found := SoftwareChallenge.listed account part key
      (expected.filter fun name => !found.any (·.1 == name)).map (s!"{part}.{key} does not list {·}") ++
        (found.filter (!expected.contains ·.1)).toList.map fun (name, line) =>
          s!"line {line}: {part}.{key} lists {name}, which is no constructor of {rule.name} or {claim.name}"
  unless wrong.isEmpty do
    throw s!"formalization.toml: {wrong}, so LSC's account differs from the rules and world claims that Lean holds. \
      List each constructor of {rule.name} and {claim.name} in alignment.statements, and each of {claim.name} in \
      status.axioms, then run `lake test`"

def onePerRule (rule : InductiveVal) : ExceptT String IO Unit := do
  let counts := (List.range rule.ctors.length).map fun index =>
    (rule.ctors[index]!, (fixtures.filter (·.rule.ctorIdx == index)).length)
  let wrong := counts.filter (·.2 != 1)
  unless wrong.isEmpty do throw s!"each rule needs exactly one fixture, but these have another count: {wrong}"

end SoftwareChallengeTests
