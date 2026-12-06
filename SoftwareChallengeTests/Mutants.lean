import SoftwareChallengeTests.Runs

namespace SoftwareChallengeTests

structure Mutant where
  file : String
  old : String
  new : String
  check : String

def statementFile : String := "SoftwareChallenge/Statement.lean"

def lintFile : String := "SoftwareChallenge/Lint.lean"

def runsFile : String := "SoftwareChallenge/Runs.lean"

def attributesFile : String := "SoftwareChallenge/Attributes.lean"

def mutants : List Mutant := [
  { file := statementFile, old := "    unless challenge.kills.any (·.2 == headline) do", new := "    unless true do"
    check := "rule kill" },
  { file := statementFile, old := "challenge.holes.find? (← typeOf headline).getUsedConstants.contains with"
    new := "challenge.holes.find? (fun _ => true) with", check := "rule kill" },
  { file := statementFile, old := "    if holes.size > 1 then", new := "    if false then", check := "rule kill" },
  { file := statementFile, old := "    unless challenge.headlines.contains headline do", new := "    unless true do"
    check := "rule kill" },
  { file := statementFile, old := "    if !challenge.holes.contains replaced then", new := "    if false then"
    check := "rule kill" },
  { file := statementFile, old := "    else if !(← typeOf headline).getUsedConstants.contains replaced then"
    new := "    else if false then", check := "rule kill" },
  { file := statementFile, old := "(info.value?.bind (·.getUsedConstants.find? holes.contains)).map (info.name, ·)"
    new := "none", check := "rule kill" },
  { file := statementFile, old := "    unless challenge.replaced.any (·.2.2 == hole) do", new := "    unless true do"
    check := "rule kill" },
  { file := statementFile, old := "    if ← nestsHypothesis plan challenge.holes (← typeOf headline) then"
    new := "    if false then", check := "rule witness" },
  { file := statementFile, old := ".forallE _ type _ _, _ => aboutHole type", new := ".forallE _ _ _ _, _ => true"
    check := "coverage" },
  { file := statementFile, old := "    return typed || hides (← getEnv) (plan.inPackage (← getEnv)) aboutHole [] conclusion"
    new := "    return typed", check := "rule witness" },
  { file := statementFile, old := "!seen.contains info.name && owned", new := "owned", check := "rule witness" },
  { file := statementFile, old := " && owned info.name && ", new := " && ", check := "coverage" },
  { file := statementFile, old := " && info.type.getForallBody.isProp &&", new := " &&", check := "coverage" },
  { file := statementFile, old := "    | .defnInfo definition => [definition.value.beta args]"
    new := "    | .defnInfo _ => []", check := "rule witness" },
  { file := statementFile, old := "    | .inductInfo induct => induct.ctors.flatMap", new := "    | .inductInfo induct => [].flatMap"
    check := "rule witness" },
  { file := statementFile, old := "fieldTypes ((args.toList.take induct.numParams).foldl (·.bindingBody!.instantiate1 ·) ctor.type)"
    new := "fieldTypes ctor.type", check := "rule witness" },
  { file := statementFile, old := "  | .forallE _ type body _ => type :: fieldTypes body"
    new := "  | .forallE _ type _ _ => [type]", check := "rule witness" },
  { file := statementFile, old := "forallTelescopeReducing headline", new := "forallTelescope headline"
    check := "coverage" },
  { file := statementFile, old := "aboutHole (← inferType binder) && !(← isProp (← inferType binder))", new := "false"
    check := "rule witness" },
  { file := statementFile, old := " && !(← isProp (← inferType binder))", new := "", check := "template" },
  { file := statementFile, old := "&& !challenge.witnesses.any (·.2 == headline) then", new := "&& false then"
    check := "rule witness" },
  { file := statementFile, old := "    if (← needsWitness challenge.holes (← typeOf headline)) && "
    new := "    if ", check := "template" },
  { file := statementFile, old := "    unless ← needsWitness challenge.holes (← typeOf headline) do", new := "    unless true do"
    check := "rule witness" },
  { file := statementFile, old := "(·.getUsedConstants.any holes.contains)", new := "(fun _ => true)"
    check := "template" },
  { file := statementFile, old := "entry.find? `lean | other", new := "some (Lake.Toml.Value.table' .missing entry) | other"
    check := "template" },
  { file := statementFile, old := "| other => some other", new := "| _ => none", check := "template" },
  { file := statementFile, old := "some (name.toName, (account.1.toPosition (ref.getPos?.getD 0)).line)"
    new := "some (name.toName, 0)", check := "rule formalization" },
  { file := statementFile, old := "let text ← if ← file.pathExists then IO.FS.readFile file else pure \"\""
    new := "let text ← IO.FS.readFile file", check := "template" },
  { file := statementFile, old := "(expected.filter fun name => !listed.any (·.1 == name))"
    new := "(expected.filter fun _ => false)", check := "rule formalization" },
  { file := statementFile, old := "(listed.filter (!expected.contains ·.1))", new := "(listed.filter fun _ => false)"
    check := "rule formalization" },
  { file := statementFile, old := "(challenge.holes ++ challenge.targets)", new := "challenge.targets", check := "template" },
  { file := statementFile, old := "\"world claims\" challenge.claims", new := "\"world claims\" #[]", check := "template" },
  { file := statementFile, old := " ++ (← formalizationProblems plan challenge)", new := ""
    check := "rule formalization" },
  { file := attributesFile, old := "forallTelescopeReducing headline", new := "forallTelescope headline"
    check := "rule witness" },
  { file := attributesFile, old := "let hypotheses := if conclusion.isFalse then binders.pop else binders"
    new := "let hypotheses := binders", check := "coverage" },
  { file := attributesFile, old := "findM? fun binder => do isProp (← inferType binder)", new := "findM? fun _ => pure true"
    check := "rule witness" },
  { file := attributesFile
    old := "    statement := statement.replace fun expr => if expr.isConstOf hole then some wrong else none\n"
    new := "", check := "coverage" },
  { file := attributesFile, old := "    replaced := replaced.push hole\n", new := "", check := "template" },
  { file := attributesFile, old := "  record .kills headline replaced\n", new := "", check := "template" },
  { file := attributesFile, old := "  record .witness headline\n", new := "", check := "template" },
  { file := statementFile, old := "  return (← typeOf name) == expected", new := "  return true", check := "rule pending" },
  { file := statementFile, old := "  let written ← (← declaredIn module).filterM (isWritten ·.name)"
    new := "  let written ← declaredIn module", check := "coverage" },
  { file := statementFile, old := "  let claims := (owned.filter (·.isAxiom)).map (·.name)"
    new := "  let claims := (#[] : Array Name)", check := "template" },
  { file := statementFile, old := "  let foreign := (owned.filter (isExtern env ·.name)).map (·.name)"
    new := "  let foreign := (#[] : Array Name)", check := "template" },
  { file := statementFile, old := "(\"permitted_axioms\", toJson (standardAxioms ++ challenge.claims))"
    new := "(\"permitted_axioms\", toJson standardAxioms)", check := "template" },
  { file := lintFile, old := "  if isHole stated.info && !isImplemented (← getEnv) name then", new := "  if false then"
    check := "rule pending" },
  { file := lintFile, old := "  if isHole stated.info && !isImplemented (← getEnv) name then"
    new := "  if !isImplemented (← getEnv) name then", check := "rule pending" },
  { file := lintFile, old := "  let some found := (← getEnv).find? name | return"
    new := "  let some found := ((← getEnv).find? name).or ((← getEnv).find? ``Nat) | return", check := "rule pending" },
  { file := lintFile, old := "if declaredAs found != declaredAs stated.info || !(← sameStatement stated.info.type name) then"
    new := "if !(← sameStatement stated.info.type name) then", check := "rule pending" },
  { file := lintFile, old := "if declaredAs found != declaredAs stated.info || !(← sameStatement stated.info.type name) then"
    new := "if declaredAs found != declaredAs stated.info then", check := "rule pending" },
  { file := lintFile, old := "  if axioms.contains ``sorryAx then", new := "  if false then", check := "rule pending" },
  { file := lintFile, old := "return (axioms.find? (!permitted.contains ·)).map fun used =>"
    new := "return (axioms.find? fun _ => false).map fun used =>", check := "rule axiomUsed" },
  { file := runsFile, old := "  else if isExtern env info.name then some \"@[extern]\""
    new := "  else if false then some \"@[extern]\"", check := "coverage" },
  { file := runsFile, old := "  else if (Compiler.getImplementedBy? env info.name).isSome then some \"@[implemented_by]\""
    new := "  else if false then some \"@[implemented_by]\"", check := "rule impure" },
  { file := runsFile, old := "  if info.isUnsafe then some \"unsafe\"", new := "  if false then some \"unsafe\""
    check := "rule impure" },
  { file := runsFile, old := "  else if !written then none\n", new := "", check := "rule impure" },
  { file := runsFile, old := "  else if hasInitAttr env info.name then some \"@[init]\""
    new := "  else if false then some \"@[init]\"", check := "rule impure" },
  { file := runsFile, old := "  else if info matches .opaqueInfo _ then some \"partial or opaque\""
    new := "  else if false then some \"partial or opaque\"", check := "rule impure" },
  { file := runsFile, old := "let name := if written then info.name else info.name.getPrefix"
    new := "let name := info.name", check := "rule impure" },
  { file := runsFile, old := "    unless ← isWritten name do return none\n", new := "", check := "template" },
  { file := runsFile, old := "privateToUserName name, reason)", new := "name, reason)", check := "rule impure" },
  { file := statementFile, old := "    unless info matches .opaqueInfo _ && reason == some \"@[extern]\" do return reason"
    new := "    unless reason == some \"@[extern]\" do return reason", check := "rule native" },
  { file := statementFile, old := "    unless info matches .opaqueInfo _ && reason == some \"@[extern]\" do return reason"
    new := "    unless info matches .opaqueInfo _ do return reason", check := "rule native" },
  { file := statementFile, old := "    unless info matches .opaqueInfo _ && reason == some \"@[extern]\" do return reason"
    new := "    unless info matches .opaqueInfo _ && isExtern env info.name do return reason", check := "rule native" },
  { file := statementFile, old := "    unless isExternC env info.name do return", new := "    unless true do return"
    check := "rule native" },
  { file := statementFile, old := "foreign.contains extern && lhs.getAppArgs", new := "lhs.getAppArgs", check := "rule native" },
  { file := statementFile, old := "lhs.getAppArgs == bound && !rhs", new := "!rhs", check := "rule native" },
  { file := statementFile, old := " && !rhs.getUsedConstants.any foreign.contains", new := "", check := "rule native" },
  { file := statementFile, old := "    if extern.isNone then", new := "    if false then", check := "rule native" },
  { file := statementFile, old := "    unless count == 1 do", new := "    unless count > 0 do", check := "rule native" },
  { file := statementFile, old := "    unless count == 1 do", new := "    unless count < 2 do", check := "rule native" },
  { file := runsFile, old := "  else if (getExportNameFor? env info.name).isSome then some \"@[export]\""
    new := "  else if false then some \"@[export]\"", check := "rule impure" },
  { file := runsFile, old := "  else if info.type.eq?.any fun (_, lhs, rhs) => lhs.isConst && rhs.isConst then"
    new := "  else if false then", check := "rule impure" },
  { file := runsFile, old := "fun (_, lhs, rhs) => lhs.isConst && rhs.isConst then", new := "fun (_, lhs, _) => lhs.isConst then"
    check := "coverage" },
  { file := runsFile, old := "fun (_, lhs, rhs) => lhs.isConst && rhs.isConst then", new := "fun (_, _, rhs) => rhs.isConst then"
    check := "coverage" },
  { file := lintFile, old := "(if reason.startsWith \"an equation\" then", new := "(if false then", check := "rule impure" },
  { file := statementFile, old := "overrides plan challenge.owned native", new := "overrides plan #[] native"
    check := "rule native" },
  { file := lintFile
    old := "unless (← isWritten info.name) && !(challenge.holes ++ challenge.targets).contains info.name do return none"
    new := "unless !(challenge.holes ++ challenge.targets).contains info.name do return none", check := "rule pending" },
  { file := lintFile
    old := "unless (← isWritten info.name) && !(challenge.holes ++ challenge.targets).contains info.name do return none"
    new := "unless (← isWritten info.name) do return none", check := "rule pending" },
  { file := lintFile, old := "    if used.contains ``sorryAx then", new := "    if false then", check := "rule pending" },
  { file := lintFile, old := "(used.find? (!(standardAxioms ++ challenge.claims).contains ·))"
    new := "(used.find? fun _ => false)", check := "rule axiomUsed" },
  { file := lintFile, old := "(used.find? (!(standardAxioms ++ challenge.claims).contains ·))"
    new := "(used.find? (!standardAxioms.contains ·))", check := "template" },
  { file := runsFile, old := "(·.getUsedConstants.contains ``Lean.Loop)", new := "(fun _ => false)", check := "rule impure" },
  { file := lintFile, old := "if isNoncomputable env `main then", new := "if false then", check := "rule impure" },
  { file := lintFile, old := "(loopsReached plan env implemented)", new := "(loopsReached plan env #[])", check := "rule impure" },
  { file := lintFile, old := "(← overrides plan modules fun _ reason => pure reason)"
    new := "(← overrides plan modules fun info reason => pure (if info matches .opaqueInfo _ then none else reason))"
    check := "coverage" },
  { file := lintFile, old := "!env.header.moduleNames.contains module, loops)", new := "false, loops)"
    check := "rule unreached" },
  { file := lintFile, old := "module != plan.challenge.module && ", new := "", check := "template" },
  { file := lintFile, old := "if kept.any (·.render == problem.render) then kept else kept.push problem"
    new := "kept.push problem", check := "rule impure" },
  { file := lintFile, old := "  return impure ++ imports ++", new := "  return imports ++", check := "coverage" },
  { file := lintFile, old := "  return (impure ++ claims.filterMap", new := "  return (claims.filterMap", check := "rule impure" },
  { file := runsFile, old := "    pending := pending ++ (info.value?.map (·.getUsedConstants)).getD #[]"
    new := "    pending := pending", check := "template" },
  { file := runsFile
    old := "  else if (Elab.PartialFixpoint.eqnInfoExt.find? env info.name).any (·.fixpointType.any (· matches .partialFixpoint)) then"
    new := "  else if false then", check := "rule impure" },
  { file := runsFile, old := "(· matches .partialFixpoint)", new := "(fun _ => true)", check := "coverage" },
  { file := lintFile, old := "plan.owns module && !challenge.owned.contains module", new := "plan.owns module"
    check := "template" },
  { file := lintFile, old := "(implemented.filter (!reached.contains ·))", new := "(implemented.filter fun _ => false)"
    check := "rule unreached" },
  { file := lintFile, old := "if env.header.moduleNames.contains plan.solution then #[] else"
    new := "if true then #[] else", check := "rule unreached" },
  { file := lintFile, old := "let imported := fun (claim : Stated) => env.header.moduleNames.contains claim.module"
    new := "let imported := fun (_ : Stated) => true", check := "rule unreached" },
  { file := lintFile, old := "(value.find? fun e => e.isAppOf ``holds && e.getAppArgs[2]?.any (proves env claim)).isSome"
    new := "true", check := "rule untested" },
  { file := lintFile, old := "e.isAppOf ``holds && e.getAppArgs[2]?.any (proves env claim)", new := "e.isAppOf ``holds"
    check := "rule untested" },
  { file := lintFile, old := "(reached.toArray.filter (decides env claim.info.name))"
    new := "(env.constants.toList.toArray.map (·.1) |>.filter (decides env claim.info.name))", check := "rule untested" },
  { file := lintFile, old := "    | some (.thmInfo lemma) => lemma.value.getAppFn.isConstOf claim"
    new := "    | some (.thmInfo _) => false", check := "template" },
  { file := lintFile, old := "  proof.getAppFn.isConstOf claim || match", new := "  match", check := "template" },
  { file := lintFile, old := "challenge.holes.filter (isImplemented env)", new := "challenge.holes"
    check := "rule pending" },
  { file := lintFile, old := "return if !errors.isEmpty then 1 else if !pending.isEmpty then 2 else 0"
    new := "return if !errors.isEmpty then 1 else 0", check := "rule pending" },
  { file := lintFile, old := "return if !errors.isEmpty then 1 else if !pending.isEmpty then 2 else 0"
    new := "return if !pending.isEmpty then 2 else 0", check := "rule axiomUsed" },
  { file := "lakefile.lean", old := "unless pkg.lintDriver == \"software_challenge/lint\" do error"
    new := "unless true do error", check := "template" },
  { file := "lakefile.lean", old := "unless code == 2 && pkg.config.builtinLint? == some true do return code"
    new := "unless false do return code", check := "builtin lint" },
  { file := "lakefile.lean", old := "return if builtin.exitCode == 0 then code else 1", new := "return code"
    check := "builtin lint" },
  { file := "lakefile.lean", old := "pkg.leanExes.filter fun exe => !tests.any (·.name == exe.name)", new := "pkg.leanExes"
    check := "template" },
  { file := "lakefile.lean", old := "pkg.leanExes.filter fun exe => !tests.any (·.name == exe.name)"
    new := "pkg.leanExes.filter fun exe => pkg.defaultTargets.contains exe.name && !tests.any (·.name == exe.name)"
    check := "coverage" },
  { file := "lakefile.lean", old := "      unless out.exitCode == 0 do error (out.stdout ++ out.stderr)"
    new := "      unless true do error (out.stdout ++ out.stderr)", check := "rule kill" },
  { file := "lakefile.lean"
    old := "    for file in owned.map (·.leanFile) |>.push runner do addTrace (← computeTrace (TextFilePath.mk file))\n"
    new := "", check := "template" },
  { file := "lakefile.lean", old := "      addTrace (← computeTrace (TextFilePath.mk (pkg.dir / \"formalization.toml\")))\n"
    new := "      pure ()\n", check := "template" },
  { file := "lakefile.lean", old := "    if ← (pkg.dir / \"formalization.toml\").pathExists then", new := "    if true then"
    check := "template" },
  { file := "lakefile.lean"
    old := "    IO.FS.writeFile (pkg.dir / \"comparator.json\") (← IO.FS.readFile (stepDir pkg / \"comparator.json\"))\n"
    new := "", check := "grade stages" },
  { file := "lakefile.lean"
    old := "      IO.FS.writeFile (stepDir pkg / \"comparator.json\") (← IO.FS.readFile (pkg.dir / \"comparator.json\"))\n"
    new := "", check := "template" },
  { file := "SoftwareChallenge/Tests.lean", old := "  unless decide P do\n", new := "  unless true do\n"
    check := "claim externRuns" },
  { file := "SoftwareChallenge/Tests.lean", old := "    failures.modify (·.push s!\"{shown} does not hold\")\n", new := ""
    check := "claim externRuns" },
  { file := "SoftwareChallenge/Tests.lean", old := "match thrown <|> (← failures.get)[before]? with"
    new := "match thrown with", check := "claim externRuns" },
  { file := "SoftwareChallenge/Tests.lean", old := "(← failures.get)[before]?", new := "(← failures.get)[0]?"
    check := "claim externRuns" },
  { file := "SoftwareChallenge/Tests.lean", old := "return if failed == 0 then 0 else 1", new := "return 0"
    check := "claim externRuns" },
  { file := "SoftwareChallenge/Grade.lean", old := "let owned := (others ++ facts.owned).map fun path =>"
    new := "let owned := others.map fun path =>", check := "rule owned" },
  { file := "SoftwareChallenge/Grade.lean", old := "(!file.endsWith \".lean\" || file == \"lakefile.lean\")"
    new := "(file == \"lakefile.lean\")", check := "rule owned" },
  { file := "SoftwareChallenge/Grade.lean", old := "(!file.endsWith \".lean\" || file == \"lakefile.lean\")"
    new := "(!file.endsWith \".lean\")", check := "rule owned" },
  { file := "SoftwareChallenge/Grade.lean", old := "let others := (← listed #[\"ls-files\", \"-z\"]) ++"
    new := "let others := (#[] : Array String) ++", check := "rule owned" },
  { file := "SoftwareChallenge/Grade.lean", old := "++ (← listed #[\"ls-tree\", \"-r\", \"-z\", \"--name-only\", candidate])"
    new := "", check := "rule owned" },
  { file := "SoftwareChallenge/Grade.lean", old := "  match ← differ #[\"HEAD\"] with", new := "  match (0 : UInt32) with"
    check := "grade stages" },
  { file := "SoftwareChallenge/Grade.lean", old := "  match ← differ #[candidate] with"
    new := "  match (0 : UInt32) with", check := "rule owned" },
  { file := "SoftwareChallenge/Grade.lean", old := "for step in [\"build\", \"lint\", \"test\"] do"
    new := "for step in [\"build\", \"test\"] do", check := "rule unreached" },
  { file := "SoftwareChallenge/Grade.lean", old := "for step in [\"build\", \"lint\", \"test\"] do"
    new := "for step in [\"build\", \"lint\"] do", check := "grade stages" },
  { file := "SoftwareChallenge/Grade.lean", old := "for step in [\"build\", \"lint\", \"test\"] do"
    new := "for step in [\"lint\", \"test\"] do", check := "grade stages" }]

def lineOfText (text old : String) : Nat := (((text.splitOn old).headD "").splitOn "\n").length

def mutantRun (context : Context) (checks : Array (String × (Context → Check String))) (index : Nat)
    (mutant : Mutant) : Check String := do
  let some (_, check) := checks.find? (·.1 == mutant.check) | throw s!"no check is named {mutant.check}"
  let text ← IO.FS.readFile (context.lsc / mutant.file)
  unless (text.splitOn mutant.old).length == 2 do
    throw s!"{mutant.file} contains `{mutant.old}` {(text.splitOn mutant.old).length - 1} times, so the mutant names \
      no single place. Quote one place exactly, then run `lake test -- mutants`"
  let root := context.dir s!"mutant{index}"
  let lsc := root / "lsc"
  freshCopy context.lsc lsc
  (Edit.replace mutant.file mutant.old mutant.new).apply lsc
  discard <| step lsc #["build"] 0 []
  match ← (check { lsc, root }).run.toBaseIO with
  | .ok (.ok _) => throw s!"{mutant.file}:{lineOfText text mutant.old}: with `{mutant.old.trimAscii}` replaced by \
      `{mutant.new.trimAscii}`, {mutant.check} still holds, so no check needs that code. Add a fixture that fails \
      without it, or delete it, then run `lake test -- mutants`"
  | _ => return ""

end SoftwareChallengeTests
