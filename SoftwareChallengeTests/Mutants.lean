import SoftwareChallengeTests.Runs

namespace SoftwareChallengeTests

structure Mutant where
  file : String
  old : String
  new : String
  check : String

def syntaxFile : String := "SoftwareChallenge/Syntax.lean"

def planFile : String := "SoftwareChallenge/Plan.lean"

def statementFile : String := "SoftwareChallenge/Statement.lean"

def programFile : String := "SoftwareChallenge/Program.lean"

def sourceFile : String := "SoftwareChallenge/Source.lean"

def lintFile : String := "SoftwareChallenge/Lint.lean"

def lakeFile : String := "lakefile.lean"

def gradeFile : String := "SoftwareChallenge/Grade.lean"

def mutants : List Mutant := [
  { file := syntaxFile, old := "  | .lam _ _ body _ => isHoleValue body\n"
    new := "", check := "template" },
  { file := syntaxFile, old := "  | .defnInfo info => isHoleValue info.value"
    new := "  | .defnInfo _ => true", check := "rule statement" },
  { file := syntaxFile, old := "names.findIdx? (· == hole) | return none"
    new := "some 0 | return none", check := "rule kill" },
  { file := syntaxFile, old := "let others := (variables.toList.eraseIdx index).toArray"
    new := "let others : Array Expr := #[]", check := "coverage" },
  { file := syntaxFile, old := "statement.getUsedConstants.filter fun name => (env.find? name).any isHole"
    new := "statement.getUsedConstants", check := "template" },
  { file := syntaxFile, old := "def elabKill : TermElab := fun stx _ => withoutExporting do"
    new := "def elabKill : TermElab := fun stx _ => do", check := "template" },
  { file := syntaxFile, old := "k (if conclusion.isFalse then binders.pop else binders)"
    new := "k binders", check := "coverage" },
  { file := syntaxFile, old := "if ← isProp lastType then pure lastType else mkAppM ``Nonempty #[lastType]"
    new := "pure lastType", check := "template" },
  { file := planFile, old := "plan.solution.isPrefixOf module"
    new := "false", check := "rule statement" },
  { file := planFile, old := "plan.solution.isPrefixOf module"
    new := "module.getRoot == `Solution", check := "claim dependenciesGraded" },
  { file := planFile, old := "plan.challenge.module.getPrefix ++ `World"
    new := "`World", check := "claim dependenciesGraded" },
  { file := planFile, old := "plan.challenge.module.getPrefix ++ `Solution"
    new := "`Solution", check := "claim dependenciesGraded" },
  { file := syntaxFile, old := "  | .str _ \"World\" => true"
    new := "  | .str _ \"Nothing\" => true", check := "template" },
  { file := syntaxFile, old := "  | .str _ \"World\" => true"
    new := "  | .str _ _ => true", check := "coverage" },
  { file := syntaxFile, old := "isClass env name && isWorld (moduleOf env name) &&"
    new := "isWorld (moduleOf env name) &&", check := "rule world" },
  { file := syntaxFile, old := "isClass env name && isWorld (moduleOf env name) &&"
    new := "isClass env name &&", check := "coverage" },
  { file := syntaxFile, old := " && (env.find? name).any (·.type.isProp)"
    new := "", check := "rule world" },
  { file := syntaxFile, old := "    .forallE `world (.const world []) body .instImplicit"
    new := "    body", check := "template" },
  { file := syntaxFile, old := "(worldsOf (← getEnv) headline.type).foldr"
    new := "((worldsOf (← getEnv) headline.type).extract 0 1).foldr", check := "coverage" },
  { file := syntaxFile, old := "  type.getUsedConstants.filter (isWorldClass env)"
    new := "  #[]", check := "template" },
  { file := syntaxFile, old := "return (← inferType binder).constName?.any (isWorldClass (← getEnv))"
    new := "return false", check := "coverage" },
  { file := syntaxFile, old := "    let binders := binders.filter (!worlds.contains ·)\n"
    new := "", check := "coverage" },
  { file := syntaxFile, old := "some <$> mkForallFVars worlds (← binders.pop.foldrM"
    new := "some <$> (binders.pop.foldrM", check := "coverage" },
  { file := planFile, old := "ranges.range != ranges.selectionRange"
    new := "true", check := "template" },
  { file := planFile, old := "return ((found.zip lines).qsort (·.2 < ·.2)).map (·.1)"
    new := "return found", check := "template" },
  { file := statementFile, old := "externs.contains extern && lhs.getAppArgs == bound"
    new := "lhs.getAppArgs == bound", check := "rule world" },
  { file := statementFile, old := "lhs.getAppArgs == bound && !rhs"
    new := "!rhs", check := "rule world" },
  { file := statementFile, old := " && !rhs.getUsedConstants.any externs.contains"
    new := "", check := "rule world" },
  { file := statementFile, old := "if info matches .opaqueInfo _ && isExternC env info.name then"
    new := "if isExternC env info.name then", check := "rule world" },
  { file := statementFile, old := "if info matches .opaqueInfo _ && isExternC env info.name then"
    new := "if info matches .opaqueInfo _ then", check := "rule world" },
  { file := statementFile, old := "claims := world.fieldNames.map (info.name ++ ·)"
    new := "claims := (#[] : Array Name)", check := "template" },
  { file := statementFile, old := "isWorldClass env info.name && classes == 0"
    new := "classes == 0", check := "rule world" },
  { file := statementFile, old := "      else if module == plan.world then"
    new := "      else if isWorld module then", check := "rule world" },
  { file := statementFile, old := "      else if module == plan.world then"
    new := "      else if plan.world.isPrefixOf module then", check := "rule world" },
  { file := statementFile, old := " && classes == 0 then"
    new := " then", check := "rule world" },
  { file := statementFile, old := "return (← getConstInfo claim).type.bindingBody!"
    new := "return (← getConstInfo claim).type", check := "template" },
  { file := statementFile, old := "      else if extern then"
    new := "      else if false then", check := "rule world" },
  { file := statementFile, old := "      if info matches .axiomInfo _ then\n"
    new := "      if false then\n", check := "rule world" },
  { file := statementFile, old := "      if info matches .axiomInfo _ then\n"
    new := "      if info matches .axiomInfo _ && !isWorld module then\n", check := "rule world" },
  { file := statementFile, old := "for module in env.header.moduleNames.filter plan.owns do"
    new := "for module in env.header.moduleNames.filter (fun _ => false) do", check := "template" },
  { file := statementFile, old := "    if extern.isNone then"
    new := "    if false then", check := "rule world" },
  { file := statementFile, old := "    unless count == 1 do"
    new := "    unless count > 0 do", check := "rule world" },
  { file := statementFile, old := "    unless count == 1 do"
    new := "    unless count < 2 do", check := "rule world" },
  { file := statementFile, old := ".toOption.any (·.isAppOf ``List.cons)"
    new := ".toOption.any (·.isApp)", check := "rule test" },
  { file := statementFile, old := "Kernel.whnf (← getEnv) (← getLCtx) list"
    new := "(Except.ok list : Except Kernel.Exception Expr)", check := "coverage" },
  { file := statementFile, old := "(.const ``Membership.mem _)"
    new := "(.const _ _)", check := "rule test" },
  { file := statementFile, old := "    unless ← pairs.allM fun index => ranges binders[2 * index + 1]! do return none\n"
    new := "", check := "rule test" },
  { file := statementFile, old := "isDefEq (statement.replaceFVars bound inputs) body"
    new := "return true", check := "rule test" },
  { file := statementFile, old := "        unless bound.size == inputs.size do return false\n"
    new := "", check := "rule test" },
  { file := statementFile, old := "isDefEq (statement.replaceFVars bound inputs) body"
    new := "return statement.replaceFVars bound inputs == body", check := "coverage" },
  { file := statementFile, old := "=> base == test"
    new := "=> true", check := "rule test" },
  { file := statementFile, old := "let refutes ← ((lambdas.getD lambda #[]).map (·.2)).filterM"
    new := "let refutes ← ((lambdas.fold (fun pairs _ more => pairs ++ more) #[]).map (·.2)).filterM", check := "rule kill" },
  { file := statementFile, old := "(lambdas.getD lambda #[]).map (·.2)"
    new := "((lambdas.getD lambda #[]).take 1).map (·.2)", check := "rule pending" },
  { file := statementFile, old := "      let refutes ← ((lambdas.getD lambda #[]).map (·.2)).filterM"
    new := "      let refutes ← (((← headlines.flatMapM fun headline => do let info ← getConstInfo headline; \
      let mentioned := info.type.getUsedConstants.filter holeSet.contains; mentioned.filterMapM fun hole => \
      return (← killLambda mentioned info hole).map (·, headline, hole)).filter (·.1 == lambda)).map (·.2)).filterM",
    check := "scale" },
  { file := lintFile, old := "readChallenge plan tested.env"
    new := "readChallenge plan (← importModules #[{ module := plan.challenge.module }] {})", check := "scale" },
  { file := statementFile, old := "binders.anyM fun binder => return (← inferType binder).getUsedConstants.any holes.contains"
    new := "binders.anyM fun _ => return false", check := "rule witness" },
  { file := statementFile, old := "binders.anyM fun binder => return (← inferType binder).getUsedConstants.any holes.contains"
    new := "binders.anyM fun _ => return true", check := "template" },
  { file := statementFile, old := "#[``Eq, ``Ne, ``Not, ``And, ``Or, ``Iff, ``Exists, ``LE.le, ``LT.lt, ``GE.ge, ``GT.gt, ``Membership.mem]"
    new := "#[``Eq, ``And]", check := "coverage" },
  { file := statementFile, old := "if aboutHole type then some \"a hypothesis about a hole inside its conclusion\" else none"
    new := "none", check := "rule witness" },
  { file := statementFile, old := "  | .letE .., _ => some \"a `let` inside its conclusion\"\n"
    new := "", check := "rule witness" },
  { file := statementFile, old := "      | .inductInfo induct => sub.getAppArgs.extract 0 induct.numParams\n"
    new := "", check := "coverage" },
  { file := statementFile, old := "info.type.getForallBody.isProp && "
    new := "", check := "template" },
  { file := statementFile, old := " && !vocabulary.contains info.name"
    new := "", check := "template" },
  { file := statementFile, old := " && inputs.any aboutHole then"
    new := " then", check := "coverage" },
  { file := statementFile, old := "return (conclusion.find? fun sub => (unsupported env aboutHole sub).isSome).bind (unsupported env aboutHole)"
    new := "return none", check := "rule witness" },
  { file := statementFile, old := "  forallTelescopeReducing headline fun _ conclusion => do"
    new := "  forallTelescope headline fun _ conclusion => do", check := "coverage" },
  { file := statementFile, old := "    if name == ``IO.RealWorld then return true\n"
    new := "", check := "rule statement" },
  { file := statementFile, old := "      | .defnInfo info => info.value.getUsedConstants\n"
    new := "", check := "rule statement" },
  { file := statementFile, old := "      | .inductInfo info => info.ctors.toArray\n"
    new := "", check := "rule statement" },
  { file := statementFile, old := "for module in (← getEnv).header.moduleNames.filter plan.isAgent do"
    new := "for module in (← getEnv).header.moduleNames.filter (fun _ => false) do", check := "rule statement" },
  { file := statementFile, old := "    if doesIO (← getEnv) type then"
    new := "    if false then", check := "rule statement" },
  { file := statementFile, old := "    if isHole info || isAboutHoles info then continue"
    new := "    if false then continue", check := "template" },
  { file := statementFile, old := "if let some (worlds, lambda, _) := (killParts? (← getEnv) info.type).filter fun _ => info.isTheorem then"
    new := "if let some (worlds, lambda, _) := (none : Option (Array Name × Expr × Expr)) then", check := "template" },
  { file := statementFile, old := "  | .forallE _ (.const world _) body _ => if isWorldClass env world then\n      \
      (killParts? env body).map fun (worlds, parts) => (#[world] ++ worlds, parts) else none\n"
    new := "", check := "template" },
  { file := statementFile, old := "=> if isWorldClass env world then\n"
    new := "=> if true then\n", check := "rule kill" },
  { file := statementFile, old := "(#[world] ++ worlds, parts)"
    new := "(worlds, parts)", check := "template" },
  { file := statementFile, old := "return worldsOf (← getEnv) (← getConstInfo headline).type == worlds"
    new := "return true", check := "rule kill" },
  { file := statementFile, old := "      if refutes.isEmpty then"
    new := "      if false then", check := "rule kill" },
  { file := statementFile, old := "    else if info.isTheorem && info.type.getUsedConstants.any externs.contains then"
    new := "    else if false then", check := "template" },
  { file := statementFile, old := "    else if !info.isTheorem && info.value?.any (·.hasSorry) then"
    new := "    else if false then", check := "rule statement" },
  { file := statementFile, old := "    unless covered.contains headline do"
    new := "    unless true do", check := "rule kill" },
  { file := statementFile, old := "(holes.filter (← getConstInfo headline).type.getUsedConstants.contains)[0]!"
    new := "holes[0]!", check := "rule kill" },
  { file := statementFile, old := "    unless covered.contains hole do"
    new := "    unless true do", check := "rule kill" },
  { file := statementFile, old := "headlines.findM? fun h => return (← getConstInfo h).type.getUsedConstants.contains hole with"
    new := "headlines.findM? fun _ => return false with", check := "rule kill" },
  { file := statementFile, old := "if let some extra := (← collectAxioms refuted).find? fun a => !standardAxioms.contains a then"
    new := "if let some extra := (none : Option Name) then", check := "rule kill" },
  { file := statementFile, old := "    if let some what ← nestsHypothesis holeSet type then"
    new := "    if let some what := (none : Option String) then", check := "rule witness" },
  { file := statementFile, old := "!witnesses.any (·.2.contains headline) then"
    new := "false then", check := "rule witness" },
  { file := statementFile, old := "    if (← needsWitness holeSet type) && !witnesses"
    new := "    if !witnesses", check := "template" },
  { file := statementFile, old := "(info.name, shown.map (·.1))"
    new := "(info.name, (shown.take 1).map (·.1))", check := "coverage" },
  { file := statementFile, old := "if let some extra := (← collectAxioms test).find? fun a => !standardAxioms.contains a && !isOwnNativeAxiom test a then"
    new := "if let some extra := (none : Option Name) then", check := "rule test" },
  { file := statementFile, old := "    unless tests.any (·.2 == claim) do"
    new := "    unless true do", check := "rule test" },
  { file := statementFile, old := "(\"definition_names\", toJson challenge.holes)"
    new := "(\"definition_names\", toJson (#[] : Array Name))", check := "template" },
  { file := statementFile, old := "(\"theorem_names\", toJson challenge.targets)"
    new := "(\"theorem_names\", toJson challenge.headlines)", check := "grade candidates" },
  { file := statementFile, old := "(\"permitted_axioms\", toJson standardAxioms)"
    new := "(\"permitted_axioms\", toJson (#[] : Array Name))", check := "template" },
  { file := statementFile, old := "let assuming := (classes.filter (!·.2.isEmpty)).map (·.1)"
    new := "let assuming := classes.map (·.1)", check := "template" },
  { file := statementFile, old := "        moduleOf env world != plan.world && !plan.worlds.any"
    new := "        false && !plan.worlds.any", check := "rule world" },
  { file := statementFile, old := " && !plan.worlds.any (·.1 == moduleOf env world) do"
    new := " do", check := "coverage" },
  { file := statementFile, old := "!plan.worlds.any (·.1 == moduleOf env world) do"
    new := "plan.worlds.isEmpty do", check := "coverage" },
  { file := statementFile, old := "        moduleOf env world != plan.world && !"
    new := "        !", check := "template" },
  { file := statementFile, old := ".toList.eraseDups.toArray"
    new := "", check := "coverage" },
  { file := statementFile, old := "(((getStructureInfo? env world).map (·.fieldNames)).getD #[])"
    new := "(#[] : Array Name)", check := "template" },
  { file := statementFile, old := "(plan.worlds.find? (·.1 == moduleOf env world)).map (·.2))"
    new := "(none : Option Name))", check := "coverage" },
  { file := statementFile, old := "(\"solution_module\", toJson plan.main)"
    new := "(\"solution_module\", toJson plan.challenge.module)", check := "claim comparatorReplays" },
  { file := statementFile, old := "c == ``Classical.choice || isNoncomputable env c"
    new := "isNoncomputable env c", check := "rule kill" },
  { file := statementFile, old := "c == ``Classical.choice || isNoncomputable env c"
    new := "c == ``Classical.choice", check := "rule kill" },
  { file := statementFile, old := " &&\n        ((Compiler.CSimp.ext.getState env).map.find? c).all (isNoncomputable env ·.toDeclName)"
    new := "", check := "coverage" },
  { file := statementFile, old := "(isNoncomputable env ·.toDeclName)"
    new := "(fun _ => false)", check := "rule kill" },
  { file := sourceFile, old := "#[``Parser.Module.header, ``Parser.Command.declaration,"
    new := "#[``Parser.Command.declaration,", check := "template" },
  { file := sourceFile, old := "``Parser.Module.header, ``Parser.Command.declaration,"
    new := "``Parser.Module.header,", check := "template" },
  { file := sourceFile, old := " ``Parser.Command.moduleDoc,\n"
    new := "\n", check := "coverage" },
  { file := sourceFile, old := "\n  ``Parser.Command.namespace, ``Parser.Command.section,"
    new := "\n  ``Parser.Command.section,", check := "template" },
  { file := sourceFile, old := "``Parser.Command.section, ``Parser.Command.end, ``Parser.Command.open,"
    new := "``Parser.Command.end, ``Parser.Command.open,", check := "template" },
  { file := sourceFile, old := "``Parser.Command.section, ``Parser.Command.end, "
    new := "``Parser.Command.section, ", check := "template" },
  { file := sourceFile, old := "``Parser.Command.end, ``Parser.Command.open,\n"
    new := "``Parser.Command.end,\n", check := "coverage" },
  { file := sourceFile, old := "\n  ``Parser.Command.variable, "
    new := "\n  ", check := "coverage" },
  { file := sourceFile, old := "``Parser.Command.universe, "
    new := "", check := "coverage" },
  { file := sourceFile, old := "``Parser.Command.include, "
    new := "", check := "coverage" },
  { file := sourceFile, old := " ``Parser.Command.attribute,\n"
    new := "\n", check := "coverage" },
  { file := sourceFile, old := ",\n  ``Parser.Command.set_option]"
    new := "]", check := "coverage" },
  { file := sourceFile, old := "#[`simp, `expose, `inline, `noinline, `specialize]"
    new := "#[`expose, `inline, `noinline, `specialize]", check := "coverage" },
  { file := sourceFile, old := "`simp, `expose, `inline"
    new := "`simp, `inline", check := "template" },
  { file := sourceFile, old := "`expose, `inline, `noinline"
    new := "`expose, `noinline", check := "coverage" },
  { file := sourceFile, old := "`inline, `noinline, `specialize]"
    new := "`inline, `specialize]", check := "coverage" },
  { file := sourceFile, old := ", `specialize]"
    new := "]", check := "coverage" },
  { file := sourceFile, old := "#[`maxRecDepth, `maxHeartbeats, "
    new := "#[`maxHeartbeats, ", check := "coverage" },
  { file := sourceFile, old := "`maxRecDepth, `maxHeartbeats, "
    new := "`maxRecDepth, ", check := "coverage" },
  { file := sourceFile, old := ", `linter.unusedVariables]"
    new := "]", check := "coverage" },
  { file := sourceFile, old := "#[\"meta\", \"unsafe\", "
    new := "#[\"unsafe\", ", check := "rule builds" },
  { file := sourceFile, old := "\"meta\", \"unsafe\", \"include_str\""
    new := "\"meta\", \"include_str\"", check := "rule builds" },
  { file := sourceFile, old := "\"unsafe\", \"include_str\", \"by_elab\""
    new := "\"unsafe\", \"by_elab\"", check := "rule builds" },
  { file := sourceFile, old := "\"include_str\", \"by_elab\", \"run_tac\""
    new := "\"include_str\", \"run_tac\"", check := "rule builds" },
  { file := sourceFile, old := "\"by_elab\", \"run_tac\", \"native_decide\"]"
    new := "\"by_elab\", \"native_decide\"]", check := "rule builds" },
  { file := sourceFile, old := ", \"native_decide\"]"
    new := "]", check := "rule builds" },
  { file := sourceFile, old := "#[`native, `config]"
    new := "#[`config]", check := "rule builds" },
  { file := sourceFile, old := "#[`native, `config]"
    new := "#[`native]", check := "rule builds" },
  { file := sourceFile, old := "[``Parser.Tactic.posConfigItem, ``Parser.Tactic.valConfigItem]"
    new := "[``Parser.Tactic.valConfigItem]", check := "rule builds" },
  { file := sourceFile, old := "[``Parser.Tactic.posConfigItem, ``Parser.Tactic.valConfigItem]"
    new := "[``Parser.Tactic.posConfigItem]", check := "rule builds" },
  { file := sourceFile, old := "tacticOptions.contains stx[1].getId"
    new := "tacticOptions.contains stx[0].getId", check := "rule builds" },
  { file := sourceFile, old := "[``Parser.Command.docComment, ``Parser.Term.attrKind]"
    new := "[``Parser.Term.attrKind]", check := "rule builds" },
  { file := sourceFile, old := "[``Parser.Command.docComment, ``Parser.Term.attrKind]"
    new := "[``Parser.Command.docComment]", check := "rule builds" },
  { file := sourceFile, old := "#[stx[0], stx[2]].findSome? unsupportedCommand"
    new := "#[stx[2]].findSome? unsupportedCommand", check := "rule builds" },
  { file := sourceFile, old := "#[stx[0], stx[2]].findSome? unsupportedCommand"
    new := "#[stx[0]].findSome? unsupportedCommand", check := "rule builds" },
  { file := sourceFile, old := "  if stx.isOfKind ``Parser.Command.in then #[stx[0], stx[2]].findSome? unsupportedCommand\n  else "
    new := "  ", check := "coverage" },
  { file := sourceFile, old := "then stx[1].getArgs.findSome? unsupportedCommand"
    new := "then none", check := "rule builds" },
  { file := sourceFile, old := "  else if stx.isOfKind ``Parser.Command.mutual then stx[1].getArgs.findSome? unsupportedCommand\n"
    new := "", check := "coverage" },
  { file := sourceFile, old := "else if commands.contains stx.getKind then none else some stx"
    new := "else none", check := "rule builds" },
  { file := sourceFile, old := "if head.isIdent then head.getId else Name.mkSimple head.getAtomVal"
    new := "Name.mkSimple head.getAtomVal", check := "template" },
  { file := sourceFile, old := "if head.isIdent then head.getId else Name.mkSimple head.getAtomVal"
    new := "head.getId", check := "coverage" },
  { file := sourceFile, old := "stx.isOfKind ``Parser.Term.attrInstance && !attributes.contains (attributeOf stx)"
    new := "false", check := "rule builds" },
  { file := sourceFile, old := "stx[0].isToken \"set_option\" && !options.contains stx[1].getId"
    new := "false", check := "rule builds" },
  { file := sourceFile, old := "(Command.mkState env) #[(header, messages.hasErrors)]"
    new := "(Command.mkState env) #[]", check := "rule builds" },
  { file := sourceFile, old := "#[``Parser.Command.namespace, ``Parser.Command.end"
    new := "#[``Parser.Command.end", check := "coverage" },
  { file := sourceFile, old := "``Parser.Command.end, ``Parser.Command.open]"
    new := "``Parser.Command.open]", check := "coverage" },
  { file := sourceFile, old := "``Parser.Command.end, ``Parser.Command.open]"
    new := "``Parser.Command.end]", check := "coverage" },
  { file := sourceFile, old := "(read.push (command, log.hasErrors))"
    new := "(read.push (command, false))", check := "rule builds" },
  { file := sourceFile, old := "for source in plan.modules.filter (plan.isAgent ·.module) do"
    new := "for source in plan.modules do", check := "template" },
  { file := sourceFile, old := "#[(header, messages.hasErrors)]"
    new := "#[(header, false)]", check := "rule builds" },
  { file := sourceFile, old := "(owners.getD i.module #[i])"
    new := "#[i]", check := "grade" },
  { file := sourceFile, old := "owners.getD i.module #[i]"
    new := "owners.getD i.module #[]", check := "template" },
  { file := sourceFile, old := "    owners := owners.insert source.module imports\n"
    new := "", check := "grade" },
  { file := sourceFile, old := "    unsafe enableInitializersExecution\n    let (env, messages) ← processHeaderCore"
    new := "    let (env, messages) ← processHeaderCore", check := "template" },
  { file := sourceFile, old := "processHeaderCore header.startPos imports header.isModule {} messages input\n    let read"
    new := "processHeaderCore header.startPos header.imports header.isModule {} messages input\n    let read",
    check := "grade" },
  { file := planFile, old := "  unsafe enableInitializersExecution\n  importModules"
    new := "  importModules", check := "template" },
  { file := sourceFile, old := "  unsafe enableInitializersExecution\n  let (env, messages) ← processHeaderCore"
    new := "  let (env, messages) ← processHeaderCore", check := "template" },
  { file := sourceFile, old := "if plan.isAgent i.module then { i with module := plan.challenge.module } else i"
    new := "i", check := "template" },
  { file := sourceFile, old := "if let some error := state.commandState.messages.toList.find? (·.severity == .error) then"
    new := "if let some error := (none : Option Message) then", check := "template" },
  { file := sourceFile, old := "!info.isTheorem && "
    new := "", check := "coverage" },
  { file := sourceFile, old := "(← isProof e)"
    new := "false", check := "coverage" },
  { file := sourceFile, old := "if expected == some (← inEnv program.env (shapeOf info)) then return #[]"
    new := "if true then return #[]", check := "template" },
  { file := sourceFile, old := "moduleOf program.env info.name == plan.main"
    new := "true", check := "template" },
  { file := sourceFile, old := "← (info.value? (allowOpaque := true)).mapM erased"
    new := "← pure none", check := "template" },
  { file := lintFile, old := " ++ (← mainProblems plan program)"
    new := "", check := "template" },
  { file := lakeFile, old := "let read ← if step == \"lint\" then run \"builds\" else pure 0"
    new := "let read ← pure 0", check := "rule builds" },
  { file := lakeFile, old := "  unless read == 0 do return read\n"
    new := "", check := "grade candidates" },
  { file := lakeFile, old := "  runBuild do return Job.mixArray (← roots.mapM fun mod => return (← mod.olean.fetch).map fun _ => ())\n"
    new := "", check := "grade" },
  { file := lakeFile, old := "(\"precompileImports\", config.precompileImports), "
    new := "", check := "template" },
  { file := lakeFile, old := "if lib.config.roots == #[world] && [\"moreLinkObjs\", \"precompileModules\"].contains field then none"
    new := "if false then none", check := "template" },
  { file := lakeFile, old := "if lib.config.roots == #[world] && [\"moreLinkObjs\""
    new := "if lib.name == `World && [\"moreLinkObjs\"", check := "claim dependenciesGraded" },
  { file := lakeFile, old := "let world := challenge.name.getPrefix ++ `World"
    new := "let world := `World", check := "claim dependenciesGraded" },
  { file := lakeFile, old := "other.keyName != owner.keyName && "
    new := "", check := "coverage" },
  { file := lakeFile, old := "      if (routesOf lib.config.toLeanConfig lib.config.precompileModules).isEmpty then continue\n"
    new := "", check := "coverage" },
  { file := lakeFile, old := "  for owner in packages do"
    new := "  for owner in #[pkg] do", check := "coverage" },
  { file := lakeFile, old := "other.leanLibs.any (·.name == lib.name)"
    new := "false", check := "coverage" },
  { file := lakeFile, old := "  unless moved.isEmpty do error"
    new := "  unless true do error", check := "template" },
  { file := lakeFile, old := " ++\n    (pkg.leanExes.filter (·.config.srcDir.toString != \".\")).map (s!\"lean_exe {·.name} sets srcDir\")"
    new := "", check := "template" },
  { file := lakeFile, old := "[\"moreLinkObjs\", \"precompileModules\"]"
    new := "[\"moreLinkObjs\", \"precompileModules\", \"moreLinkArgs\"]", check := "template" },
  { file := lakeFile, old := "  (pkg.leanExes.flatMap fun exe => (routesOf exe.config.toLeanConfig false).map (s!\"lean_exe {exe.name} sets {·}\")) ++\n"
    new := "", check := "template" },
  { file := lakeFile, old := "  (routesOf pkg.config.toLeanConfig pkg.config.precompileModules).map (s!\"package {pkg.baseName} sets {·}\") ++\n"
    new := "", check := "template" },
  { file := lakeFile, old := " ++\n  pkg.externLibs.map (s!\"extern_lib {·.name} links a library\")"
    new := "", check := "template" },
  { file := lakeFile, old := "  unless unlisted.isEmpty do error"
    new := "  unless true do error", check := "template" },
  { file := programFile, old := "return if lib.components.isPrefixOf file.components then trusted.insert module else trusted"
    new := "return trusted", check := "template" },
  { file := programFile, old := "return if lib.components.isPrefixOf file.components then trusted.insert module else trusted"
    new := "return trusted.insert module", check := "template" },
  { file := programFile, old := "if program.trusted.contains module then #[] else data.constNames.filterMap program.env.find?"
    new := "data.constNames.filterMap program.env.find?", check := "template" },
  { file := programFile, old := "((info.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[] ++"
    new := "#[] ++", check := "template" },
  { file := programFile, old := "allowOpaque := true"
    new := "allowOpaque := false", check := "rule runs" },
  { file := programFile, old := "(Compiler.getImplementedBy? env name).toArray ++ (if"
    new := "(if", check := "rule runs" },
  { file := programFile, old := "(if env.contains unsafeRec then #[unsafeRec] else #[]) ++"
    new := "", check := "rule runs" },
  { file := programFile, old := "(swaps.filter (·.1 == name)).map (·.2)"
    new := "#[]", check := "rule runs" },
  { file := programFile, old := "  | none | some (.thmInfo _) => #[]"
    new := "  | none => #[]", check := "rule runs" },
  { file := programFile, old := "info.safety == .partial"
    new := "true", check := "rule runs" },
  { file := programFile, old := "(isCtorIdxCore? env name).isSome && target == name.str \"_impl\""
    new := "false", check := "coverage" },
  { file := programFile, old := "  if isNoncomputable env `main then"
    new := "  if false then", check := "rule runs" },
  { file := programFile, old := "if let some symbol := getExportNameFor? env info.name then"
    new := "if let some symbol := (none : Option Name) then", check := "rule runs" },
  { file := programFile, old := "if let some extra := (← collectAxioms info.name).find? (!standardAxioms.contains ·) then"
    new := "if let some extra := (none : Option Name) then", check := "rule runs" },
  { file := programFile, old := "if isExtern env name && !(challenge.externs.contains name ||"
    new := "if isExtern env name && !(false ||", check := "template" },
  { file := programFile, old := "if isExtern env name && !(challenge.externs.contains name ||"
    new := "if !(challenge.externs.contains name ||", check := "template" },
  { file := programFile, old := " || plan.worlds.any (·.1 == moduleOf env name)) then"
    new := ") then", check := "coverage" },
  { file := programFile, old := "plan.worlds.any (·.1 == moduleOf env name)"
    new := "plan.worlds.any fun _ => true", check := "coverage" },
  { file := programFile, old := "if let some target := Compiler.getImplementedBy? env name then"
    new := "if let some target := (none : Option Name) then", check := "rule runs" },
  { file := programFile, old := "if let some base := Compiler.isUnsafeRecName? name then"
    new := "if let some base := (none : Option Name) then", check := "rule runs" },
  { file := lintFile, old := "tested.walk swaps (← getConstInfo test).type.getUsedConstants"
    new := "tested.walk swaps #[]", check := "rule test" },
  { file := programFile, old := "if implemented && !reached.contains hole then"
    new := "if false then", check := "rule runs" },
  { file := programFile, old := "if implemented && !reached.contains hole then"
    new := "if !reached.contains hole then", check := "rule pending" },
  { file := lintFile, old := "return if problems.isEmpty then 0 else 1"
    new := "return 0", check := "rule statement" },
  { file := lintFile, old := "  if isHole info then\n"
    new := "  if false then\n", check := "rule pending" },
  { file := lintFile, old := "  if (← collectAxioms name).contains ``sorryAx then"
    new := "  if false then", check := "rule pending" },
  { file := lintFile, old := "let errors := challenge.problems ++ runs"
    new := "let errors := runs", check := "rule runs" },
  { file := lintFile, old := "return if !errors.isEmpty then 1 else if !pending.isEmpty then 2 else 0"
    new := "return if !pending.isEmpty then 2 else if !errors.isEmpty then 1 else 0", check := "rule runs" },
  { file := lakeFile, old := "  unless cached.isEmpty do error"
    new := "  unless true do error", check := "template" },
  { file := lakeFile, old := "  unless exe.root.name == main do error"
    new := "  unless true do error", check := "template" },
  { file := lakeFile, old := "let main := challenge.name.getPrefix ++ `Main"
    new := "let main := `Main", check := "claim dependenciesGraded" },
  { file := lakeFile, old := "#[challenge.name, world, main].find? dep.isBuildableModule then"
    new := "#[challenge.name, world, main].find? (fun _ => false) then", check := "coverage" },
  { file := lakeFile, old := "for dep in (← getWorkspace).packages.filter (!·.isRoot) do"
    new := "for dep in (← getWorkspace).packages do", check := "template" },
  { file := lakeFile, old := "#[challenge.name, world, main].find?"
    new := "#[world, main].find?", check := "coverage" },
  { file := lakeFile, old := "#[challenge.name, world, main].find?"
    new := "#[challenge.name, main].find?", check := "coverage" },
  { file := lakeFile, old := "#[challenge.name, world, main].find?"
    new := "#[challenge.name, world].find?", check := "coverage" },
  { file := lakeFile, old := "#[challenge.name, world, main].find?"
    new := "#[`Challenge, `World, `Main].find?", check := "coverage" },
  { file := lakeFile, old := "(rootsNamed dep \"Challenge\")[0]?.bind"
    new := "(none : Option Name).bind", check := "coverage" },
  { file := lakeFile, old := "(← closureOf #[root]).find? (·.name == root.name.getPrefix ++ `World)"
    new := "dep.findModule? (root.name.getPrefix ++ `World)", check := "coverage" },
  { file := lakeFile, old := "(·.name == root.name.getPrefix ++ `World)"
    new := "(·.name == `World)", check := "coverage" },
  { file := lakeFile, old := "if dep.config.lintDriver == \"software_challenge/lint\" then"
    new := "if true then", check := "coverage" },
  { file := lakeFile, old := "    gradedOnly pkg roots\n"
    new := "", check := "coverage" },
  { file := lakeFile, old := "(challenge.name.getPrefix ++ `Solution).isPrefixOf mod.name"
    new := "(`Solution).isPrefixOf mod.name", check := "claim dependenciesGraded" },
  { file := lakeFile, old := "(← closureOf #[mod]).all (!isAgent ·)"
    new := "!isAgent mod", check := "rule builds" },
  { file := lakeFile, old := "(← closureOf #[mod]).all (!isAgent ·)"
    new := "true", check := "rule builds" },
  { file := lakeFile, old := "let readable ← (← closureOf roots)"
    new := "let readable ← (← closureOf #[challenge])", check := "grade" },
  { file := lakeFile, old := "mod.pkg.keyName == dep.keyName && "
    new := "", check := "coverage" },
  { file := lakeFile, old := "!graded.any (·.name == mod.name)"
    new := "false", check := "coverage" },
  { file := lakeFile, old := "closureOf (#[root] ++ mains)"
    new := "closureOf #[root]", check := "coverage" },
  { file := lakeFile, old := ".map (·.name, dep.baseName)"
    new := ".map (·.name, Name.anonymous)", check := "coverage" },
  { file := lakeFile, old := "let step := if args == [\"statement\"] then \"statement\" else \"lint\""
    new := "let step := if args.isEmpty then \"lint\" else \"lint\"", check := "grade" },
  { file := lakeFile, old := "let roots := if step == \"statement\" then #[challenge] else #[challenge, main]"
    new := "let roots := #[challenge, main]", check := "grade" },
  { file := lakeFile, old := "if mod.pkg.keyName == pkg.keyName && !found.any"
    new := "if !found.any", check := "coverage" },
  { file := gradeFile, old := "  unless status.exitCode == 0 && status.stdout.isEmpty do"
    new := "  unless true do", check := "grade base" },
  { file := gradeFile, old := "    if ← (steps / file).pathExists then IO.FS.removeFile (steps / file)\n"
    new := "    pure ()\n", check := "grade base" },
  { file := gradeFile, old := "  unless (← run context.lake #[\"lint\", \"--\", \"statement\"] base) == 0 do"
    new := "  unless true do", check := "grade base" },
  { file := gradeFile, old := "    | [\"Solution.lean\"] => true"
    new := "    | [\"Solution.lean\"] => false", check := "grade" },
  { file := gradeFile, old := "    | \"Solution\" :: rest => rest.getLast?.any (·.endsWith \".lean\")"
    new := "    | \"Solution\" :: _ => true", check := "rule owned" },
  { file := gradeFile, old := "    | \"Solution\" :: rest => rest.getLast?.any (·.endsWith \".lean\")"
    new := "    | \"Solution\" :: _ => false", check := "grade" },
  { file := gradeFile, old := "  agent.isPrefixOf (components path) && match"
    new := "  match", check := "grade" },
  { file := gradeFile, old := "  if (← unowned context agent #[\"HEAD\", candidate]).isEmpty then return packagePrefix"
    new := "  if false then return packagePrefix", check := "grade" },
  { file := gradeFile, old := "let agent := components packagePrefix ++ (components facts.challenge).dropLast"
    new := "let agent := components packagePrefix", check := "claim dependenciesGraded" },
  { file := gradeFile, old := "  if files.isEmpty then"
    new := "  if false then", check := "grade base" },
  { file := gradeFile, old := "  let hidden := facts.dependencies.filter fun dependency => coveredRoots.any (within dependency.real ·)"
    new := "  let hidden : Array Dependency := #[]", check := "grade sandbox" },
  { file := gradeFile, old := "match rejection? out.exitCode (out.stdout ++ \"\\n\" ++ out.stderr) with"
    new := "match (none : Option (String × String)) with", check := "grade candidates" },
  { file := gradeFile, old := "  guarded context \"lake lint\" (lintStage context checkout)\n"
    new := "", check := "grade candidates" }]

def Mutant.dir (mutant : Mutant) : String := s!"mutant-{hash (mutant.file, mutant.old, mutant.new, mutant.check)}"

def lineOfText (text old : String) : Nat := (((text.splitOn old).headD "").splitOn "\n").length

def mutantRun (context : Context) (checks : Array (String × (Context → Check String))) (mutant : Mutant) :
    Check String := do
  let some (_, check) := checks.find? (·.1 == mutant.check) | throw s!"no check is named {mutant.check}"
  let text ← IO.FS.readFile (context.lsc / mutant.file)
  unless (text.splitOn mutant.old).length == 2 do
    throw s!"{mutant.file} contains `{mutant.old}` {(text.splitOn mutant.old).length - 1} times, so the mutant names \
      no single place. Quote one place exactly, then run `lake test -- mutants`"
  let root := context.dir mutant.dir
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
