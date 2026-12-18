import SoftwareChallenge.Program

namespace SoftwareChallenge

open Lean Elab Meta

def commands : Array Name := #[``Parser.Module.header, ``Parser.Command.declaration, ``Parser.Command.moduleDoc,
  ``Parser.Command.namespace, ``Parser.Command.section, ``Parser.Command.end, ``Parser.Command.open,
  ``Parser.Command.variable, ``Parser.Command.universe, ``Parser.Command.include, ``Parser.Command.attribute,
  ``Parser.Command.set_option]

def attributes : Array Name := #[`simp, `expose, `inline, `noinline, `specialize]

def options : Array Name := #[`maxRecDepth, `maxHeartbeats, `linter.unusedVariables]

def keywords : Array String := #["meta", "unsafe", "include_str", "by_elab", "run_tac", "native_decide"]

def tacticOptions : Array Name := #[`native, `config]

partial def keyword : Syntax → Option String
  | .atom _ value => some value
  | .node _ kind args => if [``Parser.Command.docComment, ``Parser.Term.attrKind].contains kind
    then none else args.findSome? keyword
  | _ => none

partial def unsupportedCommand (stx : Syntax) : Option Syntax :=
  if stx.isOfKind ``Parser.Command.in then #[stx[0], stx[2]].findSome? unsupportedCommand
  else if stx.isOfKind ``Parser.Command.mutual then stx[1].getArgs.findSome? unsupportedCommand
  else if commands.contains stx.getKind then none else some stx

def attributeOf (stx : Syntax) : Name :=
  (stx[1].getHead?.map fun head => if head.isIdent then head.getId else Name.mkSimple head.getAtomVal).getD .anonymous

def unbuilt (command : Syntax) : Option (Syntax × String × String) :=
  let listed := fun (names : Array Name) => ", ".intercalate (names.toList.map toString)
  if let some found := command.find? fun stx => keywords.any stx.isToken then
    some (found, s!"`{found.getAtomVal}` is a keyword", s!"write the solution without the keywords {", ".intercalate keywords.toList}")
  else if let some found := command.find? fun stx =>
      [``Parser.Tactic.posConfigItem, ``Parser.Tactic.valConfigItem].contains stx.getKind &&
        tacticOptions.contains stx[1].getId then
    some (found, s!"`{found[1].getId}` is a tactic option",
      s!"set only the tactic options other than {listed tacticOptions}")
  else if let some found := unsupportedCommand command then
    some (found, s!"`{(keyword found).getD ""}` is a command", "write the solution with declarations, module docs, \
      namespace, section, end, open, variable, universe, include, attribute, set_option, mutual and `in` alone")
  else if let some found := command.find? fun stx =>
      stx.isOfKind ``Parser.Term.attrInstance && !attributes.contains (attributeOf stx) then
    some (found, s!"`@[{attributeOf found}]` is an attribute", s!"use only the attributes {listed attributes}")
  else (command.find? fun stx => stx[0].isToken "set_option" && !options.contains stx[1].getId).map fun found =>
    (found, s!"`set_option {found[1].getId}` is an option", s!"set only the options {listed options}")

def scoping : Array Name := #[``Parser.Command.namespace, ``Parser.Command.end, ``Parser.Command.open]

partial def readCommands (input : Parser.InputContext) (parser : Parser.ModuleParserState) (state : Command.State)
    (read : Array (Syntax × Bool)) : IO (Array (Syntax × Bool)) := do
  let scope := state.scopes.head!
  let (command, parser, log) := Parser.parseCommand input {
    env := state.env, options := scope.opts, currNamespace := scope.currNamespace
    openDecls := scope.openDecls } parser {}
  if Parser.isTerminalCommand command then return read
  let elaborate := if scoping.contains command.getKind then Command.elabCommandTopLevel command else pure ()
  let elaborated ← ((elaborate {
    fileName := input.fileName, fileMap := input.fileMap, snap? := none, cancelTk? := none }).run state).toBaseIO
  readCommands input parser ((elaborated.toOption.map (·.2)).getD state) (read.push (command, log.hasErrors))

def builtProblems (plan : Plan) : IO (Array Problem) := do
  let mut owners : NameMap (Array Import) := {}
  let mut problems := #[]
  for source in plan.modules.filter (plan.isAgent ·.module) do
    let input := Parser.mkInputContext (← IO.FS.readFile source.file) source.file
    let ((header : HeaderSyntax), parser, messages) ← Parser.parseHeader input
    let imports := (header.imports.toList.flatMap fun i => (owners.getD i.module #[i]).toList).eraseDups.toArray
    owners := owners.insert source.module imports
    unsafe enableInitializersExecution
    let (env, messages) ← processHeaderCore header.startPos imports header.isModule {} messages input
    let read ← readCommands input parser (Command.mkState env) #[(header, messages.hasErrors)]
    problems := problems ++ read.filterMap fun (command, broken) => do
      let (found, what, why, fix) ← if broken then some (command, "LSC cannot read this command with the syntax of Lean \
        and of the owner's modules", "so it cannot tell whether code of the agent runs while Lean builds",
        "Write it in the syntax of Lean and of the owner's modules alone")
        else (unbuilt command).map fun (found, what, fix) => (found, s!"{what} that the agent's files may not use",
          "so the build may do what no check reads", s!"Delete it, and {fix}")
      let place := s!"{source.file}:{(input.fileMap.toPosition (found.getPos?.getD 0)).line}"
      return { rule := .builds, place, what, why, fix, next := "lake lint" }
  return problems

def erased (e : Expr) : MetaM Expr :=
  transform e (pre := fun e => do
    return if !e.hasLooseBVars && (← isProof e) then .done (mkConst `proof) else .continue)

def shapeOf (info : ConstantInfo) : MetaM (Expr × Option Expr) := do
  return (← erased info.type, ← (info.value? (allowOpaque := true)).mapM erased)

def mainProblems (plan : Plan) (program : Program) : IO (Array Problem) := do
  let file := plan.fileOf plan.main
  let input := Parser.mkInputContext (← IO.FS.readFile file) file
  let ((header : HeaderSyntax), parser, messages) ← Parser.parseHeader input
  let imports := header.imports.map fun i =>
    if plan.isAgent i.module then { i with module := plan.challenge.module } else i
  unsafe enableInitializersExecution
  let (env, messages) ← processHeaderCore header.startPos imports header.isModule {} messages input
    (mainModule := plan.main)
  let state ← IO.processCommands input parser (Command.mkState env messages)
  let problem := fun (line : Nat) (what fix : String) => #[{
    rule := .runs, place := s!"{file}:{line}", what, fix, next := "lake lint"
    why := "so the agent's modules change what the owner's main runs" : Problem }]
  if let some error := state.commandState.messages.toList.find? (·.severity == .error) then
    return problem error.pos.line s!"{plan.main} does not elaborate against {plan.challenge.module} alone: \
      {(← error.data.toString).trimAscii}" s!"Make {plan.main} use only the holes and the owner's modules"
  let reference := state.commandState.env
  let written := program.declared.filter fun info => !info.isTheorem && moduleOf program.env info.name == plan.main
  written.flatMapM fun info => do
    let expected ← (reference.find? info.name).mapM fun info => inEnv reference (shapeOf info)
    if expected == some (← inEnv program.env (shapeOf info)) then return #[]
    return problem (← inEnv program.env (lineOf info.name)) s!"{privateToUserName info.name} elaborates otherwise \
      against {plan.solution} than against {plan.challenge.module} alone"
      s!"Delete the instances and attributes of {plan.solution} that it picks up"

end SoftwareChallenge
