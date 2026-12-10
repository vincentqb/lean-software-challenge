import SoftwareChallenge.Program

namespace SoftwareChallenge

open Lean Elab Meta

def buildTime : Array (Name × String) := #[(``Parser.Command.eval, "#eval"), (``Parser.Command.evalBang, "#eval!"),
  (``runCmd, "run_cmd"), (``runElab, "run_elab"), (``runMeta, "run_meta"), (``byElab, "by_elab"),
  (``Parser.Tactic.runTac, "run_tac"), (``Parser.Command.elab, "elab"), (``Parser.Command.elab_rules, "elab_rules"),
  (``Parser.Command.macro, "macro"), (``Parser.Command.macro_rules, "macro_rules"), (``Parser.Command.syntax, "syntax"),
  (``Parser.Command.syntaxCat, "declare_syntax_cat"), (``Parser.Command.notation, "notation"),
  (``Parser.Command.mixfix, "infix")]

def builtWith (stx : Syntax) : Option String :=
  if stx.isToken "meta" then some "meta"
  else if stx.isIdent && stx.getId == `compiler.checkMeta then some "compiler.checkMeta"
  else (buildTime.find? (·.1 == stx.getKind)).map (·.2)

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
  let agents := plan.modules.filter (isAgent ·.module)
  unsafe enableInitializersExecution
  let env ← importModules (agents.map ({ module := ·.module })) {} (loadExts := true)
  agents.flatMapM fun source => do
    let input := Parser.mkInputContext (← IO.FS.readFile source.file) source.file
    let (header, parser, _) ← Parser.parseHeader input
    let read ← readCommands input parser (Command.mkState env) #[(header, false)]
    return read.filterMap fun (command, broken) =>
      let found := (command.find? (builtWith · |>.isSome)).getD command
      let place := s!"{source.file}:{(input.fileMap.toPosition (found.getPos?.getD 0)).line}"
      let problem := fun (what why fix : String) => some { rule := .builds, place, what, why, fix, next := "lake lint" }
      match broken, builtWith found with
      | true, _ => problem "LSC cannot read this command with the syntax of Lean and of the owner's modules"
        "so it cannot tell whether code of the agent runs while Lean builds"
        "Write it in the syntax of Lean and of the owner's modules alone"
      | false, some construct => problem s!"`{construct}` runs code of the agent while Lean builds the solution"
        "so the build does what no headline states and no check reads"
        s!"Delete the `{construct}`, and write the solution in the syntax of Lean and of the owner's modules alone"
      | false, none => none

def erased (e : Expr) : MetaM Expr :=
  transform e (pre := fun e => do
    return if !e.hasLooseBVars && (← isProof e) then .done (mkConst `proof) else .continue)

def shapeOf (info : ConstantInfo) : MetaM (Expr × Option Expr) := do
  return (← erased info.type, ← (info.value? (allowOpaque := true)).mapM erased)

def mainProblems (plan : Plan) (program : Program) : IO (Array Problem) := do
  let file := plan.fileOf plan.main
  let input := Parser.mkInputContext (← IO.FS.readFile file) file
  let ((header : HeaderSyntax), parser, messages) ← Parser.parseHeader input
  let imports := header.imports.map fun i => if isAgent i.module then { i with module := plan.challenge.module } else i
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
      against Solution than against {plan.challenge.module} alone"
      "Delete the instances and attributes of Solution that it picks up"

end SoftwareChallenge
