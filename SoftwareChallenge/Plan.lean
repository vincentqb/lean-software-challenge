import Lean
import SoftwareChallenge.Syntax

namespace SoftwareChallenge

open Lean Meta

structure Source where
  module : Name
  file : String
  deriving FromJson

structure Plan where
  packageDir : String
  stepDir : String
  challenge : Source
  main : Name
  modules : Array Source
  worlds : Array (Name × Name)
  deriving FromJson

def Plan.load (file : System.FilePath) : IO Plan := do
  match Json.parse (← IO.FS.readFile file) >>= fromJson? with
  | .ok plan => return plan
  | .error problem => throw (.userError s!"{file}: {problem}")

def Plan.owns (plan : Plan) (module : Name) : Bool := plan.modules.any (·.module == module)

def Plan.world (plan : Plan) : Name := plan.challenge.module.getPrefix ++ `World

def Plan.solution (plan : Plan) : Name := plan.challenge.module.getPrefix ++ `Solution

def Plan.isAgent (plan : Plan) (module : Name) : Bool := plan.solution.isPrefixOf module

def Plan.agentFiles (plan : Plan) : String :=
  let file := fun (name : String) => ((System.FilePath.mk plan.challenge.file).withFileName name).toString
  s!"{file "Solution.lean"} or a module under {file "Solution"}/"

def Plan.fileOf (plan : Plan) (module : Name) : String :=
  ((plan.modules.find? (·.module == module)).map (·.file)).getD module.toString

def envOf (modules : Array Name) : IO Environment := do
  unsafe enableInitializersExecution
  importModules (modules.map ({ module := · })) {} (loadExts := true)

def inEnv {α : Type} (env : Environment) (action : MetaM α) : IO α := do
  let (value, _) ← (action.run' {} {}).toIO { fileName := "", fileMap := default } { env }
  return value

def lineOf (name : Name) : CoreM Nat := do
  return ((← findDeclarationRanges? name).map (·.range.pos.line)).getD 0

def Plan.place (plan : Plan) (name : Name) : CoreM String := do
  return s!"{plan.fileOf (moduleOf (← getEnv) name)}:{← lineOf name}"

def isWritten (name : Name) : CoreM Bool := do
  return (← findDeclarationRangesCore? name).any fun ranges => ranges.range != ranges.selectionRange

def declaredIn (module : Name) : CoreM (Array ConstantInfo) := do
  let env ← getEnv
  let some index := env.getModuleIdx? module | return #[]
  let found := env.header.moduleData[index.toNat]!.constNames.filterMap env.find?
  let lines ← found.mapM (lineOf ·.name)
  return ((found.zip lines).qsort (·.2 < ·.2)).map (·.1)

def writtenIn (module : Name) : CoreM (Array ConstantInfo) := do
  (← declaredIn module).filterM (isWritten ·.name)

def shown (expr : Expr) : MetaM String := do
  return (← ppExpr expr).pretty 10000

end SoftwareChallenge
