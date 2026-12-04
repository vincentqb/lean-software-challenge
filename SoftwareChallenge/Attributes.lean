module

public meta import Lean
public import SoftwareChallenge.Tests

public section
meta section

open Lean Elab Term

namespace SoftwareChallenge

inductive LinkKind where
  | kills | witness | tests
  deriving BEq

structure Link where
  kind : LinkKind
  source : Name
  target : Name
  line : Nat

initialize linksExt : SimplePersistentEnvExtension Link (Array Link) ←
  registerSimplePersistentEnvExtension { addEntryFn := Array.push, addImportedFn := Array.flatten }

def links (env : Environment) (kind : LinkKind) : Array (Name × Name) :=
  ((linksExt.getState env).filter (·.kind == kind)).map fun link => (link.source, link.target)

syntax (name := kills) "kills " ident : attr

syntax (name := witness) "witness " ident : attr

syntax (name := tests) "tests" : attr

def linking (name : Name) (kind : LinkKind) (descr : String) : IO Unit :=
  registerBuiltinAttribute { name, descr, add := fun declaration stx _ => do
    let target ← if kind == .tests then pure declaration
      else withoutExporting (realizeGlobalConstNoOverloadWithInfo stx[1])
    let line := ((← getFileMap).toPosition (stx.getPos?.getD 0)).line
    modifyEnv (linksExt.addEntry · { kind, source := declaration, target, line }) }

initialize linking `kills .kills "marks a kill of the headline it names"

initialize linking `witness .witness "marks a witness of the headline it names"

initialize linking `tests .tests "marks an IO test that `lake test` runs"

def sourceOf (module : Name) : String := "/".intercalate (module.components.map toString) ++ ".lean"

syntax (name := testsMain) "SoftwareChallenge.testsMain" : term

@[term_elab testsMain] def elabTestsMain : TermElab := fun _ expectedType? => do
  let env ← getEnv
  let tests ← ((linksExt.getState env).filter (·.kind == .tests)).mapM fun link => do
    let module := ((env.getModuleIdxFor? link.source).map (env.header.moduleNames[·.toNat]!)).getD env.mainModule
    `(($(quote s!"{sourceOf module}:{link.line}"), $(quote link.source.toString), $(mkCIdent link.source)))
  elabTerm (← `(SoftwareChallenge.runTests #[$tests,*])) expectedType?

end SoftwareChallenge
