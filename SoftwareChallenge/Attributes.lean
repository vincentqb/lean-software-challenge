module

public meta import Lean
public import SoftwareChallenge.Tests

public section
meta section

open Lean Elab Term Meta

namespace SoftwareChallenge

inductive LinkKind where
  | kills | witness | tests
  deriving BEq

structure Link where
  kind : LinkKind
  source : Name
  target : Name
  line : Nat := 0
  replaced : Array Name := #[]

initialize linksExt : SimplePersistentEnvExtension Link (Array Link) ←
  registerSimplePersistentEnvExtension { addEntryFn := Array.push, addImportedFn := Array.flatten }

def links (env : Environment) (kind : LinkKind) : Array (Name × Name) :=
  ((linksExt.getState env).filter (·.kind == kind)).map fun link => (link.source, link.target)

def replacements (env : Environment) : Array (Name × Name × Name) :=
  (linksExt.getState env).flatMap fun link => link.replaced.map (link.source, link.target, ·)

syntax (name := tests) "tests" : attr

initialize registerBuiltinAttribute {
  name := `tests, descr := "marks an IO test that `lake test` runs"
  add := fun declaration stx _ => do
    let line := ((← getFileMap).toPosition (stx.getPos?.getD 0)).line
    modifyEnv (linksExt.addEntry · { kind := .tests, source := declaration, target := declaration, line }) }

def record (kind : LinkKind) (target : Name) (replaced : Array Name := #[]) : TermElabM Unit := do
  let some source ← getDeclName? | return
  modifyEnv (linksExt.addEntry · { kind, source, target, replaced })

syntax (name := killStatement) "kill " ident (ppSpace Lean.Parser.Term.namedArgument)+ : term

@[term_elab killStatement] def elabKill : TermElab := fun stx _ => do
  let headline ← realizeGlobalConstNoOverloadWithInfo stx[1]
  let mut statement := (← getConstInfo headline).type
  let mut replaced := #[]
  for argument in stx[2].getArgs do
    let hole ← realizeGlobalConstNoOverloadWithInfo argument[1]
    let wrong ← elabTermEnsuringType argument[3] (← getConstInfo hole).type
    synthesizeSyntheticMVarsNoPostponing
    statement := statement.replace fun expr => if expr.isConstOf hole then some wrong else none
    replaced := replaced.push hole
  record .kills headline replaced
  instantiateMVars (mkNot statement)

def witnessOf (headline : Expr) : MetaM (Option Expr) :=
  forallTelescopeReducing headline fun binders conclusion => do
    let hypotheses := if conclusion.isFalse then binders.pop else binders
    let some last ← hypotheses.reverse.findM? fun binder => do isProp (← inferType binder) | return none
    withNewBinderInfos (binders.map (·.fvarId!, .default)) do
      some <$> (binders.takeWhile (· != last)).foldrM (init := ← inferType last) fun binder body => do
        mkAppM ``Exists #[← mkLambdaFVars #[binder] body]

syntax (name := witnessStatement) "witness " ident : term

@[term_elab witnessStatement] def elabWitness : TermElab := fun stx _ => do
  let headline ← realizeGlobalConstNoOverloadWithInfo stx[1]
  record .witness headline
  return (← witnessOf (← getConstInfo headline).type).getD (mkConst ``True)

def sourceOf (module : Name) : String := "/".intercalate (module.components.map toString) ++ ".lean"

syntax (name := testsMain) "SoftwareChallenge.testsMain" : term

@[term_elab testsMain] def elabTestsMain : TermElab := fun _ expectedType? => do
  let env ← getEnv
  let tests ← ((linksExt.getState env).filter (·.kind == .tests)).mapM fun link => do
    let module := ((env.getModuleIdxFor? link.source).map (env.header.moduleNames[·.toNat]!)).getD env.mainModule
    `(($(quote s!"{sourceOf module}:{link.line}"), $(quote link.source.toString), $(mkCIdent link.source)))
  elabTerm (← `(SoftwareChallenge.runTests #[$tests,*])) expectedType?

end SoftwareChallenge
