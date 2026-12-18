module

public meta import Lean

public section
meta section

open Lean Elab Term Meta

namespace SoftwareChallenge

def isHoleValue : Expr → Bool
  | .lam _ _ body _ => isHoleValue body
  | value => value.isAppOf ``sorryAx

def isHole : ConstantInfo → Bool
  | .defnInfo info => isHoleValue info.value
  | _ => false

def killLambda (holes : Array Name) (headline : ConstantInfo) (hole : Name) : MetaM (Option Expr) := do
  let names := headline.type.getUsedConstants.filter holes.contains
  let some index := names.findIdx? (· == hole) | return none
  let types ← names.mapM fun name => inferType ((headline.type.find? (·.isConstOf name)).get!)
  withLocalDeclsDND (names.zip types) fun variables => do
    let body := headline.type.replace fun e => (e.constName?.bind fun name => names.findIdx? (· == name)).map (variables[·]!)
    let others := (variables.toList.eraseIdx index).toArray
    let unknown ← others.foldrM (init := body) fun other body => do mkAppM ``Exists #[← mkLambdaFVars #[other] body]
    some <$> mkLambdaFVars #[variables[index]!] unknown

def moduleOf (env : Environment) (name : Name) : Name :=
  ((env.getModuleIdxFor? name).map (env.header.moduleNames[·.toNat]!)).getD env.mainModule

def isWorld : Name → Bool
  | .str _ "World" => true
  | _ => false

def isWorldClass (env : Environment) (name : Name) : Bool :=
  isClass env name && isWorld (moduleOf env name) && (env.find? name).any (·.type.isProp)

def worldsOf (env : Environment) (type : Expr) : Array Name :=
  type.getUsedConstants.filter (isWorldClass env)

def holesHere (env : Environment) (statement : Expr) : Array Name :=
  statement.getUsedConstants.filter fun name => (env.find? name).any isHole

syntax (name := killStatement) "kill " ident ppSpace Lean.Parser.Term.namedArgument : term

@[term_elab killStatement] def elabKill : TermElab := fun stx _ => withoutExporting do
  let headline ← getConstInfo (← realizeGlobalConstNoOverloadWithInfo stx[1])
  let argument := stx[2]
  let hole ← realizeGlobalConstNoOverloadWithInfo argument[1]
  let some lambda ← killLambda (holesHere (← getEnv) headline.type) headline hole
    | throwError "{hole} is not a hole that {headline.name} mentions, so no kill replaces it. Name one of \
      {holesHere (← getEnv) headline.type} instead, then run `lake build`."
  let wrong ← elabTermEnsuringType argument[3] lambda.bindingDomain!
  let statement := mkNot (mkApp lambda (← instantiateMVars wrong))
  return (worldsOf (← getEnv) headline.type).foldr (init := statement) fun world body =>
    .forallE `world (.const world []) body .instImplicit

def hypothesesOf {α : Type} (headline : Expr) (k : Array Expr → MetaM α) : MetaM α :=
  forallTelescopeReducing headline fun binders conclusion => k (if conclusion.isFalse then binders.pop else binders)

def witnessOf (headline : Expr) : MetaM (Option Expr) :=
  hypothesesOf headline fun binders => do
    let worlds ← binders.filterM fun binder => return (← inferType binder).constName?.any (isWorldClass (← getEnv))
    let binders := binders.filter (!worlds.contains ·)
    let some last := binders.back? | return none
    let lastType ← inferType last
    let closing ← if ← isProp lastType then pure lastType else mkAppM ``Nonempty #[lastType]
    some <$> mkForallFVars worlds (← binders.pop.foldrM (init := closing) fun binder body => do
      mkAppM ``Exists #[← mkLambdaFVars #[binder] body])

syntax (name := witnessStatement) "witness " ident : term

@[term_elab witnessStatement] def elabWitness : TermElab := fun stx _ => do
  let headline ← realizeGlobalConstNoOverloadWithInfo stx[1]
  let some stated ← witnessOf (← getConstInfo headline).type | throwError "{headline} has no hypothesis, so there \
    is nothing to witness. Name a headline whose hypotheses mention a hole, then run `lake build`."
  return stated

end SoftwareChallenge
