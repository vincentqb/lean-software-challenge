module

public meta import Lean.Elab.Term

public section
meta section

open Lean Elab Term Meta

namespace SoftwareChallenge

def isHole : ConstantInfo → Bool
  | .defnInfo info => info.value.getLambdaBody.isAppOf ``sorryAx
  | _ => false

def moduleOf (env : Environment) (name : Name) : Name :=
  ((env.getModuleIdxFor? name).map (env.header.moduleNames[·.toNat]!)).getD env.mainModule

def isWorldClass (env : Environment) (name : Name) : Bool :=
  isClass env name && moduleOf env name matches .str _ "World"

def worldsOf (env : Environment) (type : Expr) : Array Name :=
  type.getUsedConstants.filter (isWorldClass env)

attribute [instance high] List.decidableBAll

elab "kill " headline:ident " (" hole:ident " := " wrong:term ")" : term => withoutExporting do
  let env ← getEnv
  let headline ← getConstInfo (← realizeGlobalConstNoOverloadWithInfo headline)
  let hole ← realizeGlobalConstNoOverloadWithInfo hole
  let type := headline.type.instantiateLevelParams headline.levelParams (headline.levelParams.map fun _ => .zero)
  let used := type.getUsedConstants
  let holes := used.filter fun name => (env.find? name).any isHole
  let holes := if holes.isEmpty then used.filter (· == hole) else holes
  let parts := used.filter fun name => moduleOf env name == env.mainModule && !holes.contains name
  unless parts.isEmpty do
    throwError "{headline.name} mentions {parts}, which this file declares and which are no holes, as Lean does for a \
      `match` or for the proof of a bound in `(f xs)[i]`, so a solution may declare them otherwise. Move each \
      definition, and each `match` as a predicate, to a module that this file imports, state each bound as in \
      `∃ hi : i < (f xs).size, (f xs)[i] = …`, and in a solution delete this kill, then run `lake lint`. [statement]"
  let some index := holes.idxOf? hole
    | throwError "a kill of {headline.name} replaces one of its holes {holes}, or a definition that it mentions if it \
      has no hole, and {hole} is neither. Name one, or state {headline.name} about {hole}, then run `lake lint`. [kill]"
  let types ← holes.mapM fun name => inferType ((type.find? (·.isConstOf name)).get!)
  let wrong ← elabTermEnsuringType wrong types[index]!
  let rejected ← withLocalDeclsDND (holes.zip types) fun variables => do
    let body := type.replace fun e => (e.constName?.bind holes.idxOf?).map (variables[·]!)
    let others ← (variables.eraseIdx! index).foldrM (init := body) fun other body => do
      mkAppM ``Exists #[← mkLambdaFVars #[other] body]
    return mkNot (mkApp (← mkLambdaFVars #[variables[index]!] others) wrong)
  let assumed := (worldsOf env type).foldr (init := rejected) fun world body =>
    .forallE `world (.const world []) body .instImplicit
  return .mdata ((KVMap.empty.setName `kills headline.name).setName `replaces hole) assumed

macro_rules
  | `(command| $_:declModifiers example $_:optDeclSig $_:declVal) => Macro.throwError "an `example` leaves nothing \
    that a solution has to prove. State it as a `theorem` with a kill, or move it out of the challenge, then run `lake \
    lint`. [statement]"

end SoftwareChallenge
