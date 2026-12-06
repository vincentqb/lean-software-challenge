import SoftwareChallenge.Plan

namespace SoftwareChallenge

open Lean Meta

def override? (env : Environment) (written : Bool) (info : ConstantInfo) : Option String :=
  if info.isUnsafe then some "unsafe"
  else if !written then none
  else if (getExportNameFor? env info.name).isSome then some "@[export]"
  else if info.type.eq?.any fun (_, lhs, rhs) => lhs.isConst && rhs.isConst then
    some "an equation `@f = @g`, which @[csimp] swaps into compiled code"
  else if (Compiler.getImplementedBy? env info.name).isSome then some "@[implemented_by]"
  else if hasInitAttr env info.name then some "@[init]"
  else if isExtern env info.name then some "@[extern]"
  else if info matches .opaqueInfo _ then some "partial or opaque"
  else if (Elab.PartialFixpoint.eqnInfoExt.find? env info.name).any (·.fixpointType.any (· matches .partialFixpoint)) then
    some "partial_fixpoint"
  else none

def overrides (plan : Plan) (modules : Array Name) (judge : ConstantInfo → Option String → MetaM (Option String)) :
    MetaM (Array (String × Name × String)) := do
  let env ← getEnv
  (← modules.flatMapM declaredIn).filterMapM fun info => do
    let written ← isWritten info.name
    let some reason ← judge info (override? env written info) | return none
    let name := if written then info.name else info.name.getPrefix
    unless ← isWritten name do return none
    return some (← plan.place name, privateToUserName name, reason)

def reach (plan : Plan) (env : Environment) (roots : Array Name) : NameSet := Id.run do
  let mut pending := roots
  let mut reached : NameSet := {}
  while !pending.isEmpty do
    let name := pending.back!
    pending := pending.pop
    let some info := env.find? name | continue
    if reached.contains name || !plan.inPackage env name then continue
    reached := reached.insert name
    pending := pending ++ (info.value?.map (·.getUsedConstants)).getD #[]
  return reached

def loopsReached (plan : Plan) (env : Environment) (roots : Array Name) : Array Name :=
  (reach plan env roots).toArray.filter fun name =>
    ((env.find? name).bind (·.value?)).any (·.getUsedConstants.contains ``Lean.Loop)

end SoftwareChallenge
