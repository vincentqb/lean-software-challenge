module

import Lean.Class
public import Lean.Environment

public section

open Lean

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

end SoftwareChallenge
