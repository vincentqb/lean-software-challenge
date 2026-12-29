module

public import Lean.Environment
import SoftwareChallenge.Outside

public section

open Lean

namespace SoftwareChallenge

def isHole : ConstantInfo → Bool
  | .defnInfo info => info.value.getLambdaBody.isAppOf ``sorryAx
  | _ => false

def moduleOf (env : Environment) (name : Name) : Name :=
  ((env.getModuleIdxFor? name).map (env.header.moduleNames[·.toNat]!)).getD env.mainModule

def isLeans (env : Environment) (name : Name) : Bool := [`Init, `Std, `Lean].contains (moduleOf env name).getRoot

def isOutside (info : ConstantInfo) : Bool := info.type.isAppOf ``Outside

def partsOf (env : Environment) (info : ConstantInfo) : List Expr :=
  match info with
  | .defnInfo { value, .. } => if isOutside info then [] else [value]
  | .opaqueInfo { value, .. } => value :: ((env.find? (info.name.str "_unsafe_rec")).bind (·.value?)).toList
  | .inductInfo { ctors, .. } => (ctors.filterMap env.find?).map (·.type)
  | _ => []

partial def reached (env : Environment) (enters : Name → Bool) (seen : NameSet) (part : Expr) : NameSet :=
  part.getUsedConstants.foldl (init := seen) fun seen name =>
    if seen.contains name then seen else
      let parts := if enters name then ((env.find? name).map (partsOf env)).getD [] else []
      parts.foldl (reached env enters) (seen.insert name)

def wordsOf (env : Environment) (type : Expr) : List ConstantInfo :=
  (reached env (!isLeans env ·) {} type).toList.filterMap env.find?

def outsidesOf (env : Environment) (type : Expr) : List Name := ((wordsOf env type).filter isOutside).map (·.name)

end SoftwareChallenge
