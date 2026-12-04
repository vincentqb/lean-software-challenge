import SoftwareChallenge.Plan
import SoftwareChallenge.Problem

namespace SoftwareChallenge

open Lean Meta

structure Challenge where
  holes : Array Name
  headlines : Array Name
  kills : Array (Name × Name)
  witnesses : Array (Name × Name)
  consistent : Array Name
  claims : Array Name
  foreign : Array Name
  owned : Array Name

def standardAxioms : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]

def declaredIn (module : Name) : MetaM (Array ConstantInfo) := do
  let env ← getEnv
  let some index := env.getModuleIdx? module | return #[]
  let found := env.header.moduleData[index.toNat]!.constNames.filterMap env.find?
  let lines ← found.mapM (lineOf ·.name)
  return ((found.zip lines).qsort (·.2 < ·.2)).map (·.1)

def isHole : ConstantInfo → Bool
  | .defnInfo info => info.value.hasSorry
  | _ => false

def typeOf (name : Name) : MetaM Expr := return (← getConstInfo name).type

def killTemplate (holes : Array Name) (headline : Expr) : MetaM String := do
  let mut wrong := headline
  for hole in holes do
    if let some (.const _ levels) := headline.find? (·.isConstOf hole) then
      let value ← mkFreshExprMVar (← inferType (.const hole levels)) (userName := .mkSimple s!"wrong_{hole.getString!}")
      wrong := wrong.replace fun expr => if expr.isConstOf hole then some value else none
  shown (mkNot wrong)

def witnessTemplate (holes : Array Name) (headline : Expr) : MetaM (Option Expr) :=
  forallTelescope headline fun binders conclusion => do
    let hypotheses := if conclusion.isFalse then binders.pop else binders
    let aboutHoles ← hypotheses.filterM fun binder => do
      let type ← inferType binder
      return type.getUsedConstants.any holes.contains && (← isProp type)
    let some last := aboutHoles.back? | return none
    withNewBinderInfos (binders.map (·.fvarId!, .default)) do
      some <$> (binders.takeWhile (· != last)).foldrM (init := ← inferType last) fun binder body => do
        mkAppM ``Exists #[← mkLambdaFVars #[binder] body]

partial def asExported (expr : Expr) : Expr :=
  expr.replace fun
    | .mdata _ inner => some (asExported inner)
    | .letE name type value body _ => some (.letE name (asExported type) (asExported value) (asExported body) false)
    | _ => none

partial def existsModels (claims : Array Expr) : List Name → Array (Name × Expr) → MetaM Expr
  | [], bound => return mkAndN (claims.map (replaceBound bound)).toList
  | name :: rest, bound => do
    let type := replaceBound bound (asExported (← typeOf name))
    withLocalDeclD (.mkSimple name.getString!) type fun model => do
      mkAppM ``Exists #[← mkLambdaFVars #[model] (← existsModels claims rest (bound.push (name, model)))]
where
  replaceBound (bound : Array (Name × Expr)) (expr : Expr) : Expr :=
    expr.replace fun | .const name _ => (bound.find? (·.1 == name)).map (·.2) | _ => none

def consistency (claims foreign : Array Name) : MetaM Expr := do
  let types ← claims.mapM typeOf
  existsModels types (foreign.filter fun name => types.any (·.getUsedConstants.contains name)).toList #[]

def sameStatement (expected : Expr) (name : Name) : MetaM Bool :=
  return asExported (← typeOf name) == asExported expected

def Challenge.read (plan : Plan) : MetaM Challenge := do
  let env ← getEnv
  let module := plan.challenge.module
  let written ← (← declaredIn module).filterM (isWritten ·.name)
  let here := fun (kind : LinkKind) => (links env kind).filter (moduleOf env ·.1 == module)
  let marked := (here .kills ++ here .witness).map (·.1)
  let modules := env.header.moduleNames.filter plan.owns
  let owned ← modules.flatMapM declaredIn
  let claims := (owned.filter (·.isAxiom)).map (·.name)
  let foreign := (owned.filter (isExtern env ·.name)).map (·.name)
  let theorems := (written.filter fun info => info.isTheorem && !marked.contains info.name).map (·.name)
  let expected ← consistency claims foreign
  let consistent ← if claims.isEmpty then pure #[] else theorems.filterM (sameStatement expected)
  return { holes := (written.filter isHole).map (·.name), headlines := theorems.filter (!consistent.contains ·)
           kills := here .kills, witnesses := here .witness, consistent, claims, foreign, owned := modules }

def Challenge.targets (challenge : Challenge) : Array Name :=
  challenge.headlines ++ challenge.kills.map (·.1) ++ challenge.witnesses.map (·.1) ++ challenge.consistent

def replacements (holes : Array Name) : Expr → Expr → Array (Name × Expr) → Array (Name × Expr)
  | .const name _, value, found =>
    if holes.contains name && !value.isConstOf name && !found.any (·.1 == name) then found.push (name, value) else found
  | .app f a, .app g b, found => replacements holes a b (replacements holes f g found)
  | .lam _ t b _, .lam _ u c _, found | .forallE _ t b _, .forallE _ u c _, found =>
    replacements holes b c (replacements holes t u found)
  | .letE _ t v b _, .letE _ u w c _, found =>
    replacements holes b c (replacements holes v w (replacements holes t u found))
  | .proj _ _ v, .proj _ _ w, found => replacements holes v w found
  | _, _, found => found

def rejects (holes : Array Name) (headline kill : Expr) : MetaM (Array Name) := do
  let headline := asExported headline
  let some rejected := (asExported kill).not? | return #[]
  let found := replacements holes headline rejected #[]
  if found.isEmpty || found.any (·.2.hasLooseBVars) then return #[]
  let wrong := headline.replace fun | .const name _ => (found.find? (·.1 == name)).map (·.2) | _ => none
  return if ← withReducible (isDefEq wrong rejected) then found.map (·.1) else #[]

def killFix (holes : Array Name) (headline : Name) : MetaM String :=
  return s!"Add `@[kills {headline}] theorem {headline.getString!}_rejects : \
    {← killTemplate holes (← typeOf headline)} := by sorry`, with each ?wrong_ a wrong closed term"

def nestsHypothesis (holes : Array Name) (headline : Expr) : MetaM Bool :=
  forallTelescope headline fun _ conclusion => return (conclusion.find? fun
    | .forallE _ type _ _ => type.getUsedConstants.any holes.contains
    | _ => false).isSome

def statementProblems (plan : Plan) (challenge : Challenge) : MetaM (Array Problem) := do
  let problem := fun (rule : Rule) (name : Name) (what why fix : String) => do
    return { rule, place := ← plan.place name, what, why, fix, next := "lake build" : Problem }
  let mut problems := #[]
  for headline in challenge.headlines do
    unless challenge.kills.any (·.2 == headline) do
      let fix ← if (← typeOf headline).getUsedConstants.any challenge.holes.contains then
          killFix challenge.holes headline
        else pure s!"State {headline} about a hole, since a kill replaces holes, or make it a lemma of an owned module"
      problems := problems.push (← problem .kill headline s!"headline {headline} has no kill"
        "so nothing shows that it rejects a wrong implementation" fix)
  let mut replaced := #[]
  for (kill, headline) in challenge.kills do
    let holes ← if challenge.headlines.contains headline then rejects challenge.holes (← typeOf headline) (← typeOf kill)
      else pure #[]
    replaced := replaced ++ holes
    if holes.isEmpty then
      let wanted ← if challenge.headlines.contains headline then killTemplate challenge.holes (← typeOf headline)
        else pure s!"¬ <a headline with its holes replaced>"
      problems := problems.push (← problem .killShape kill s!"kill {kill} does not negate headline {headline} \
        with holes replaced by closed terms" "so it does not show that the headline rejects a wrong implementation"
        s!"State it as `{wanted}`, with each ?wrong_ a wrong closed term, and name a headline in @[kills]")
  for hole in challenge.holes do
    unless replaced.contains hole do
      let fix ← match ← challenge.headlines.findM? fun headline => return (← typeOf headline).getUsedConstants.contains hole with
        | some headline => killFix #[hole] headline
        | none => pure s!"State a headline about {hole}, with a kill that replaces it"
      problems := problems.push (← problem .kill hole s!"no kill replaces hole {hole}"
        "so nothing shows that the headlines reject a wrong implementation of it" fix)
  for headline in challenge.headlines do
    if ← nestsHypothesis challenge.holes (← typeOf headline) then
      problems := problems.push (← problem .witness headline s!"headline {headline} states a hypothesis about a hole \
        inside its conclusion" "so no witness shows that it can hold"
        "State each such hypothesis before the colon, in a headline of its own")
    let some template ← witnessTemplate challenge.holes (← typeOf headline) | continue
    unless challenge.witnesses.any (·.2 == headline) do
      problems := problems.push (← problem .witness headline s!"headline {headline} has no witness"
        "so nothing shows that its hypotheses about a hole can hold" s!"Add `@[witness {headline}] theorem \
          {headline.getString!}_applies : {← shown template} := by sorry`")
  for (witness, headline) in challenge.witnesses do
    match ← if challenge.headlines.contains headline then witnessTemplate challenge.holes (← typeOf headline) else pure none with
    | none => problems := problems.push (← problem .witness witness s!"@[witness {headline}] marks {witness}, but \
        {headline} is not a headline with a hypothesis about a hole" "so it shows nothing, and escapes the kill a headline needs"
        s!"Name in @[witness] the headline whose hypotheses {witness} meets, or remove @[witness] so it is a headline")
    | some template => unless ← sameStatement template witness do
        problems := problems.push (← problem .witness witness s!"witness {witness} does not state its headline's \
          hypotheses about a hole" "so it does not show that they can hold" s!"State it as `{← shown template}`")
  if !challenge.claims.isEmpty && challenge.consistent.isEmpty then
    let expected ← consistency challenge.claims challenge.foreign
    problems := problems.push (← problem .consistent challenge.claims[0]! s!"no theorem of {plan.challenge.module} \
      states `{← shown expected}`" "so nothing shows that the world claims can hold together"
      s!"State `theorem world_consistent : {← shown expected} := by sorry` in {plan.challenge.file}")
  return problems

def comparatorConfig (plan : Plan) (challenge : Challenge) : MetaM Json := do
  let targets ← challenge.targets.mapM fun name => return (name, ← lineOf name)
  return Json.mkObj [("challenge_module", toJson plan.challenge.module), ("solution_module", toJson plan.solution),
    ("theorem_names", toJson ((targets.qsort (·.2 < ·.2)).map (·.1))), ("definition_names", toJson challenge.holes),
    ("permitted_axioms", toJson (standardAxioms ++ challenge.claims))]

def statementStep (plan : Plan) : IO UInt32 := do
  inEnv (← importEnv plan.challenge.module) do
    let challenge ← Challenge.read plan
    let problems ← statementProblems plan challenge
    for problem in problems do IO.println problem.render
    unless problems.isEmpty do return 1
    IO.FS.writeFile (System.FilePath.mk plan.packageDir / "comparator.json") (← comparatorConfig plan challenge).pretty
    return 0

end SoftwareChallenge
