import SoftwareChallenge.Statement

namespace SoftwareChallenge

open Lean Meta

structure Program where
  env : Environment
  trusted : NameSet

def Program.load (module : Name) : IO Program := do
  let env ← envOf #[module]
  let lib ← IO.FS.realPath (← getLibDir (← getBuildDir))
  let trusted ← env.header.moduleNames.foldlM (init := {}) fun trusted module => do
    let file ← IO.FS.realPath (← findOLean module)
    return if lib.components.isPrefixOf file.components then trusted.insert module else trusted
  return { env, trusted }

def Program.isTrusted (program : Program) (name : Name) : Bool :=
  program.env.getModuleIdxFor? name |>.any fun index => program.trusted.contains program.env.header.moduleNames[index.toNat]!

def Program.declared (program : Program) : Array ConstantInfo :=
  (program.env.header.moduleData.zip program.env.header.moduleNames).flatMap fun (data, module) =>
    if program.trusted.contains module then #[] else data.constNames.filterMap program.env.find?

def swapOf (info : ConstantInfo) : Option (Name × Name) := do
  let (_, lhs, rhs) ← info.type.eq?
  return (← lhs.constName?, ← rhs.constName?)

def Program.edges (program : Program) (swaps : Array (Name × Name)) (name : Name) : Array Name :=
  let env := program.env
  let unsafeRec := Compiler.mkUnsafeRecName name
  match env.find? name with
  | none | some (.thmInfo _) => #[]
  | some info => ((info.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[] ++
    (Compiler.getImplementedBy? env name).toArray ++ (if env.contains unsafeRec then #[unsafeRec] else #[]) ++
    (swaps.filter (·.1 == name)).map (·.2)

def Program.walk (program : Program) (swaps : Array (Name × Name)) (roots : Array Name) : NameSet := Id.run do
  let mut pending := roots
  let mut reached : NameSet := {}
  while !pending.isEmpty do
    let name := pending.back!
    pending := pending.pop
    if reached.contains name || program.isTrusted name then continue
    reached := reached.insert name
    pending := pending ++ program.edges swaps name
  return reached

def isPartial : Option ConstantInfo → Bool
  | some (.defnInfo info) => info.safety == .partial
  | _ => false

def leanMade (env : Environment) (name target : Name) : Bool :=
  (isCtorIdxCore? env name).isSome && target == name.str "_impl"

def Program.reachedProblems (program : Program) (plan : Plan) (challenge : Challenge) (rule : Rule) (runner : String)
    (reached : NameSet) : MetaM (Array Problem) := do
  let env := program.env
  let problem := problemAt plan rule
  let mut problems := #[]
  for name in reached.toArray do
    if isExtern env name && !(challenge.externs.contains name || plan.worlds.any (·.1 == moduleOf env name)) then
      problems := problems.push (← problem name s!"{privateToUserName name}, which {runner} runs, is @[extern] outside \
        {plan.world} and the World of each required LSC package" "so native code runs that no world claim describes and \
        no test checks" "Call an @[extern] opaque of one of those Worlds in its place, or compute it in Lean")
    if let some target := Compiler.getImplementedBy? env name then
      unless leanMade env name target do
        problems := problems.push (← problem name s!"{privateToUserName name}, which {runner} runs, is \
          @[implemented_by {target}]" "so the code that runs is not the definition that the proofs are about"
          s!"Define {privateToUserName name} in plain Lean, without @[implemented_by]")
    if let some base := Compiler.isUnsafeRecName? name then
      unless isPartial (env.find? name) do
        problems := problems.push (← problem name s!"{privateToUserName name} is declared by hand"
          s!"so Lean compiles {privateToUserName base} from it in place of the definition that the proofs are about"
          s!"Rename {privateToUserName name}")
  return problems

def Program.problems (program : Program) (plan : Plan) (challenge : Challenge) : MetaM (Array Problem) := do
  let env := program.env
  let problem := problemAt plan .runs
  let some (.defnInfo _) := env.find? `main | return #[{
    rule := .runs, place := s!"{plan.fileOf plan.main}:1", next := "lake lint"
    what := s!"{plan.main} declares no `public def main`", why := "so `lake build` links no program that runs the holes"
    fix := s!"Declare `public def main : IO Unit := …` in {plan.main}" }]
  let mut problems := #[]
  if isNoncomputable env `main then
    problems := problems.push (← problem `main s!"main of {plan.main} is noncomputable"
      "so Lean compiles no code for it, and the program runs another main"
      "Delete `noncomputable` from main, and compute only through definitions that Lean compiles")
  let declared := program.declared
  let swaps := declared.filterMap swapOf
  for info in declared do
    if let some symbol := getExportNameFor? env info.name then
      problems := problems.push (← problem info.name s!"{privateToUserName info.name} is @[export {symbol}]"
        "so C code may call it, or replace a symbol that native code calls" "Delete the @[export] attribute")
    if let some _ := swapOf info then
      if let some extra := (← collectAxioms info.name).find? (!standardAxioms.contains ·) then
        problems := problems.push (← problem info.name s!"{privateToUserName info.name} states `@f = @g` and uses {extra}"
          "so @[csimp] may swap code that runs for code that no standard proof equates"
          s!"Prove it from the standard axioms alone, or state it of applications, as `∀ x, f x = g x`")
  for info in declared do
    if plan.isAgent (moduleOf env info.name) && (isIOUnitInitFn env info.name || hasInitAttr env info.name) then
      problems := problems.push (← problem info.name s!"{privateToUserName info.name} is an initializer"
        "so it runs before main and may do what no headline states" "Delete it, and compute in the holes alone")
  let reached := program.walk swaps #[`main]
  problems := problems ++ (← program.reachedProblems plan challenge .runs "main" reached)
  let implemented := challenge.holes.all fun hole => (env.find? hole).any (!isHole ·)
  for hole in challenge.holes do
    if implemented && !reached.contains hole then
      problems := problems.push (← problem `main s!"main of {plan.main} does not reach hole {hole}"
        "so the program does not run the code that is proved" s!"Make main compute through {hole}")
  return problems

end SoftwareChallenge
