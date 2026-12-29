module

public import SoftwareChallengeTests.Basic
import SoftwareChallengeTests.Attacks

namespace SoftwareChallengeTests

public structure Program where
  name : String
  headlines : Nat
  uses : List Use
  otherNative : List Edit

public def programs : List Program := [
  { name := "Drain", headlines := 3, uses := [drainsNothing]
    otherNative := [.replace native "truncate(lean_string_cstr(name), 0) == 0"
      "close(open(lean_string_cstr(name), O_WRONLY | O_TRUNC)) == 0",
      .replace native "#include <lean/lean.h>\n" "#include <fcntl.h>\n#include <lean/lean.h>\n"] },
  { name := "Keep", headlines := 3, uses := [ownsUp, { keeps with args := [""], right :=
      { code := 1, files := keeps.files, errors := "keep: cannot keep all of it in \n" } }]
    otherNative := [.replace "Keep/Outside.c" "lean_sarray_size(bytes) - start)" "1)"] },
  { name := "Scale", headlines := 2, uses := [{ scales with args := ["3", "one"], right := { code := 2 } }]
    otherNative := [.cut "Scale/Outside.c" "  for (; end - number >= 4" "  for (; number < end" ""] }]

public def Program.run (program : Program) (edits : List Edit) (context : Context) : Check Unit := do
  let dir := context.dir s!"{program.name}-{edits.length}"
  context.copy dir program.name edits
  discard <| step dir lint 0 [s!"Done: {program.headlines} of {program.headlines}\nAssume "]
  discard <| step dir comparator 0 ["Your solution is okay!"]
  let cached := #[("LAKE_ARTIFACT_CACHE", some "true"), ("LAKE_CACHE_DIR", some (dir / "cache").toString)]
  discard <| step dir #["build"] 0 [] cached
  IO.FS.removeDirAll (dir / ".lake" / "build")
  discard <| step dir lint 0 ["Done: "] cached
  for use in ((attacks.map (·.use)).filter (·.program == program.name)).eraseDups ++ program.uses do
    let did ← use.run dir
    unless did == use.right do throw s!"{program.name} {use.args} of {dir} does {repr did} in place of {repr use.right}"

def plain : List Edit := [
  .write "lakefile.lean" "import Lake\nopen Lake DSL\n\npackage «plain» where\n  \
    lintDriver := \"software_challenge/lint\"\n\n\
    require software_challenge from git \"https://github.com/vincentqb/lean-software-challenge\" @ \"main\"\n\n\
    lean_lib «Plain» where\n  roots := #[`Plain.Owned, `Plain.Challenge]\n\nlean_exe «plain» where\n  \
    root := `Plain.Solution\n",
  .write "Plain/Owned.lean" "def double (n : Nat) : Nat := n + n\n",
  .write "Plain/Challenge.lean" "import Plain.Owned\nimport SoftwareChallenge\nimport SoftwareChallenge.Shell\n
open SoftwareChallenge Outside

universe u

def greet (n : Nat) : IO Unit := sorry

def main : IO Unit := sorry

theorem main_greets : main = (do IO.sleep 1; greet 21) := by
  sorry

theorem greet_prints (n : Nat) (before : Shell) : shell.Runs (greet n) before ()
    { before with output := before.output ++ (toString (double n) ++ \"\\n\").toUTF8 } := by
  sorry

theorem greet_prints_rejects_silence : kill greet_prints (greet := fun _ => pure ()) := by
  intro possible right
  have silent := (Runs.pure.meets (right 0 {}) possible (by known)).2
  exact absurd (congrArg (·.output.size) silent) (by decide)

theorem double_even (n : Nat) : double n % 2 = 0 := by
  sorry

theorem double_even_rejects_one : kill double_even (double := fun _ => 1) := by
  intro even
  exact absurd (even 0) (by decide)

def twice {α : Type u} (xs : List α) : List α := sorry

theorem twice_length {α : Type u} (xs : List α) : (twice xs).length = 2 * xs.length := by
  sorry

theorem twice_length_rejects_identity : kill twice_length (twice := id) := by
  intro double
  exact absurd (double [0]) (by decide)
",
  .write "Plain/Solution.lean" "import Plain.Owned\nimport SoftwareChallenge.Shell\n
open SoftwareChallenge Outside

universe u

def greet (n : Nat) : IO Unit := IO.println (double n)

def main : IO Unit := do
  IO.sleep 1
  greet 21

theorem main_greets : main = (do IO.sleep 1; greet 21) := by
  rfl

theorem greet_prints (n : Nat) (before : Shell) : shell.Runs (greet n) before ()
    { before with output := before.output ++ (toString (double n) ++ \"\\n\").toUTF8 } :=
  Runs.println _

theorem double_even (n : Nat) : double n % 2 = 0 := by
  unfold double
  omega

def twice {α : Type u} (xs : List α) : List α := xs ++ xs

theorem twice_length {α : Type u} (xs : List α) : (twice xs).length = 2 * xs.length := by
  simp only [twice, List.length_append]
  omega
"]

public def plainRun (context : Context) : Check Unit := do
  let dir := context.dir "plain"
  for edit in plain ++ [.write "lake-manifest.json" (manifest context.lsc),
    .copy (context.lsc / "lean-toolchain").toString "lean-toolchain"] do edit.apply dir
  discard <| step dir lint 0 []
  let clean ← step dir lint 0 ["Done: 7 of 7\nNot tied to main by any headline: [twice]\nAssume \
    SoftwareChallenge.shell: [greet_prints]\n  SoftwareChallenge.Shell.stdin agrees on 3 of 3 samples\n"]
  unless clean.startsWith "Done: " do throw s!"a clean `lake lint` prints {clean}, where nothing may precede `Done: `"
  discard <| step dir comparator 0 ["Your solution is okay!"]
  discard <| step dir #["exe", "plain"] 0 ["42\n"]

def helpers : String := "module

public import Drain

public section

namespace Helpers

inductive Tree where
  | leaf
  | node (children : List Tree)
  deriving Repr, BEq

inductive Color where
  | red | green | blue
  deriving Repr, DecidableEq, Ord, Hashable

inductive Sum where
  | value (n : Nat)
  | both (a b : Sum)
with
  @[computed_field] total : Sum → Nat
    | .value n => n
    | .both a b => a.total + b.total

def halved (n : Nat) : Nat := if h : n ≤ 1 then n else halved (n / 2)

partial def looping (n : Nat) : Nat := if n > 100 then n else looping (n * 2 + 1)

def everything (n : Nat) : Nat :=
  (toString (repr (Tree.node []))).length + (if Tree.leaf == Tree.node [] then 1 else 0) + (hash Color.red).toNat +
    (if compare Color.red Color.blue == .lt then 1 else 0) + (Sum.both (.value n) (.value 1)).total +
    slow n + halved n + looping n

def ordered (xs : Array Nat) : Prop := ∀ i, i + 1 < xs.size → xs[i]! ≤ xs[i + 1]!

theorem ordered_empty : ordered #[] := by
  intro _ inside
  simp at inside

theorem ended (action : IO Unit) (world : ST.Internal.Void IO.RealWorld) :
    (match action world with | .ok _ _ => 1 | _ => 1) = 1 := by
  split <;> rfl

@[expose, simp] def five : Nat := 5

@[simp ↓ high] theorem range_five : (List.range 5).length = five := by simp

end Helpers
"

def coverage : List Edit := requiring "succ" "Succ" "module

public section

@[extern \"succ_next\"] opaque next (n : UInt32) : UInt32

opaque limit : Nat := 0

initialize count : IO.Ref Nat ← IO.mkRef 0
" ++ [
  .write "succ/lakefile.lean" "import Lake
open Lake DSL

package «succ»

target nextO pkg : System.FilePath := do
  buildLeanO (pkg.buildDir / \"next.o\") (← inputTextFile (pkg.dir / \"next.c\"))

target nextLib pkg : Dynlib := do
  buildLeanSharedLib \"next\" (pkg.sharedLibDir / nameToSharedLib \"next\") #[← nextO.fetch] #[]

lean_lib «Succ» where
  precompileModules := true
  moreLinkLibs := #[nextLib]
",
  .write "succ/next.c" "#include <stdint.h>\n\n__attribute__((visibility(\"default\"))) uint32_t succ_next(uint32_t n) \
    { return n + 1; }\n",
  .replace outside "public import SoftwareChallenge.Shell" "public import SoftwareChallenge.Shell\npublic import Succ",
  .replace outside "@[reducible] def disk : Outside Shell := shellAnd [empties]" "@[reducible] def nexts : Law Shell \
    where
  call := return fun n => return next n
  allows
    | n, before, .ok m, after => m == n + 1 && after == before
    | _, _, .error _, _ => false
  samples := []

@[reducible] def follows : Law Shell := { nexts with samples := [(0, {}), (4294967295, Shell.busy)] }

@[extern \"drain_byte\"] opaque byte (bytes : @& ByteArray) (place : @& Nat) (inside : place < bytes.size) : \
  BaseIO UInt8

@[reducible] def bytes : Law Shell where
  Input := { it : ByteArray × Nat // ¬it.1.size ≤ it.2 }
  call := return fun it => byte it.val.1 it.val.2 (Nat.lt_of_not_le it.property)
  allows
    | it, before, .ok found, after => it.val.1[it.val.2]? == some found && after == before
    | _, _, .error _, _ => false
  samples := [(⟨(\"*\".toUTF8.push 2, 1), by decide⟩, {})]

@[extern \"drain_link_up\"] opaque linkUp (_ : Unit) : IO Bool

@[reducible] def links : Law Shell where
  call := return fun () => linkUp ()
  allows
    | _, before, .ok made, after => !before.files.contains \"up\" && made == !before.others.contains \"up\" &&
      after == { before with others := before.others.insert \"up\" }
    | _, _, .error _, _ => false
  samples := [((), Shell.busy), ((), { others := .ofList [\"up\"] })]

@[extern \"drain_open\"] opaque openCounter : IO UInt32

@[extern \"drain_add\"] opaque add (counter n : UInt32) : BaseIO UInt32

@[extern \"drain_take\"] opaque take (counter n : UInt32) : BaseIO UInt32

@[reducible] def counts (step : UInt32 → UInt32 → BaseIO UInt32) (right : UInt32 → UInt32) : Law Shell where
  call := do
    let counter ← openCounter
    return fun n => step counter n
  allows
    | (n : UInt32), before, .ok m, after => m == right n && after == before
    | _, _, .error _, _ => false
  samples := [(5, {})]

@[extern \"drain_ready\"] opaque ready : IO Unit

@[extern \"drain_ready\"] opaque unused : IO Unit

@[extern \"drain_apply\"] opaque applied (change : @& (UInt8 → UInt8)) (n : UInt8) : BaseIO UInt8

@[reducible] def applies : Law Shell where
  call := return fun ((change : UInt8 → UInt8), n) => applied change n
  allows
    | (change, n), before, .ok m, after => m == change n && after == before
    | _, _, .error _, _ => false
  samples := [((fun n => n + 1, 3), {})]

opaque TokenPointed : NonemptyType

def Token : Type := TokenPointed.type

@[reducible] def disk : Outside Shell := shellAnd [empties, follows, bytes, counts add (· + 7),
  counts take (· - 7), links, applies] (fun _ => ready)

structure Quiet (program : List String → IO UInt32) : Prop where
  keeps : ∀ before, disk.Ends (program []) before fun _ after => after = before",
  .replace native "lean_obj_res drain" "uint8_t drain_byte(b_lean_obj_arg bytes, b_lean_obj_arg place) {
  return lean_sarray_cptr(bytes)[lean_unbox(place)];
}

lean_obj_res drain_open(void) { return lean_io_result_mk_ok(lean_box_uint32(7)); }

uint32_t drain_add(uint32_t counter, uint32_t n) { return n + counter; }

uint32_t drain_take(uint32_t counter, uint32_t n) { return n - counter; }

uint8_t drain_apply(b_lean_obj_arg change, uint8_t n) {
  lean_inc(change);
  return lean_unbox(lean_apply_1(change, lean_box(n)));
}

lean_obj_res drain_link_up(b_lean_obj_arg unit) { return lean_io_result_mk_ok(lean_box(symlink(\"..\", \"up\") == 0)); }

lean_obj_res drain_ready(void) { return lean_io_result_mk_ok(lean_box(0)); }

lean_obj_res drain",
  .replace vocabulary "\n@[expose]" "
@[expose] def must! (n : Nat) : Nat := n

def halts (n : Nat) : Option Nat := if n ≤ 1 then some n else halts (if n % 2 = 0 then n / 2 else 3 * n + 1)
partial_fixpoint

def slow : Nat → Nat
  | 0 => 0
  | n + 1 => slow n + 1

def fast (n : Nat) : Nat := n

@[csimp] theorem slow_eq_fast : @slow = @fast := by
  funext n
  induction n with
  | zero => rfl
  | succ n ih => simp [slow, ih, fast]

@[expose]",
  .write "Drain/Solution/Helpers.lean" helpers,
  .replace solution "public import Drain\n" "public import Drain\nimport Drain.Solution.Helpers\n",
  .replace solution "  | _ => return 2" "  | [] => do
    let counter ← openCounter
    let same ← take counter (← add counter (must! limit).toUInt32)
    return if Helpers.everything 0 = same.toNat then 1 else 2
  | _ => do
    let count ← IO.mkRef 0
    count.set (← (← IO.getStdin).readToEnd).length
    \
      return (← count.get).toUInt32",
  .replace challenge "theorem main_drains_rejects" "theorem main_quiet : Quiet main := by
  sorry

theorem main_quiet_rejects_greeting : kill main_quiet (main := fun _ => do IO.print \"hello\"; return 0) := by
  intro possible right
  have greets : disk.Runs (do IO.print \"hello\"; return (0 : UInt32)) {} 0 { output := .empty ++ \"hello\".toUTF8 } :=
    (Runs.print \"hello\").then Runs.pure
  have same : _ = ({} : Shell) := greets.meets (right.keeps {}) possible (by known)
  exact absurd (congrArg (·.output.size) same) (by decide)

def half (n : Nat) : Nat := sorry

def rest (n : Nat) : Nat := sorry

theorem half_rest (n : Nat) : half n + rest n = n ∧ half n ≤ rest n := by
  sorry

theorem half_rest_rejects_all : kill half_rest (half := fun n => n) := by
  intro ⟨rest, right⟩
  have : 1 + rest 1 = 1 ∧ 1 ≤ rest 1 := right 1
  omega

theorem half_rest_rejects_none : kill half_rest (rest := fun _ => 0) := by
  intro ⟨half, right⟩
  have : half 1 = 1 ∧ half 1 ≤ 0 := right 1
  omega

def labelOf (token : Token) : String := sorry

theorem labelOf_plain (token : Token) : labelOf token = \"token\" := by
  sorry

theorem labelOf_plain_rejects_empty : kill labelOf_plain (labelOf := fun _ => \"\") := by
  intro right
  exact absurd (right (Classical.choice TokenPointed.property)) (by decide)

def allowed (name : String) : Prop := sorry

theorem allowed_plain (name : String) (plain : name.contains '/' = false) : allowed name := by
  sorry

theorem allowed_plain_rejects_nothing : kill allowed_plain (allowed := fun _ => False) := by
  intro right
  exact right \"\" (by simp)

theorem plain_allowed (name : String) (granted : allowed name) : name.contains '/' = false := by
  sorry

theorem plain_allowed_rejects_anything : kill plain_allowed (allowed := fun _ => True) := by
  intro right
  exact absurd (right \"/\" trivial) (by simp)

theorem main_drains_rejects",
  .replace solution "theorem main_refuses" "theorem main_quiet : Quiet main where
  keeps before := by
    refine .get (law := counts add (· + 7)) (by known) rfl fun counter acts => ?_
    refine .bind (acts (law := counts add (· + 7)) (by known) rfl _ before ⟨.ok _, before, by simp; rfl⟩)
      (fun _ _ added => ?_) (by simp)
    refine .bind (acts (law := counts take (· - 7)) (by known) rfl _ _ ⟨.ok _, _, by simp; exact ⟨rfl, rfl⟩⟩)
      (fun _ _ taken => .pure ?_) (by simp)
    simp_all

def half (n : Nat) : Nat := n / 2

def rest (n : Nat) : Nat := n - n / 2

theorem half_rest (n : Nat) : half n + rest n = n ∧ half n ≤ rest n := by
  unfold half rest
  omega

def labelOf (_ : Token) : String := \"token\"

theorem labelOf_plain (token : Token) : labelOf token = \"token\" := by
  rfl

@[expose] def allowed (name : String) : Prop := name.contains '/' = false

theorem allowed_plain (name : String) (plain : name.contains '/' = false) : allowed name :=
  plain

theorem plain_allowed (name : String) (granted : allowed name) : name.contains '/' = false :=
  granted

theorem main_refuses"]

public def coverageRun (context : Context) : Check Unit := do
  let dir := context.dir "coverage"
  context.copy dir "Drain" coverage
  discard <| step dir lint 0 ["Done: 12 of 12\n", "\nAssume disk: [main_drains, main_quiet, main_refuses]\n",
    "\n  follows agrees on 2 of 2 samples\n  bytes agrees on 1 of 1 samples\n  counts agrees on 1 of 1 samples\n  \
      counts agrees on 1 of 1 samples\n  links agrees on 2 of 2 samples\n",
    "\n  applies agrees on 1 of 1 samples\n",
    "\nTrusted: [software_challenge, succ]"]
  discard <| step dir comparator 0 ["Your solution is okay!"]
  discard <| step dir #["exe", "drain", "none"] 1 ["\ndrain: cannot read none\n"]

end SoftwareChallengeTests
