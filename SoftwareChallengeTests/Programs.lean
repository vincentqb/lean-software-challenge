module

public import SoftwareChallengeTests.Basic

namespace SoftwareChallengeTests

public structure Program where
  name : String
  headlines : Nat
  uses : List Use := []
  otherCode : List Edit

public def programs : List Program := [
  { name := "Drain", headlines := 2, uses := [drains, finds, drainsNothing, drainsFull]
    otherCode := [.replace native "truncate(lean_string_cstr(name), 0) == 0"
      "close(open(lean_string_cstr(name), O_WRONLY | O_TRUNC)) == 0",
      .replace native "#include <lean/lean.h>\n" "#include <fcntl.h>\n#include <lean/lean.h>\n"] },
  { name := "Join", headlines := 2, uses := [joins, { joins with args := ["log", "none"], right :=
      { code := 1, files := joins.files } }]
    otherCode := [.cut "Join/Outside.lean" "  let tasks ←" "@[reducible] def readsAll"
      "  names.mapM fun (name : String) => IO.FS.readBinFile name\n\n"] },
  { name := "Keep", headlines := 3, uses := [keeps, ownsUp, { keeps with args := [""], right :=
      { code := 1, files := keeps.files, errors := "keep: cannot keep all of it in \n" } }]
    otherCode := [.replace "Keep/Outside.c" "lean_sarray_size(bytes) - start)" "1)"] },
  { name := "Scale", headlines := 2, uses := [scales, { scales with args := ["3", "one"], right := { code := 2 } }]
    otherCode := [.cut "Scale/Outside.c" "  for (; end - number >= 4" "  for (; number < end" ""] }]

public def Program.run (program : Program) (edits : List Edit) (context : Context) : Check Unit := do
  let dir := context.dir s!"{program.name}-{edits.length}"
  context.copy dir program.name edits
  discard <| step dir lint 0 [s!"Done: {program.headlines} of {program.headlines}\nAssume "]
  discard <| step dir comparator 0 ["Your solution is okay!"]
  let cached := #[("LAKE_ARTIFACT_CACHE", some "true"), ("LAKE_CACHE_DIR", some (dir / "cache").toString)]
  discard <| step dir #["build"] 0 [] cached
  IO.FS.removeDirAll (dir / ".lake" / "build")
  discard <| step dir lint 0 ["Done: "] cached
  for use in program.uses do
    let did ← use.run dir
    unless did == use.right do throw s!"{program.name} {use.args} of {dir} does {repr did} in place of {repr use.right}"

def plain : List Edit := [
  .write "lakefile.lean" "import Lake\nopen Lake DSL\n\npackage «plain» where\n  \
    lintDriver := \"software_challenge/lint\"\n\n\
    require software_challenge from git \"https://github.com/vincentqb/lean-software-challenge\" @ \"main\"\n\n\
    lean_lib «Plain» where\n  roots := #[`Plain.Owned, `Plain.Challenge]\n\nlean_exe «plain» where\n  \
    root := `Plain.Solution\n",
  .write "Plain/Owned.lean" "import SoftwareChallenge.Shell

open SoftwareChallenge

def double (n : Nat) : Nat := n + n

@[reducible] def greets : Promise Shell where
  allows _ before code after := code == 0 && after == { before with output := before.output ++ \"42\\n\".toUTF8 }
  samples _ := [([], {})]
",
  .write "Plain/Challenge.lean" "import Plain.Owned

open SoftwareChallenge Outside

universe u

def greet (n : Nat) : IO Unit := sorry

def main (args : List String) : IO UInt32 := sorry

theorem main_greets : shell.Keeps greets main := by
  sorry

theorem greet_prints (n : Nat) (before : Shell) : shell.Runs (greet n) before ()
    { before with output := before.output ++ (toString (double n) ++ \"\\n\").toUTF8 } := by
  sorry

theorem double_even (n : Nat) : double n % 2 = 0 := by
  sorry

def twice {α : Type u} (xs : List α) : List α := sorry

def few : Nat := 2

theorem twice_length {α : Type u} (xs : List α) : (twice xs).length = few * xs.length := by
  sorry

theorem twice_starts (xs : List Nat) : match xs with
    | [] => twice xs = []
    | x :: _ => (twice xs).head? = some x := by
  sorry
",
  .write "Plain/Solution.lean" "import Plain.Owned

open SoftwareChallenge Outside

universe u

def greet (n : Nat) : IO Unit := IO.println (double n)

def main (_ : List String) : IO UInt32 := do
  greet 21
  (← IO.getStdout).flush
  return 0

theorem greet_prints (n : Nat) (before : Shell) : shell.Runs (greet n) before ()
    { before with output := before.output ++ (toString (double n) ++ \"\\n\").toUTF8 } :=
  Runs.println _

theorem main_greets : shell.Keeps greets main :=
  fun _ before => (greet_prints 21 before).then (Ends.stdout fun _ puts =>
    (puts .flush _).then (.pure (by simp; decide)))

theorem double_even (n : Nat) : double n % 2 = 0 := by
  unfold double
  omega

def twice {α : Type u} (xs : List α) : List α := xs ++ xs

def few : Nat := 2

theorem twice_length {α : Type u} (xs : List α) : (twice xs).length = few * xs.length := by
  simp only [twice, few, List.length_append]
  omega

theorem twice_starts (xs : List Nat) : match xs with
    | [] => twice xs = []
    | x :: _ => (twice xs).head? = some x := by
  cases xs <;> simp [twice]
"]

public def plainRun (context : Context) : Check Unit := do
  let dir := context.dir "plain"
  for edit in plain ++ [.write "lake-manifest.json" (manifest context.lsc),
    .copy (context.lsc / "lean-toolchain").toString "lean-toolchain"] do edit.apply dir
  discard <| step dir lint 0 []
  let clean ← step dir lint 0 ["Done: 8 of 8\nAssume SoftwareChallenge.shell: [main_greets, greet_prints]\n  \
    law SoftwareChallenge.Shell.stdin of SoftwareChallenge.shell holds at 5 of 5 samples\n",
    "\n  promise greets holds at 2 of 2 samples\nNot run by main: [twice]\n"]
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
  .replace outside "@[reducible] def disk : Outside Shell := shellAnd [empties]" "@[reducible] def nexts :
    Law Shell where
  call := return fun n => return next n
  allows
    | n, before, .ok m, after => m == n + 1 && after == before
    | _, _, .error _, _ => false
  samples _ := []

@[reducible] def follows : Law Shell := { nexts with samples _ := [(0, {}), (4294967295, Shell.busy)] }

@[extern \"drain_byte\"] opaque byte (bytes : @& ByteArray) (place : @& Nat) (inside : place < bytes.size) : \
  BaseIO UInt8

@[reducible] def bytes : Law Shell where
  Input := { it : ByteArray × Nat // ¬it.1.size ≤ it.2 }
  call := return fun it => byte it.val.1 it.val.2 (Nat.lt_of_not_le it.property)
  allows
    | it, before, .ok found, after => it.val.1[it.val.2]? == some found && after == before
    | _, _, .error _, _ => false
  samples _ := [(⟨(\"*\".toUTF8.push 2, 1), by decide⟩, {})]

@[extern \"drain_link_up\"] opaque linkUp (_ : Unit) : IO Bool

@[reducible] def links : Law Shell where
  call := return fun () => linkUp ()
  allows
    | _, before, .ok made, after => !before.files.contains \"up\" && made == !before.folders.contains \"up\" &&
      after == { before with folders := before.folders.insert \"up\" }
    | _, _, .error _, _ => false
  samples _ := [((), Shell.busy), ((), { folders := .ofList [\"up\"] })]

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
  samples _ := [(5, {})]

@[extern \"drain_ready\"] opaque ready : IO Unit

@[extern \"drain_ready\"] opaque unused : IO Unit

@[extern \"drain_apply\"] opaque applied (change : @& (UInt8 → UInt8)) (n : UInt8) : BaseIO UInt8

@[reducible] def applies : Law Shell where
  call := return fun ((change : UInt8 → UInt8), n) => applied change n
  allows
    | (change, n), before, .ok m, after => m == change n && after == before
    | _, _, .error _, _ => false
  samples _ := [((fun n => n + 1, 3), {})]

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
  .replace vocabulary "def refusal" "def must! (n : Nat) : Nat := n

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

def refusal",
  .cut vocabulary "samples _ := [" "" "samples _ := [([\"name\"], Shell.busy)]

def Drained (args : List String) (before : Shell) (code : UInt32) (after : Shell) : Prop :=
  ∃ way, way = drains ∧ way.allows args before code after

def drainsSo [∀ args before code after, Decidable (Drained args before code after)] : Promise Shell where
  allows args before code after := decide (Drained args before code after)
  samples _ := [([\"missing\"], Shell.busy)]
",
  .write "Drain/Solution/Helpers.lean" helpers,
  .replace solution "public import Drain\n" "public import Drain\nimport Drain.Solution.Helpers\n",
  .replace solution "  | _ => return 2" "  | [] => do
    let counter ← openCounter
    let same ← take counter (← add counter (must! limit).toUInt32)
    return same - (must! limit).toUInt32 + 2
  | _ => return 2",
  .replace challenge "theorem main_drains" "instance decided (args : List String) (before : Shell) (code : UInt32)
    (after : Shell) : Decidable (Drained args before code after) := sorry

theorem main_drains_so : disk.Keeps drainsSo main := by
  sorry

theorem main_quiet : Quiet main := by
  sorry

def half (n : Nat) : Nat := sorry

def rest (n : Nat) : Nat := sorry

theorem half_rest (n : Nat) : half n + rest n = n ∧ half n ≤ rest n := by
  sorry

def labelOf (token : Token) : String := sorry

theorem labelOf_plain (token : Token) : labelOf token = \"token\" := by
  sorry

def allowed (name : String) : Prop := sorry

theorem allowed_plain (name : String) (plain : name.contains '/' = false) : allowed name := by
  sorry

theorem main_drains",
  .replace solution "theorem main_drains" "theorem main_quiet_runs (before : Shell) :
    disk.Runs (main []) before 2 before := by
  refine .get (law := counts add (· + 7)) (by known) rfl fun counter acts => ?_
  refine .bind (acts (law := counts add (· + 7)) (by known) rfl _ before ⟨.ok _, before, by simp; rfl⟩)
    (fun _ _ added => ?_) (by simp)
  refine .bind (acts (law := counts take (· - 7)) (by known) rfl _ _ ⟨.ok _, _, by simp; exact ⟨rfl, rfl⟩⟩)
    (fun _ _ taken => .pure ?_) (by simp)
  simp_all

theorem main_quiet : Quiet main where
  keeps before := .mono (main_quiet_runs before) fun _ _ ends => ends.2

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

theorem main_drains",
  .replace solution "  | [] | _ :: _ :: _ => exact" "  | [] => exact .mono (main_quiet_runs before) fun
    | .ok _, _, ends => by simp_all
    | .error _, _, ends => by simp_all
  | _ :: _ :: _ => exact",
  .replace solution "(.pure (by simp_all [toString]))" "(.pure (by simp_all [toString]))

instance decided (args : List String) (before : Shell) (code : UInt32) (after : Shell) :
    Decidable (Drained args before code after) :=
  decidable_of_iff (drains.allows args before code after)
    ⟨fun fits => ⟨_, rfl, fits⟩, fun ⟨_, same, fits⟩ => same ▸ fits⟩

theorem main_drains_so : disk.Keeps drainsSo main :=
  fun args before => .mono (main_drains args before) fun
    | .ok _, _, ends => decide_eq_true ⟨_, rfl, ends⟩"]

public def coverageRun (context : Context) : Check Unit := do
  let dir := context.dir "coverage"
  context.copy dir "Drain" coverage
  discard <| step dir lint 0 ["Done: 12 of 12\n", "\nAssume disk: [main_drains, main_quiet, main_drains_so]\n",
    "\n  law follows of disk holds at 2 of 2 samples\n  law bytes of disk holds at 1 of 1 samples\n  law counts of \
      disk holds at 1 of 1 samples\n  law counts of disk holds at 1 of 1 samples\n  law links of disk holds at 2 of 2 \
      samples\n  law applies of disk holds at 1 of 1 samples\n",
    "\n  promise drains holds at 3 of 3 samples\n  promise drainsSo holds at 3 of 3 samples\n",
    "\nNot run by main: [labelOf, rest, half, allowed, decided, byte, linkUp, applied, ready, unused]\nTrusted: \
      [software_challenge, succ] and, of each run, SoftwareChallenge.Package.Trusted\n"]
  discard <| step dir comparator 0 ["Your solution is okay!"]
  discard <| step dir #["exe", "drain", "none"] 1 ["\ndrain: cannot drain none\n"]

end SoftwareChallengeTests
