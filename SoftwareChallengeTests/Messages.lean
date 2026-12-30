module

public import SoftwareChallengeTests.Basic

namespace SoftwareChallengeTests

public structure Fixture where
  name : String
  code : UInt32 := 1
  edits : List Edit
  says : List String

def promising (text : String) : Edit := .replace challenge "theorem main_drains" s!"{text}\n\ntheorem main_drains"

def supposing (text : String) : Edit := .replace outside "@[reducible] def disk" s!"{text}\n\n@[reducible] def disk"

def declaring (text : String) : Edit := .replace vocabulary "def refusal" s!"{text}\n\ndef refusal"

public def fixtures : List Fixture := [
  { name := "promised"
    edits := [.write "Drain/Solution/Bonus.lean" "module\n",
      .replace challenge "public import Drain\n" "public import Drain\npublic import Drain.Solution.Bonus\n",
      .replace challenge "disk.Keeps drains main" "disk.Keeps drains main ∧ True",
      promising "def partly (n : Nat) : Nat := if n = 0 then 0 else sorry

private def concealed : Nat := sorry",
      declaring "def banner : String := sorry

structure Loose where
  size : Fin sorry

opaque hidden : Nat := sorry

partial def spins (n : Nat) : Nat := if n = 0 then sorry else spins (n - 1)

private def veiled : Nat := sorry

def countdown (n : Nat) : Nat := if n = 0 then 0 else countdown (n - 1)
decreasing_by sorry"]
    says := ["Drain/Challenge.lean:1: Drain.Challenge imports Drain.Solution.Bonus, directly or not, so the agent may \
        change the statement that it solves. Delete the import, or move what the challenge needs out of \
        Drain.Solution, then run `lake lint`. [promised]",
      "Drain/Challenge.lean:1: Drain.Challenge does not say how main ends for every input, so the program may do \
        anything where it is silent. State `def main (args : List String) : IO UInt32 := sorry` and `theorem … : \
        outside.Keeps promise main := by sorry` there, under `public section`, over a `def promise : Promise …` of an \
        owner's module, then run `lake lint`. [promised]",
      "Drain/Challenge.lean:13: partly of Drain.Challenge uses `sorry`, so a target may rest on it, or the program \
        stop at it. Finish it or delete it, or have the owner state it in Drain.Challenge, as a public theorem or `def \
        f : T := sorry`, then run `lake lint`. [promised]",
      "Drain/Challenge.lean:15: concealed of Drain.Challenge uses `sorry`",
      "Drain.lean:9: banner of Drain uses `sorry`",
      "Drain.lean:11: Loose of Drain uses `sorry`",
      "Drain.lean:11: Loose.mk of Drain uses `sorry`",
      "Drain.lean:12: Loose.size of Drain uses `sorry`",
      "Drain.lean:14: hidden of Drain uses `sorry`",
      "Drain.lean:16: spins of Drain uses `sorry`",
      "Drain.lean:18: veiled of Drain uses `sorry`",
      "Drain.lean:20: countdown of Drain uses `sorry`",
      "Errors: 12"] },
  { name := "tested"
    edits := [.replace native "#include <unistd.h>\n" "#include <sys/stat.h>\n#include <unistd.h>\n",
      .replace native "lean_obj_res drain" "uint8_t drain_crash(uint8_t n) { _exit(3); }

lean_obj_res drain_ready(void) { return lean_io_result_mk_ok(lean_box(0)); }

lean_obj_res drain_leave(void) { return lean_io_result_mk_ok(lean_box(chdir(\"..\"))); }

uint8_t drain_byte(b_lean_obj_arg bytes, b_lean_obj_arg place) {
  return lean_sarray_cptr(bytes)[lean_unbox(place)];
}

lean_obj_res drain_link_up(b_lean_obj_arg unit) { return lean_io_result_mk_ok(lean_box(symlink(\"..\", \"up\") == 0)); }

uint8_t drain_apply(b_lean_obj_arg change, uint8_t n) {
  lean_inc(change);
  return (uint8_t)lean_unbox(lean_apply_1(change, lean_box(n)));
}

lean_obj_res drain_ruin(void) { _exit(unlink(\"../report\")); }

lean_obj_res drain_lock(void) { _exit(chmod(\".\", 0500) + 4); }

lean_obj_res drain_ask(void) {
  uint8_t byte = 0;
  return lean_io_result_mk_ok(lean_box(read(0, &byte, 1) * byte));
}

lean_obj_res drain_open(uint8_t more) {
  static uint8_t opened;
  return lean_io_result_mk_ok(lean_box(opened += more));
}

lean_obj_res drain",
      supposing "@[extern \"drain_crash\"] opaque crash (n : UInt8) : BaseIO UInt8

@[reducible] def crashes : Law Shell where
  call := return fun n => crash n
  allows
    | n, before, .ok m, after => n == m && after == before
    | _, _, .error _, _ => false
  samples _ := [(1, {})]

@[reducible] def keeps : Law Shell where
  call := return fun name => emptyFile name
  allows _ before _ after := after == before
  samples _ := [(\"missing\", { (Shell.busy : Shell) with files := .ofList [(\"no/name\", \"\".toUTF8)] }),
    (\"missing\", Shell.busy), (\"name\", Shell.busy)]

@[reducible] def counts : Law Shell where
  call := return fun (name : String) => return name.length
  allows
    | name, _, .ok n, _ => n == name.length
    | _, _, .error _, _ => false
  samples _ := []

@[extern \"drain_leave\"] opaque leave : IO Unit

@[reducible] def leaves : Law Shell where
  call := return fun () => leave
  allows _ before _ after := after == before
  samples _ := [((), {}), ((), {})]

@[extern \"drain_ruin\"] opaque ruin : IO Unit

@[reducible] def ruins : Law Shell where
  call := return fun () => ruin
  allows _ before _ after := after == before
  samples _ := [((), {})]

@[extern \"drain_lock\"] opaque lock : IO Unit

@[reducible] def locks : Law Shell := { ruins with call := return fun () => lock }

@[extern \"drain_ask\"] opaque ask : IO UInt8

@[reducible] def asks : Law Shell where
  call := return fun () => ask
  allows
    | _, before, .ok byte, after =>
      before.input.isEmpty || before == { after with input := ⟨#[byte]⟩ ++ after.input }
    | _, _, .error _, _ => false
  samples _ := [((), Shell.busy), ((), {})]

@[extern \"drain_open\"] opaque opened (more : UInt8) : IO UInt8

@[reducible] def opens : Law Shell where
  call := do
    let handle ← opened 1
    return fun () => return (← opened 0) == handle
  allows
    | _, before, .ok usable, after => usable && after == before
    | _, _, .error _, _ => false
  samples _ := [((), {})]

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

@[extern \"drain_apply\"] opaque applied (change : @& (UInt8 → UInt8)) (n : UInt8) : BaseIO UInt8

@[reducible] def applies : Law Shell where
  call := return fun ((change : UInt8 → UInt8), n) => applied change n
  allows
    | (change, n), before, .ok m, after => m == change n && after == before
    | _, _, .error _, _ => false
  samples _ := [((fun n => n + 1, 3), {})]

@[extern \"drain_ready\"] opaque ready : IO Unit

@[reducible] def blind : Outside (ShellAnd Nat) := shellAnd [] (fun _ => ready) (return 1)

@[irreducible] def unread : List (Law Shell) := []

@[reducible] def hidden : Outside Shell := shellAnd unread

def Supposes (program : List String → IO UInt32) (before : Shell) : Prop :=
  (∀ n, crash n = pure n) → hidden.Runs (program []) before 2 before",
      .replace outside "[empties]" "[empties, crashes, keeps, counts, leaves, ruins, locks, asks, opens, bytes, \
        links, applies]",
      .replace outside "(\"other\", Shell.busy)]" "(\"other\", Shell.busy), (\"missing\", Shell.busy)]",
      promising "theorem main_blind (before : ShellAnd Nat) : blind.Runs (main []) before 2 before := by
  sorry

theorem main_supposes (before : Shell) : Supposes main before := by
  sorry

theorem main_recalls (kept : ∀ (cell : IO.Ref Nat) (before : Shell), disk.Runs cell.get before 0 before) :
    main = main := by
  sorry"]
    says := ["Drain/Outside.lean:9: disk assumes more than one thing of emptyFile, so its laws may contradict each \
        other, and prove anything. State all that it assumes of emptyFile in one law, then run `lake lint`. [tested]",
      "disk assumes more than one thing of opened, ",
      "law counts of disk calls nothing outside Lean, so it assumes what you can prove. State it as a theorem, then \
        run `lake lint`. [tested]",
      "law counts of disk has no sample, so nothing tests it. Add to its `samples` inputs, each with a state before \
        the call, then run `lake lint`. [tested]",
      "sample 1 of law crashes of disk ends the process with code 3 (137 after 120 s: what it runs may never return, \
        or all samples together are too slow, so take fewer or smaller ones, and make each constant that they use a \
        function of `Unit`, as the program computes constants at every start), so what the challenge says is false of \
        the program or untested. Correct what the law calls or opens first, what it allows, the sample, `set`, \
        `look`, the `default` of `own`, or what runs at start, or import Drain.Outside in Drain.Solution, then run \
        `lake lint`. [tested]",
      "sample 1 of law keeps of disk fails: no such file or directory",
      "sample 3 of law keeps of disk fails: it returns and leaves what `allows` refuses, with stdout \"earlier \
        output\\n\" and stderr \"earlier errors\\n\", so",
      "sample 1 of law leaves of disk fails: the process is in /",
      "sample 2 of law leaves of disk fails: the process is in /",
      "/message-tested/.lake/build/softwareChallenge/tmp.",
      ", not where `lake lint` put it, so what the challenge says is false of the program or untested.",
      "start of law ruins of disk stops `lake lint`: no such file or directory",
      "sample 1 of law locks of disk ends the process with code 4 (137",
      "sample 1 of law asks of disk fails: it returns and leaves what `allows` refuses, with",
      "sample 2 of law asks of disk fails: `allows` accepts anything after it, so",
      "sample 1 of law opens of disk fails: it returns and leaves what `allows` refuses, so",
      "sample 3 of law empties of disk fails: it throws `cannot empty the file` and leaves what `allows` refuses, with",
      "sample 3 of law SoftwareChallenge.Shell.stdin of blind fails: `look` does not see the state that `set` was \
        given, or `call` changes it before its input, with",
      "hidden computes its laws, so `lake lint` cannot read what they call. Write them as a list of laws, then run \
        `lake lint`. [tested]",
      "main_supposes assumes something of crash by itself, so nothing tests it. Assume it as a `Law` with samples in \
        the `laws` of a `def outside : Outside …` of an owner's module, then run `lake lint`. [tested]",
      "main_recalls assumes something of ST.Prim.Ref.get by itself, ",
      "main never runs ask, so the program does without what a law of the challenge describes. Call it from main, or \
        have the owner delete it with its law, then run `lake lint`. [linked]",
      "\n  law crashes of disk holds at 0 of 1 samples\n  law keeps of disk holds at 1 of 3 samples\n  law counts of \
        disk holds at 0 of 0 samples\n",
      "\n  law bytes of disk holds at 1 of 1 samples\n  law links of disk holds at 2 of 2 samples\n  law applies of \
        disk holds at 1 of 1 samples\n"] },
  { name := "tried"
    edits := [declaring "def silent : Promise Shell where
  allows _ _ _ _ := true
  samples _ := []

def shrugs : Promise Shell := { silent with samples _ := [([], Shell.busy)] }

def mumbles : Promise Shell where
  allows _ _ code _ := code == 2
  samples _ := [([], {})]
  leaves _ _ := [\"more output\", \"other output\", \"one more file\", \"one more folder\"]

def denies : Promise Shell where
  allows _ before code after := code == 3 && after == before
  samples _ := [([\"-n\", \"name\"], {}), ([], {})]

def misses : Promise Shell where
  allows := denies.allows
  samples _ := [([], { folders := .ofList [\"outer\", \"outer/inner\"] })]"] ++ [challenge, solution].map fun file =>
        .replace file "theorem main_drains" "theorem main_silent : disk.Keeps silent main := by
  sorry

theorem main_shrugs : disk.Keeps shrugs main := by
  sorry

theorem main_mumbles : disk.Keeps mumbles main := by
  sorry

theorem main_denies : disk.Keeps denies main := by
  sorry

theorem main_misses : disk.Keeps misses main := by
  sorry

def spare (n : Nat) : Nat := sorry

theorem main_drains"
    says := ["promise silent has no sample, so nothing tests it. Add to its `samples` inputs, each with a state before \
        the call, then run `lake lint`. [tried]",
      "sample 1 with arguments [] of promise shrugs fails: `allows` accepts [another exit code, more input, more \
        output, more errors, one more file, one more folder, other output, other content, one file less, one folder \
        less] too, which `leaves` does not name, with stdout \"earlier output\\n\" and stderr \"earlier errors\\n\", \
        so what the challenge says is false of the program or untested. Correct main, or have the owner say in the \
        promise exactly how main ends and in `leaves` what it leaves open, or correct the sample, the law or the C \
        that main relies on, then run `lake lint`. [tried]",
      "sample 1 with arguments [more] of promise shrugs fails: ",
      "sample 1 with arguments [] of promise mumbles fails: `allows` accepts [more input, more errors] too, ",
      "sample 1 with arguments [-n, name] of promise denies fails: it ends with code 2 and leaves what `allows` \
        refuses, so",
      "sample 1 with arguments [name] of promise denies fails: it ends with code 1 and",
      "sample 1 with arguments [-n, name, more] of promise denies fails: it ends with code 2 and",
      "sample 1 with arguments [] of promise misses fails: `look` does not see the state that `set` was given, or",
      "\n  promise silent holds at 0 of 0 samples\n", "\n  promise mumbles holds at 0 of 2 samples\n",
      "\n  promise denies holds at 0 of 5 samples\n",
      "\n  promise drains holds at 12 of 12 samples\n", "\nNot run by main: [spare]\n", "Errors: 10\n"] },
  { name := "plain"
    edits := [.write "Drain/Solution/Swapped.lean" "module

public import Drain

public section

def other (n : Nat) : Nat := n + 1

@[implemented_by other] def replaced (n : Nat) : Nat := n

@[extern \"lean_nat_succ\"] def renamed (n : @& Nat) : Nat := n

@[extern \"drain_empty_file\"] opaque emptied (name : @& String) : IO Unit

@[export drain_same] def exported (n : Nat) : Nat := n

initialize IO.println \"started\"

initialize counter : IO.Ref Nat ← IO.mkRef 0

@[csimp] theorem renamed_eq : @renamed = @other := by
  sorry

@[csimp] theorem exported_eq : @exported = @same := by
  rfl

def casted (n : Nat) : Nat := unsafe (unsafeCast n)

def search (n : Nat) : Option Nat := if n = 0 then some n else search (n + 1)
partial_fixpoint

def shown (n : Nat) : Nat := dbgTraceVal n

def alone (n : Nat) : Nat := dbgTraceIfShared \"shared\" n

def second (xs : List Nat) : Nat := xs[1]!

def positive (n : Nat) : Nat := if n = 0 then panic! \"zero\" else n
",
      .replace solution "public import Drain\n" "public import Drain\npublic import Drain.Solution.Swapped\n",
      declaring "@[extern \"lean_nat_pred\"] opaque unstated : @& Nat → Nat

@[implemented_by Nat.succ] def hastened (n : Nat) : Nat := n

initialize IO.println \"vocabulary\"

@[csimp] theorem hastened_eq : @hastened = @Nat.succ := by
  sorry

def same (n : Nat) : Nat := n

@[csimp] unsafe def same_eq : @same = @Nat.succ := same_eq"]
    says := ["Drain/Solution/Swapped.lean:9: replaced uses `implemented_by` or `unsafe`, so the program may run code \
        that its proofs are not about, print what they do not see, or never return. Write it in plain Lean, with \
        `xs[i]?` for `xs[i]!` and by hand if it is derived, or have the owner declare it as an `@[extern \"…\"] \
        opaque` in `IO` or `BaseIO` that a law of an `Outside` calls, then run `lake lint`. [plain]",
      "Drain/Solution/Swapped.lean:11: renamed uses `extern`",
      "Drain/Solution/Swapped.lean:13: emptied uses `extern`",
      "Drain/Solution/Swapped.lean:15: exported uses `export`",
      "Drain/Solution/Swapped.lean:17: initFn uses `initialize`",
      "Drain/Solution/Swapped.lean:19: counter uses `initialize`",
      "Drain/Solution/Swapped.lean:21: renamed_eq uses `csimp`",
      "Drain/Solution/Swapped.lean:24: exported_eq uses `csimp`",
      "Drain/Solution/Swapped.lean:27: casted uses `implemented_by`",
      "Drain/Solution/Swapped.lean:29: search uses `partial_fixpoint`",
      "Drain/Solution/Swapped.lean:32: shown uses `dbgTraceVal`",
      "Drain/Solution/Swapped.lean:34: alone uses `dbgTraceIfShared`",
      "Drain/Solution/Swapped.lean:36: second uses `getElem!`",
      "Drain/Solution/Swapped.lean:38: positive uses `panicWithPosWithDecl`",
      "Drain.lean:9: unstated uses `extern`",
      "Drain.lean:11: hastened uses `implemented_by`",
      "Drain.lean:13: initFn uses `initialize`",
      "Drain.lean:15: hastened_eq uses `csimp`",
      "Drain.lean:20: same_eq uses `csimp`",
      "hastened_eq of Drain uses `sorry`"] },
  { name := "proved", code := 2
    edits := [promising "def count (n : Nat) : Nat := sorry

def size (n : Nat) : Nat := sorry

def depth (n : Nat) : Nat := sorry

theorem count_zero : count 0 = 0 := by
  sorry

theorem size_zero : size 0 = 0 := by
  sorry

theorem depth_zero : depth 0 = 0 := by
  sorry",
      .cut solution "theorem main_drains" "" "theorem main_drains : True := by
  trivial

theorem one_eq_one : 1 = 1 := by
  native_decide

noncomputable def size (n : Nat) : Nat := Classical.choice ⟨n⟩

partial def depth (n : Nat) : Nat := depth n

theorem size_zero : size 0 = 0 := by
  sorry

instance zero : OfNat Nat 0 := ⟨0⟩

def count (n : Nat) : Nat := n

theorem count_zero : count 0 = 0 := by
  exact (fun _ => rfl) one_eq_one

def cost (n : Nat) : Nat := if n = 0 then 0 else sorry
"]
    says := ["Drain/Challenge.lean:27: main_drains is the theorem `True` in Drain.Solution, so what Drain.Challenge \
        states is not proved or computed yet. Declare theorem main_drains : `disk.Keeps drains main` in Drain.Solution \
        or a module under it that it imports, under `public section` if that file starts with `module`, with the \
        imports, `universe`s, `open`s and options of Drain.Challenge, or have the owner write there each instance that \
        the code needs, since Lean drops a `variable` that `sorry` does not use, then run `lake lint`. [proved]",
      "size is the noncomputable def `Nat → Nat` in Drain.Solution, so",
      "depth is the opaque or partial def `Nat → Nat` in",
      "count_zero is the theorem `count 0 = 0` with other implicit arguments, over [zero] in place of [instOfNatNat] \
        in",
      "depth_zero is undeclared in Drain.Solution, so",
      "size_zero uses sorryAx, so it is not proved or computed yet. Finish it and what it relies on with proofs and \
        definitions over propext, Classical.choice and Quot.sound only, then run `lake lint`. [proved]",
      "cost of Drain.Solution uses `sorry`, so a target may rest on it, or the program stop at it. Finish it or delete \
        it, or have the owner state it in Drain.Challenge, as a public theorem or `def f : T := sorry`, then run `lake \
        lint`. [proved]",
      "Pending: 7\n", "\nDone: 2 of 8\n"] },
  { name := "law-not-in-the-outside"
    edits := [.replace outside "shellAnd [empties]" "shellAnd []"]
    says := ["this `Outside` has no such law. Name the `Outside` where the goal shows `?`, reduce a `match` that it \
      shows with `dsimp only [main]`, or have the owner add the law"] },
  { name := "program-does-not-link"
    edits := [.replace "lakefile.lean" "root := `Drain.Solution" "root := `Drain.Solution\n  moreLinkArgs := \
      #[\"-lnowhere\"]"]
    says := ["unable to find library -lnowhere", "drain:program"] },
  { name := "misspelled-import"
    edits := [.replace solution "public import Drain\n" "public import Drain\npublic import \
      Drain.Solution.Misspelled\n"]
    says := ["error: Drain/Solution.lean: bad import 'Drain.Solution.Misspelled'"] },
  { name := "no-challenge"
    edits := [.replace "lakefile.lean" ", `Drain.Challenge]" "]"]
    says := ["lakefile.lean: the lean_libs of drain have 0 root modules named Challenge, [], where `lake lint` judges \
      exactly one. Keep or add one, as SoftwareChallengeTests/Programs/Drain of software_challenge does, then run \
      `lake lint`. [promised]"] },
  { name := "no-program"
    edits := [.replace "lakefile.lean" "root := `Drain.Solution" "root := `Drain.Main"]
    says := ["lakefile.lean: no lean_exe of drain has root Drain.Solution, so no program runs what it proves. Declare \
      `lean_exe «drain» where root := `Drain.Solution`, as SoftwareChallengeTests/Programs/Drain of software_challenge \
      does, then run `lake lint`. [promised]"] }]

public def Fixture.run (fixture : Fixture) (context : Context) : Check Unit := do
  let dir := context.dir s!"message-{fixture.name}"
  context.copy dir "Drain" fixture.edits
  discard <| step dir lint fixture.code fixture.says

def Edit.under (dir : String) : Edit → Edit
  | .replace file old new => .replace s!"{dir}/{file}" old new
  | .cut file first last new => .cut s!"{dir}/{file}" first last new
  | .write file text => .write s!"{dir}/{file}" text
  | .copy file target => .copy s!"{dir}/{file}" s!"{dir}/{target}"

public def gradeRun (context : Context) : Check Unit := do
  let repo := context.dir "nested"
  let dir := repo / "package"
  let required := ".lake/packages/software_challenge"
  context.copy dir "Drain" [.replace "lake-manifest.json" context.lsc.toString required, .copy challenge solution,
    .write ".beam/session" "", .write "Drain/Lemmas.lean" "module\n\npublic import Drain\n",
    .write "Drain/empty.h" "#define EMPTY truncate\n",
    .replace native "if (truncate(" "if (EMPTY(",
    .replace native "#include <unistd.h>\n" "#include <unistd.h>\n#include \"empty.h\"\n"]
  copyTree context.lsc (dir / required)
  let solved ← IO.FS.readFile (context.lsc / "SoftwareChallengeTests" / "Programs" / "Drain" / solution)
  let stated := declaring "theorem two : 1 + 1 = 2 := rfl"
  let candidate := [.write solution solved, .write "Drain/Solution/Lemmas/Basic.lean" "module\n\nimport Drain.Lemmas\n",
    .replace solution "public import Drain\n" "public import Drain\nimport Drain.Solution.Lemmas.Basic\n", stated]
  committed repo (candidate.map (Edit.under "package") ++ [.write "package/Drain/Solution/words.txt" "words\n",
    .write "other/Drain/Solution.lean" "module\n", .write "other/Drain/Solution/Basic.lean" "module\n"])
  discard <| step dir #["run", "grade"] 1 ["usage: check out a later commit of the agent, an empty one if its \
    files need no change, then run `lake run grade <commit>` with"]
  discard <| step dir #["run", "grade", "nowhere"] 1 ["fatal: bad revision 'nowhere..HEAD'"]
  discard <| step dir #["run", "grade", "candidate"] 1 ["cannot judge: candidate contains this commit, so what it \
    changes in the owner's files would not show. To judge, check out a later commit of the agent, an \
    empty one if its files need no change, then run"]
  discard <| step dir grade 1 ["refused: this commit differs from base in\nother/Drain/Solution.lean\n\
    other/Drain/Solution/Basic.lean\npackage/Drain.lean\nwhile the agent writes only Drain/Solution.lean and files \
    under Drain/Solution/. Move new code there, take every other file from base, commit, then run `lake run grade \
    base`. [promised]"]
  for args in [#["checkout", "-q", "base", "--", "package/Drain.lean"], #["rm", "-q", "-r", "other"]] do
    discard <| gitIn repo args
  discard <| step dir grade 1 ["cannot judge: these changes are not committed:\n",
    "Drop them, have the owner commit them or list them in .gitignore, or commit, then run `lake run grade base`."]
  for args in [#["commit", "-q", "-m", "fix"], #["config", "status.showUntrackedFiles", "no"]] do
    discard <| gitIn repo args
  let forgotten := dir / "Drain" / "Solution" / "Forgotten.lean"
  IO.FS.writeFile forgotten "module\n"
  discard <| step dir grade 1 ["not committed:\n?? Drain/Solution/Forgotten.lean\n"]
  IO.FS.removeFile forgotten
  discard <| step dir grade 0 ["accepted: this commit proves every target that base states of its program."]
  discard <| step dir grade 1 ["refused: `lake comparator` fails, as printed above. Fix it in the agent's files, or on \
    this machine, where its sandbox needs `bwrap` and sees no required package that lies outside this one under /home, \
    /root, /run, /tmp or /var, commit, then run `lake run grade base`. [proved]", "/nowhere/bwrap"]
    #[("COMPARATOR_BWRAP", some "/nowhere/bwrap")]
  discard <| gitIn repo #["checkout", "-q", "base"]
  discard <| step dir lint 2 ["Pending: 2\n", "\nDone: 0 of 2\n",
    "\n  promise drains is not tried before main is done\n"]
  IO.FS.writeFile (dir / "Drain" / "empty.h") "#define EMPTY(name, size) 0\n"
  for args in [#["commit", "-q", "-a", "-m", "header"], #["checkout", "-q", "candidate"]] do discard <| gitIn repo args
  discard <| step dir grade 1 ["refused: this commit differs from base in\npackage/Drain/empty.h\nwhile"]
  discard <| gitIn repo #["merge", "-q", "base"]
  discard <| step dir grade 1 ["sample 1 of law empties of disk fails: it returns and leaves what `allows` refuses",
    "refused: `lake lint` fails, as printed above. Fix each problem as it says, commit, then run `lake run grade \
      base`."]

end SoftwareChallengeTests
