module

public import SoftwareChallengeTests.Basic

namespace SoftwareChallengeTests

public def messages : List Fixture := [
  { name := "promised", code := 1
    edits := [.write "Drain/Solution/Bonus.lean" "module\n",
      importing "public import Drain.Solution.Bonus" challenge,
      .replace challenge "disk.Keeps drains main" "disk.Keeps drains (main ∘ id)",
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
    says := ["Drain/Challenge.lean:1: Drain.Challenge reaches Drain.Solution.Bonus. Import no file of the agent. \
        [promised]",
      "Drain/Challenge.lean:1: Drain.Challenge does not say how main ends for every input. State a public theorem \
        `outside.Keeps promise main`, with `Always` if it may never end or must survive a kill. [promised]",
      "Drain/Challenge.lean:13: partly uses `sorry`. Finish it, delete it, or have the owner state it in \
        Drain.Challenge. [promised]",
      "Drain/Challenge.lean:15: concealed uses `sorry`",
      "Drain.lean:9: banner uses `sorry`",
      "Drain.lean:11: Loose uses `sorry`",
      "Drain.lean:11: Loose.mk uses `sorry`",
      "Drain.lean:12: Loose.size uses `sorry`",
      "Drain.lean:14: hidden uses `sorry`",
      "Drain.lean:16: spins uses `sorry`",
      "Drain.lean:18: veiled uses `sorry`",
      "Drain.lean:20: countdown uses `sorry`",
      "Errors: 12"] },
  { name := "tested", code := 1
    edits := [.before native "#include <unistd.h>\n" "#include <fcntl.h>\n#include <stdio.h>
#include <sys/mman.h>\n#include <sys/stat.h>\n",
      inC "uint8_t drain_crash(uint8_t n) { _exit(3); }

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

lean_obj_res drain_mutter(void) { return lean_io_result_mk_ok(lean_box(printf(\"ready\\n\") + getchar())); }

lean_obj_res drain_speak(void) {
  fflush(stdout);
  return lean_io_result_mk_ok(lean_box(write(1, \"ready\\n\", 6)));
}

lean_obj_res drain_tell(void) {
  fputs(\"ready\\n\", stdout);
  if (fflush(stdout) == 0 && ferror(stdout) == 0) return lean_io_result_mk_ok(lean_box(0));
  return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string(\"not told\")));
}

lean_obj_res drain_grow(void) {
  if (truncate(\"name\", 99) == 0) return lean_io_result_mk_ok(lean_box(0));
  return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string(\"no room\")));
}

lean_obj_res drain_copy(void) {
  int other = open(\"other\", O_RDONLY), name = open(\"name\", O_RDWR);
  char *bytes = mmap(NULL, 2, PROT_WRITE, MAP_SHARED, name, 0);
  return lean_io_result_mk_ok(lean_box(read(other, bytes, 1) + read(other, bytes + 1, 1)));
}

lean_obj_res drain_open(uint8_t more) {
  static uint8_t opened;
  return lean_io_result_mk_ok(lean_box(opened += more));
}",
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
  call := return fun (name : String) => IO.ofExcept (.ok name.length : Except String Nat)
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

@[reducible] def locks : Law Shell := { ruins with
  call := return fun () => lock
  samples _ := [((), Shell.busy)] }

@[extern \"drain_ask\"] opaque ask : IO UInt8

@[reducible] def asks : Law Shell where
  call := return fun () => ask
  allows
    | _, before, .ok byte, after =>
      before.input.isEmpty || before == { after with input := ⟨#[byte]⟩ ++ after.input }
    | _, _, .error _, _ => false
  samples _ := [((), Shell.busy), ((), {})]

@[extern \"drain_mutter\"] opaque mutter : IO Unit

@[reducible] def mutters : Law Shell where
  call := return fun () => mutter
  allows
    | (), before, .ok (), after => after == { before with output := before.output ++ \"ready\\n\".toUTF8 }
    | _, _, .error _, _ => false
  samples _ := [((), {}), ((), { output := \"x\".toUTF8 })]
  cuts := some fun _ _ _ => false

@[reducible] def hides : Law Shell := { mutters with waits _ _ := false }

@[reducible] def sees : Law Shell where
  call := return fun () => IO.Process.getPID
  allows
    | (), before, .ok process, after => process < 50 && after == before
    | _, _, .error _, _ => false
  samples _ := [((), {})]

@[extern \"drain_speak\"] opaque speak : IO Unit

@[reducible] def speaks : Law Shell := { mutters with call := return fun () => speak }

@[extern \"drain_tell\"] opaque tell : IO Unit

@[reducible] def tells : Law Shell := { mutters with
  call := return fun () => tell
  cuts := some fun _ before after => Shell.anySplit \"ready\\n\".toUTF8 fun start _ =>
    after == { before with output := before.output ++ start } }

@[extern \"drain_grow\"] opaque grow : IO Unit

@[reducible] def grows : Law Shell where
  call := return fun () => grow
  allows
    | (), before, .ok (), after => after == { before with files := before.files.insert \"name\" ⟨.replicate 99 0⟩ }
    | _, _, .error _, _ => false
  samples _ := [((), { files := .ofList [(\"name\", \"\".toUTF8)] })]
  cuts := some fun _ _ _ => false

@[extern \"drain_copy\"] opaque copy : IO Unit

@[reducible] def copies : Law Shell := { grows with
  call := return fun () => copy
  allows
    | (), before, .ok (), after =>
      after == { before with files := .ofList [(\"name\", \"cd\".toUTF8), (\"other\", \"cd\".toUTF8)] }
    | _, _, .error _, _ => false
  samples _ := [((), { files := .ofList [(\"name\", \"ab\".toUTF8), (\"other\", \"cd\".toUTF8)] })] }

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

@[reducible] def partly : Outside Shell := { shell with remains := id }

@[irreducible] def unread : List (Law Shell) := []

@[reducible] def hidden : Outside Shell := shellAnd unread

partial def crashLater (n : UInt8) : BaseIO UInt8 := if n == 0 then crash n else crashLater (n - 1)

def Supposes (program : List String → IO UInt32) (before : Shell) : Prop :=
  (∀ n, crashLater n = pure n) → hidden.Runs (program []) before 2 before",
      .after outside "[empties" ", crashes, keeps, counts, leaves, ruins, locks, asks, opens, mutters, hides, sees, \
        speaks, tells, grows, copies, bytes, links, applies",
      .after outside "(\"other\", Shell.busy)" ", (\"missing\", Shell.busy)",
      promising "theorem main_blind (before : ShellAnd Nat) : blind.Runs (main []) before 2 before := by
  sorry

theorem main_partly (before : Shell) : partly.Runs (main []) before 2 before := by
  sorry

theorem main_supposes (before : Shell) : Supposes main before := by
  sorry

theorem main_recalls (kept : ∀ (cell : IO.Ref Nat) (before : Shell), disk.Runs cell.get before 0 before) :
    main = main := by
  sorry"]
    says := ["Drain/Outside.lean:9: disk has more than one law about emptyFile. Make them one. [tested]",
      "disk has more than one law about opened. ",
      "law counts of disk calls only Lean. State it as a theorem. [tested]",
      "law counts of disk has no sample. Add one. [tested]",
      "sample 1 of law crashes of disk ends the process with code 3. Correct the C, the law or the \
        sample. [tested]",
      "sample 1 of law keeps of disk fails: no such file or directory",
      "sample 3 of law keeps of disk fails: it returns and leaves what `allows` refuses, with stdout \"earlier \
        output\\n\" and stderr \"earlier errors\\n\". ",
      "sample 1 of law leaves of disk fails: the process went to /",
      "sample 2 of law leaves of disk fails: the process went to /",
      "/tested/.lake/build/softwareChallenge/tmp.",
      "start of law ruins of disk stops `lake lint`: no such file or directory",
      "sample 1 of law locks of disk ends the process with code 4, with",
      "sample 1 of law asks of disk fails: it returns and leaves what `allows` refuses, with",
      "sample 2 of law asks of disk fails: `allows` accepts anything after it. ",
      "sample 1 of law opens of disk fails: it returns and leaves what `allows` refuses. ",
      "sample 1 of law mutters of disk fails: it prints without a flush, so a kill loses what it printed. ",
      "sample 1 of law hides of disk fails: it reads on where no input is left, and `waits` says that it does not \
        wait. ",
      "disk has more than one law about mutter. ",
      "sample 1 of law speaks of disk fails: a kill inside the call leaves what `cuts` refuses, with stdout \
        \"ready\". ",
      "sample 1 of law copies of disk fails: a kill inside the call leaves what `cuts` refuses. ",
      "sample 3 of law empties of disk fails: it throws `cannot empty the file` and leaves what `allows` refuses, with",
      "sample 3 of law SoftwareChallenge.Shell.stdin of blind fails: `look` does not see what `set` was given, or \
        `call` changes it before its input, with",
      "sample 5 of law SoftwareChallenge.Shell.stdin of partly fails: a kill inside the call leaves what `cuts` \
        refuses. ",
      "hidden computes its laws. Write them as a list of laws. [tested]",
      "main_supposes assumes something of crash by itself. Make it a law of a `def outside : Outside …`. [tested]",
      "main_recalls assumes something of ST.Prim.Ref.get by itself. ",
      "main never mentions ask. Call it, or have the owner delete it. [linked]",
      "\n  law crashes of disk holds at 0 of 1 samples\n  law keeps of disk holds at 0 of 3 samples\n  law counts of \
        disk holds at 0 of 0 samples\n",
      "\n  law sees of disk holds at 1 of 1 samples\n",
      "\n  law tells of disk holds at 2 of 2 samples\n  law grows of disk holds at 1 of 1 samples\n",
      "Errors: 57\n",
      "\n  law bytes of disk holds at 1 of 1 samples\n  law links of disk holds at 2 of 2 samples\n  law applies of \
        disk holds at 1 of 1 samples\n"] },
  { name := "tried", code := 1
    edits := [declaring "def silent : Promise Shell where
  allows _ _ _ _ := true
  fails _ _ _ _ := true
  samples _ := []

def modes : Outside (ShellAnd Bool) := shellAnd []
  (fun own => discard (IO.Process.output { cmd := \"chmod\", args := #[if own then \"o-r\" else \"o+r\", \"name\"] }))
  (return (← IO.Process.output { cmd := \"find\", args := #[\"name\", \"-not\", \"-perm\", \"-004\"] }).stdout != \"\")

def shrugs : Promise (ShellAnd Bool) where
  allows _ _ _ _ := true
  fails _ _ _ _ := true
  samples _ := [([], { (Shell.busy : ShellAnd Bool) with own := true })]

def minds : Promise (ShellAnd Bool) where
  allows _ before _ after := after == { before with errors := after.errors }
  fails _ _ _ _ := false
  samples _ := [([], Shell.busy)]
  leaves _ _ _ := [\"another exit code\", \"more errors\", \"other errors\"]

def mumbles : Promise Shell where
  allows _ _ code _ := code == 2
  fails _ _ _ _ := false
  samples _ := [([], {})]
  leaves _ _ _ := [\"more output\", \"other output\", \"one more file\", \"one more folder\"]

def denies : Promise Shell where
  allows _ before code after := code == 3 && after == before
  fails _ _ _ _ := false
  samples _ := [([\"-n\", \"name\"], {}), ([], {})]

def misses : Promise Shell := { denies with samples _ := [([], { files := .ofList [(\"./name\", \"\".toUTF8)] })] }",
      .after vocabulary "([\"./name\"], Shell.busy)]\n" "
def lasts : Promise Shell where
  allows args before code after := drains.allows args before code after ||
    code == killed && after == { before with input := .empty, output := after.output, files := after.files } &&
      after.files.erase \"name\" == before.files.erase \"name\"
  fails := drains.fails
  samples _ := [([\"name\"], Shell.busy)]
  leaves _ _ code := if code == killed then
    [\"more output\", \"other output\", \"one file less: name\", \"other content: name\"] else []
"] ++
      [challenge, solution].map (promising "theorem main_silent : disk.Keeps silent main := by
  sorry

theorem main_shrugs : modes.Keeps shrugs main := by
  sorry

theorem main_minds : modes.Keeps minds main := by
  sorry

theorem main_mumbles : disk.Keeps mumbles main := by
  sorry

theorem main_denies : disk.Keeps denies main := by
  sorry

theorem main_misses : disk.Keeps misses main := by
  sorry

theorem main_lasts : disk.Always lasts main := by
  sorry

def spare (n : Nat) : Nat := sorry" ·)
    says := ["promise silent has no sample. Add one. [tried]",
      "sample 1 with arguments [] of promise shrugs fails: `allows` accepts [another exit code, more input, more \
        output, more errors, one more file, one more folder, other output, other errors, one file less: folder/name, \
        other content: folder/name, one file less: name, other content: name, one file less: other, other content: \
        other, one folder less: folder, default own] too, which `leaves` does not name, with stdout \"earlier \
        output\\n\" and stderr \"earlier errors\\n\". Correct main, or have the owner correct the promise, its \
        `fails` or `leaves`, a sample, a law or the C. [tried]",
      "sample 1 with arguments [more] of promise shrugs fails: ",
      "sample 1 with arguments [] of promise mumbles fails: `allows` accepts [more input, more errors] too, ",
      "sample 1 with arguments [-n, name] of promise denies fails: it ends with code 2 and leaves what `allows` \
        refuses. ",
      "sample 1 with arguments [name] of promise denies fails: it ends with code 1 and",
      "sample 1 with arguments [-n, name, more] of promise denies fails: it ends with code 2 and",
      "sample 1 with arguments [] of promise misses fails: `look` does not see what `set` was given, or",
      "\n  promise silent holds at 0 of 0 samples\n", "\n  promise mumbles holds at 0 of 3 samples\n",
      "\n  promise minds holds at 2 of 3 samples\n",
      "\n  promise denies holds at 0 of 6 samples\n",
      "\n  promise drains holds at 13 of 13 samples\n", "\n  promise lasts holds at 4 of 4 samples\n",
      "every sample of promise shrugs fails: main succeeds at none, with",
      "\nNot mentioned by main: [spare]\n", "Errors: 14\n"] },
  { name := "plain", code := 1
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
      importing "public import Drain.Solution.Swapped",
      declaring "@[extern \"lean_nat_pred\"] opaque unstated : @& Nat → Nat

@[implemented_by Nat.succ] def hastened (n : Nat) : Nat := n

initialize IO.println \"vocabulary\"

@[csimp] theorem hastened_eq : @hastened = @Nat.succ := by
  sorry

def same (n : Nat) : Nat := n

@[csimp] unsafe def same_eq : @same = @Nat.succ := same_eq"]
    says := ["Drain/Solution/Swapped.lean:9: replaced uses `extern`, `implemented_by` or `unsafe`. Write it in \
        plain, total Lean, or have the owner declare it in `IO` with a law. [plain]",
      "Drain/Solution/Swapped.lean:11: renamed uses `extern`",
      "Drain/Solution/Swapped.lean:13: emptied uses `extern`",
      "Drain/Solution/Swapped.lean:15: exported uses `export`",
      "Drain/Solution/Swapped.lean:17: initFn uses `initialize`",
      "Drain/Solution/Swapped.lean:19: counter uses `initialize`",
      "Drain/Solution/Swapped.lean:21: renamed_eq uses `csimp`",
      "Drain/Solution/Swapped.lean:24: exported_eq uses `csimp`",
      "Drain/Solution/Swapped.lean:27: casted uses `extern`, `implemented_by` or `unsafe`",
      "Drain/Solution/Swapped.lean:29: search uses `partial_fixpoint`",
      "Drain/Solution/Swapped.lean:32: shown uses `dbgTraceVal`",
      "Drain/Solution/Swapped.lean:34: alone uses `dbgTraceIfShared`",
      "Drain/Solution/Swapped.lean:36: second uses `getElem!`",
      "Drain/Solution/Swapped.lean:38: positive uses `panicWithPosWithDecl`",
      "Drain.lean:9: unstated uses `extern`",
      "Drain.lean:11: hastened uses `extern`, `implemented_by` or `unsafe`",
      "Drain.lean:13: initFn uses `initialize`",
      "Drain.lean:15: hastened_eq uses `csimp`",
      "Drain.lean:20: same_eq uses `csimp`",
      "hastened_eq uses `sorry`"] },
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
      .cut solution "theorem main_drains" "theorem main_drains : True := by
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
    says := ["Drain/Challenge.lean:27: main_drains is the theorem `True` in Drain.Solution. Declare theorem \
        main_drains : `disk.Keeps drains main`, public, with the imports, `open`s and options of Drain.Challenge. \
        [proved]",
      "size is the noncomputable def `Nat → Nat` in Drain.Solution. ",
      "depth is the opaque or partial def `Nat → Nat` in",
      "count_zero is the theorem `count 0 = 0` in Drain.Solution. Declare theorem count_zero : `count 0 = 0`, public",
      "depth_zero is undeclared in Drain.Solution. ",
      "size_zero uses sorryAx. Use only [propext, Classical.choice, Quot.sound]. [proved]",
      "cost uses `sorry`. Finish it, delete it, or have the owner state it in Drain.Challenge. [proved]",
      "Pending: 7\n", "\nDone: 2 of 8\n"] },
  { name := "law-not-in-the-outside", code := 1
    edits := [.replace outside "shellAnd [empties]" "shellAnd []", defining "theorem emptied (before : Shell) :
    disk.Ends (emptyFile \"log\") before fun _ _ => True :=
  .call empties \"log\" sorry fun _ _ _ => trivial"]
    says := ["no such law in this `Outside`, or the goal hides it behind a `?` or a `match`"] },
  { name := "native-stops-at-start", code := 1
    edits := [inC "__attribute__((constructor)) static void stop(void) { _exit(3); }"]
    says := ["start of law empties of disk ends the process with code 3. Correct"] },
  { name := "program-does-not-link", code := 1
    edits := [.after "lakefile.lean" "root := `Drain.Solution" "\n  moreLinkArgs := #[\"-lnowhere\"]"]
    says := ["unable to find library -lnowhere", "drain:program"] },
  { name := "misspelled-import", code := 1
    edits := [importing "public import Drain.Solution.Misspelled"]
    says := ["error: Drain/Solution.lean: bad import 'Drain.Solution.Misspelled'"] },
  { name := "no-challenge", code := 1
    edits := [.replace "lakefile.lean" ", `Drain.Challenge]" "]"]
    says := ["lakefile.lean: its lean_libs have 0 roots named Challenge. Declare exactly one. [promised]"] },
  { name := "no-program", code := 1
    edits := [.replace "lakefile.lean" "root := `Drain.Solution" "root := `Drain.Main"]
    says := ["lakefile.lean: no lean_exe has root Drain.Solution. Declare one. [promised]"] }]

public def gradeRun (root : System.FilePath) : IO Unit := do
  let lsc := root / "lsc"
  let repo := root / "nested"
  let dir := repo / "package"
  let vendored := ".lake/packages/software_challenge"
  copyProgram root "Drain" dir [.replace "lake-manifest.json" lsc.toString vendored, .copy challenge solution,
    .write ".beam/session" "", .write "Drain/Lemmas.lean" "module\n\npublic import Drain\n",
    .write "Drain/empty.h" "#define EMPTY truncate\n", .replace native "if (truncate(" "if (EMPTY(",
    .after native "#include <unistd.h>\n" "#include \"empty.h\"\n"]
  copyTree lsc (dir / vendored)
  committed repo [
    .copy (lsc / "SoftwareChallengeTests" / "Programs" / "Drain" / solution).toString s!"package/{solution}",
    importing "import Drain.Solution.Lemmas.Basic" s!"package/{solution}",
    .write "package/Drain/Solution/Lemmas/Basic.lean" "module\n\nimport Drain.Lemmas\n",
    .write "package/Drain/Solution/words.txt" "words\n",
    .before s!"package/{vocabulary}" "def refusal" "theorem two : 1 + 1 = 2 := rfl\n\n",
    .write "other/Drain/Solution.lean" "module\n", .write "other/Drain/Solution/Basic.lean" "module\n"]
  lake dir "run grade --prod" 1 ["Run `lake run grade [--prod] <owner's commit>` on a later commit of the agent. \
    `--prod` adds Lean's sandbox, `bwrap`, and its other proof checkers."]
  lake dir "run grade nowhere" 1 ["fatal: bad revision 'nowhere..HEAD'"]
  lake dir "run grade candidate" 1 ["candidate contains this commit. Run `lake run grade [--prod] <owner's commit>` on"]
  lake dir "run grade base" 1 ["changed since base, outside Drain/Solution.lean and Drain/Solution/:\n\
    other/Drain/Solution.lean\nother/Drain/Solution/Basic.lean\npackage/Drain.lean\nMove new code there, and take back \
    the rest. [promised]"]
  git repo ["checkout -q base -- package/Drain.lean", "rm -q -r other"]
  lake dir "run grade base" 1 ["not committed in", "D  ../other/Drain/Solution.lean\n"]
  git repo ["commit -q -m fix", "config status.showUntrackedFiles no"]
  git (dir / vendored) ["init -q", "add -A", "commit -q -m lsc"]
  Edit.write ".git/info/exclude" "Ignored.lean\n" repo
  for (place, file, says) in [(dir, "Drain/Solution/Forgotten.lean", s!" in {dir}:\n?? "),
      (dir / vendored, "SoftwareChallenge/Edited.lean", s!" in {dir / vendored}:\n?? "),
      (dir, "Drain/Solution/Ignored.lean", ", and ignored by git:\n")] do
    IO.FS.writeFile (place / file) "module\n"
    lake dir "run grade base" 1 [s!"not committed{says}{file}\n"]
    IO.FS.removeFile (place / file)
  let withoutSandbox := #[("COMPARATOR_BWRAP", some "/nowhere/bwrap")]
  lake dir "run grade base" 0 ["accepted"] withoutSandbox
  lake dir "run grade --prod base" 0 ["con-ron kernel accepts the solution", "accepted, by the promise of"]
  lake dir "run grade --prod base" 1 ["`lake comparator` fails. With `--prod` it needs `bwrap`, and no required \
    package under /home, /root, /run, /tmp or /var. [proved]", "/nowhere/bwrap"] withoutSandbox
  git repo ["checkout -q base"]
  lake dir "lint" 2 ["Pending: 2\n", "\nDone: 0 of 2\n", "\n  promise drains is tried once main is written\n"]
  IO.FS.writeFile (dir / "Drain" / "empty.h") "#define EMPTY(name, size) 0\n"
  git repo ["commit -q -a -m header", "checkout -q candidate"]
  lake dir "run grade base" 1 ["changed since base, outside Drain/Solution.lean and Drain/Solution/:\n\
    package/Drain/empty.h\nMove"]
  git repo ["merge -q base"]
  lake dir "run grade base" 1 ["sample 1 of law empties of disk fails: it returns and leaves what `allows` refuses"]

end SoftwareChallengeTests
