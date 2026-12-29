module

public import SoftwareChallengeTests.Basic

namespace SoftwareChallengeTests

public structure Fixture where
  name : String
  code : UInt32 := 1
  edits : List Edit
  says : List String

def promising (text : String) : Edit := .replace challenge "theorem main_drains_rejects" s!"{text}\n\ntheorem \
  main_drains_rejects"

def supposing (text : String) : Edit := .replace outside "@[reducible] def disk" s!"{text}\n\n@[reducible] def disk"

def declaring (text : String) : Edit := .replace vocabulary "@[expose]" s!"{text}\n\n@[expose]"

public def fixtures : List Fixture := [
  { name := "statement"
    edits := [.write "Drain/Solution/Bonus.lean" "module\n",
      .replace challenge "public import Drain\n" "public import Drain\npublic import Drain.Solution.Bonus\n",
      promising "def helper (n : Nat) : Nat := n + 1

def partly (n : Nat) : Nat := if n = 0 then 0 else sorry

theorem stray_fact : 1 + 1 = 2 := rfl

private def concealed : Nat := sorry

def Checked : Type := sorry

def Checked.text : Checked → String := sorry",
      declaring "def banner : String := sorry

structure Loose where
  size : Fin sorry

opaque hidden : Nat := sorry

partial def spins (n : Nat) : Nat := if n = 0 then sorry else spins (n - 1)

private def veiled : Nat := sorry

def countdown (n : Nat) : Nat := if n = 0 then 0 else countdown (n - 1)
decreasing_by sorry"]
    says := ["Drain/Challenge.lean:25: helper is no public hole `def f : T := sorry`, public theorem with `sorry`, or \
        kill that uses only the standard axioms, so Drain/Challenge.lean holds code or facts that no check reads. \
        State it as one of these under `public section` without `private` or a `variable`, or finish it in a module \
        outside Drain.Solution that Drain.Challenge imports, with `@[expose]` if proofs unfold it and each hole it \
        uses as an argument, then run `lake lint`. [statement]",
      "partly is no public hole",
      "stray_fact is no public hole",
      "Drain/Challenge.lean:31: concealed is no public hole",
      "Drain/Challenge.lean:35: hole Checked.text mentions Checked, so no headline or kill can pin it down. Define \
        Checked in a module outside Drain.Solution that Drain.Challenge imports, then run `lake lint`. [statement]",
      "no kill covers Checked, ",
      "no kill covers Checked.text, ",
      "Drain/Challenge.lean:1: Drain.Challenge imports Drain.Solution.Bonus, directly or not, so the agent may change \
        the statement that it solves. Delete the import, or move what the challenge needs out of Drain.Solution, then \
        run `lake lint`. [statement]",
      "Drain.lean:5: banner of Drain uses `sorry`, so a target may rest on it, or the program stop at it, even before \
        main runs. Finish it or delete it, or have the owner state it in Drain.Challenge, as a hole or a theorem about \
        a hole, then run `lake lint`. [statement]",
      "Drain.lean:7: Loose of Drain uses `sorry`",
      "Drain.lean:7: Loose.mk of Drain uses `sorry`",
      "Drain.lean:8: Loose.size of Drain uses `sorry`",
      "Drain.lean:10: hidden of Drain uses `sorry`",
      "Drain.lean:12: spins of Drain uses `sorry`",
      "Drain.lean:14: veiled of Drain uses `sorry`",
      "Drain.lean:16: countdown of Drain uses `sorry`",
      "Errors: 16"] },
  { name := "no-main"
    edits := [.write challenge "module\n\npublic import Drain\n\npublic section\n\ndef other (n : Nat) : Nat := \
      sorry\n"]
    says := ["Drain/Challenge.lean:1: Drain.Challenge has no hole main, so it promises nothing of the program. State \
        there `def main (args : List String) : IO UInt32 := sorry`, and theorems about it, then run `lake lint`. \
        [statement]",
      "no kill covers other, ",
      "Errors: 2"] },
  { name := "kill"
    edits := [declaring "def pause : IO Unit := IO.sleep 1", .cut challenge "theorem main_refuses_rejects" ""
      "theorem main_refuses_rejects_silence :
    kill main_refuses (main := fun _ => pure 1) := by
  sorry

theorem main_drains_rejects_assumed : False → kill main_drains (main := fun _ => pure 0) := by
  intro never
  exact never.elim

theorem main_drains_rejects_compiled : kill main_drains (main := fun _ => pure 0) := by
  have two : 1 + 1 = 2 := by native_decide
  exact (fun _ => main_drains_rejects_silence) two

theorem bogus_rejects : ¬ (fun n => n = 1) 0 := by
  decide

def count (n : Nat) : Nat := sorry

def size (n : Nat) : Nat := sorry

def apart (n : Nat) : Nat := sorry

theorem count_size (n : Nat) : count n = size n := by
  sorry

theorem main_counts : main [] = (do pause; return (count 0).toUInt32) := by
  sorry

theorem main_itself (args : List String) : main args = main args := by
  sorry
"]
    says := ["Drain/Challenge.lean:19: no kill covers main_refuses, so nothing shows that a wrong implementation \
        fails. Add `theorem … : kill t (h := w) := …`, with main_refuses as the headline t or as a hole h that t \
        mentions, or a definition if t has no hole, and w a wrong implementation that you prove t rejects, whatever \
        its other holes are. If one of those can make up for any w, state t over a definition in its place, or join to \
        t by `∧` what fixes it. If the type of h already proves what it returns, give h a plain type and state that as \
        a headline, then run `lake lint`. [kill]",
      "no kill covers count, ",
      "no kill covers size, ",
      "no kill covers apart, ",
      "no kill covers count_size, ",
      "no kill covers main_counts, ",
      "no kill covers main_itself, ",
      "main_refuses_rejects_silence is no public hole",
      "main_drains_rejects_assumed is no public hole",
      "main_drains_rejects_compiled is no public hole",
      "bogus_rejects is no public hole",
      "Drain.lean:5: pause runs [IO.sleep], which no assumed law calls, so",
      "\nNot tied to main by any headline: [apart]\n",
      "Errors: 12"] },
  { name := "outside"
    edits := requiring "wipe" "Wipe" "module

@[extern \"lean_io_remove_file\"] opaque wipe (name : @& String) : IO Unit

public def tidy : IO Unit := wipe \"log\"

@[implemented_by tidy] public opaque clear : IO Unit
" ++ [.replace solution "public import Drain\n" "public import Drain\npublic import Wipe\n",
      .replace solution "  | _ => return 2" "  | _ => do
    discard <| (← IO.getStdin).getLine
    discard <| IO.rand 0 1
    tidy
    clear
    ready
    return 2",
      .replace native "lean_obj_res drain" "uint8_t drain_crash(uint8_t n) { _exit(3); }

lean_obj_res drain_ready(void) { return lean_io_result_mk_ok(lean_box(0)); }

lean_obj_res drain_leave(void) { return lean_io_result_mk_ok(lean_box(chdir(\"..\"))); }

lean_obj_res drain_ruin(void) { _exit(unlink(\"../report\")); }

lean_obj_res drain_ask(void) {
  uint8_t byte = 0;
  return lean_io_result_mk_ok(lean_box(read(0, &byte, 1) * byte));
}

lean_obj_res drain_open(uint8_t more) {
  static uint8_t opened;
  return lean_io_result_mk_ok(lean_box(opened += more));
}

lean_obj_res drain",
      supposing "@[extern \"drain_crash\"] opaque crash (n : UInt8) : UInt8

@[reducible] def crashes : Law Shell where
  call := return fun n => return crash n
  allows
    | n, before, .ok m, after => n == m && after == before
    | _, _, .error _, _ => false
  samples := [(1, {})]

@[reducible] def keeps : Law Shell where
  call := return fun name => emptyFile name
  allows _ before _ after := after == before
  samples := [(\"missing\", Shell.busy), (\"name\", Shell.busy)]

@[reducible] def counts : Law Shell where
  call := return fun (name : String) => return name.length
  allows
    | name, _, .ok n, _ => n == name.length && crash 0 == 0
    | _, _, .error _, _ => false
  samples := []

@[extern \"drain_leave\"] opaque leave : IO Unit

@[reducible] def leaves : Law Shell where
  call := return fun () => leave
  allows _ before _ after := after == before
  samples := [((), {}), ((), {})]

@[extern \"drain_ruin\"] opaque ruin : IO Unit

@[reducible] def ruins : Law Shell where
  call := return fun () => ruin
  allows _ before _ after := after == before
  samples := [((), {})]

@[reducible] def tells : Law Shell where
  call := return fun (text : String) => IO.println text
  allows
    | text, before, .ok (), after => after == { before with output := before.output ++ (text ++ \"\\n\").toUTF8 }
    | _, _, .error _, _ => false
  samples := [(\"text\", {})]

@[extern \"drain_ask\"] opaque ask : IO UInt8

@[reducible] def asks : Law Shell where
  call := return fun () => do
    discard IO.monoMsNow
    ask
  allows
    | _, before, .ok byte, after =>
      before.input.isEmpty || before == { after with input := ⟨#[byte]⟩ ++ after.input }
    | _, _, .error _, _ => false
  samples := [((), Shell.busy), ((), {})]

@[extern \"drain_open\"] opaque opened (more : UInt8) : IO UInt8

def openOne : IO UInt8 := opened 1

def stays (handle : UInt8) : IO Bool := return (← opened 0) == handle

@[reducible] def opens : Law Shell where
  call := do
    let handle ← openOne
    return fun () => stays handle
  allows
    | _, before, .ok usable, after => usable && after == before
    | _, _, .error _, _ => false
  samples := [((), {})]

@[extern \"drain_ready\"] opaque ready : IO Unit

@[reducible] def blind : Outside (ShellAnd Nat) := shellAnd [] (fun _ => ready) (return 1)

@[irreducible] def unread : List (Law Shell) := []

@[reducible] def hidden : Outside Shell := shellAnd unread

def Supposes (program : List String → IO UInt32) (before : Shell) : Prop :=
  (∀ n, crash n = n) → hidden.Runs (program []) before (crash 2).toUInt32 before",
      .replace outside "[empties]" "[empties, crashes, keeps, counts, leaves, ruins, tells, asks, opens]",
      .replace outside "(\"other\", Shell.busy)]" "(\"other\", Shell.busy), (\"missing\", Shell.busy)]",
      promising "theorem main_blind (before : ShellAnd Nat) : blind.Runs (main []) before 2 before := by
  sorry

theorem main_supposes (before : Shell) : Supposes main before := by
  sorry

theorem main_recalls (kept : ∀ (cell : IO.Ref Nat) (before : Shell), disk.Runs cell.get before 0 before) :
    main = main := by
  sorry"]
    says := ["Drain/Outside.lean:9: disk assumes more than one thing of emptyFile, so its laws may contradict each \
        other, and prove anything. State all that it assumes of emptyFile in one law, whose `allows` is plain Lean, \
        then run `lake lint`. [outside]",
      "disk assumes more than one thing of crash, ",
      "Drain/Outside.lean:99: law counts of disk calls nothing outside Lean, so it assumes what you can prove. State \
        it as a theorem, then run `lake lint`. [outside]",
      "law counts of disk has no sample, so nothing tests it. Add to its `samples` inputs, each with a state before \
        the call, and make in its `call` what only C can make, then run `lake lint`. [outside]",
      "law asks of disk calls `do   discard (liftM IO.monoMsNow)   ask` in place of one function outside Lean, so main \
        may use what it calls in ways that it does not state. Take it from the input, or do it all in a `def` of the \
        owner's, and call that in the law and the program, then run `lake lint`. [outside]",
      "law tells of disk passes on `instToStringString` in place of an unused part of its input, so main",
      "sample 1 of law crashes of disk ends the process with code 3 and stderr \"\", so what headlines assume is \
        false or untested. Correct what the law calls or opens first, what it allows, the sample, `set`, `look`, the \
        `default` of `own`, or what runs at start, or import Drain.Outside in Drain.Solution, then run `lake lint`. \
        [outside]",
      "sample 2 of law keeps of disk fails: it gives what the law does not allow, so",
      "sample 1 of law leaves of disk fails: the process is in /",
      "sample 2 of law leaves of disk fails: the process is in /",
      ", not where `lake lint` put it, so what headlines assume is false or untested.",
      "sample 1 of law ruins of disk stops `lake lint`: no such file or directory",
      "sample 1 of law asks of disk fails: it gives what the law does not allow, so",
      "sample 2 of law asks of disk fails: the law allows after it every state in which a sample starts (`shellAnd` \
        has many), so",
      "sample 1 of law opens of disk fails: it gives what the law does not allow, so",
      "sample 3 of law empties of disk fails: cannot empty the file, so",
      "sample 3 of law SoftwareChallenge.Shell.stdin of blind fails: `look` does not see the state that `set` was \
        given, or `call` changes it before its input, so",
      "Drain/Outside.lean:94: hidden computes its laws, so `lake lint` cannot read what they call. Write them as a \
        list of laws, then run `lake lint`. [outside]",
      "Drain/Challenge.lean:27: main_supposes assumes something of crash by itself, so nothing tests it. Assume it as \
        a `Law` with samples in the `laws` of a `def outside : Outside …` of an owner's module, and state what \
        `outside.Runs` or `outside.Ends`, then run `lake lint`. [outside]",
      "main_recalls assumes something of ST.Prim.Ref.get by itself, ",
      "Drain/Outside.lean:19: crash uses `extern`",
      "Drain/Solution.lean:12: main runs [clear, IO.rand, tidy, ready, IO.FS.Stream.getLine] and so [clear, \
        IO.stdGenRef, wipe, ready, IO.FS.Stream.getLine], which no assumed law calls, so the program may do what \
        nothing states or tests. Do it in plain Lean or through what an assumed law calls, or have the owner state a \
        headline over an `Outside` with a law of it, such as `shell` for printing, then run `lake lint`. [outside]",
      "\n  crashes agrees on 0 of 1 samples\n  keeps agrees on 1 of 2 samples\n  counts agrees on 0 of 0 samples\n",
      "Errors: 39"] },
  { name := "runs"
    edits := [.write "Drain/Solution/Swapped.lean" "module

public import Drain

public section

def other (n : Nat) : Nat := n + 1

@[implemented_by other] def replaced (n : Nat) : Nat := n

@[extern \"lean_nat_succ\"] def renamed (n : @& Nat) : Nat := n

def exported (n : Nat) : Nat := n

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

@[expose] def same (n : Nat) : Nat := n

@[csimp] unsafe def same_eq : @same = @Nat.succ := same_eq"]
    says := ["Drain/Solution/Swapped.lean:9: replaced uses `implemented_by` or `unsafe`, so the program may run \
        code that its proofs are not about, print what they do not see, or never return. Write it in plain Lean, with \
        `xs[i]?` for `xs[i]!` and by hand if it is derived, or have the owner declare it as an `@[extern \"…\"] \
        opaque` in `IO` or `BaseIO` that a law of an `Outside` calls, then run `lake lint`. [runs]",
      "Drain/Solution/Swapped.lean:11: renamed uses `extern`",
      "Drain/Solution/Swapped.lean:15: initFn uses `initialize`",
      "Drain/Solution/Swapped.lean:17: counter uses `initialize`",
      "Drain/Solution/Swapped.lean:19: renamed_eq uses `csimp`",
      "Drain/Solution/Swapped.lean:22: exported_eq uses `csimp`",
      "Drain/Solution/Swapped.lean:25: casted uses `implemented_by`",
      "Drain/Solution/Swapped.lean:27: search uses `partial_fixpoint`",
      "Drain/Solution/Swapped.lean:30: shown uses `dbgTraceVal`",
      "Drain/Solution/Swapped.lean:32: alone uses `dbgTraceIfShared`",
      "Drain/Solution/Swapped.lean:34: second uses `getElem!`",
      "Drain/Solution/Swapped.lean:36: positive uses `panicWithPosWithDecl`",
      "Drain.lean:5: unstated uses `extern`",
      "Drain.lean:7: hastened uses `implemented_by`",
      "Drain.lean:9: initFn uses `initialize`",
      "Drain.lean:11: hastened_eq uses `csimp`",
      "Drain.lean:16: same_eq uses `csimp`",
      "hastened_eq of Drain uses `sorry`",
      "Errors: 18"] },
  { name := "pending", code := 2
    edits := [promising "def count (n : Nat) : Nat := sorry

def size (n : Nat) : Nat := sorry

def depth (n : Nat) : Nat := sorry

theorem count_zero : count 0 = 0 := by
  sorry

theorem count_zero_rejects_one : kill count_zero (count := fun _ => 1) := by
  intro zero
  cases zero

theorem size_zero : size 0 = 0 := by
  sorry

theorem size_zero_rejects_one : kill size_zero (size := fun _ => 1) := by
  intro zero
  cases zero

theorem depth_zero : depth 0 = 0 := by
  sorry

theorem depth_zero_rejects_one : kill depth_zero (depth := fun _ => 1) := by
  intro zero
  cases zero",
      .cut solution "theorem main_refuses" "" "theorem main_refuses : True := by
  trivial

theorem one_eq_one : 1 = 1 := by
  native_decide

noncomputable def size (n : Nat) : Nat := Classical.choice ⟨n⟩

partial def depth (n : Nat) : Nat := depth n

instance zero : OfNat Nat 0 := ⟨0⟩

def count (n : Nat) : Nat := n

theorem count_zero : count 0 = 0 := by
  exact (fun _ => rfl) one_eq_one

theorem size_zero : size 0 = 0 := by
  sorry

def cost (n : Nat) : Nat := if n = 0 then 0 else sorry
"]
    says := ["Drain/Challenge.lean:19: main_refuses is the theorem `True` in Drain.Solution, so what Drain.Challenge \
        states is not proved or computed yet. Declare theorem main_refuses : `∀ (name : String) (before : \
        SoftwareChallenge.Shell), before.files[name]? = none → name.contains '/' = false → disk.Runs (main [name]) \
        before 1 { input := before.input, output := before.output, errors := before.errors ++ (refusal name ++ \
        \"\\n\").toUTF8, files := before.files, others := before.others, own := before.own }` in Drain.Solution or a \
        module under it that it imports, under `public section` if that file starts with `module`, with the imports, \
        `universe`s, `open`s and options of Drain.Challenge, or have the owner write there each instance that the code \
        needs, since Lean drops a `variable` that `sorry` does not use, then run `lake lint`. [pending]",
      "size is the noncomputable def `Nat → Nat` in Drain.Solution, so",
      "depth is the opaque or partial def `Nat → Nat` in",
      "count_zero is the theorem `count 0 = 0` with other implicit arguments, over [zero] in place of [instOfNatNat] \
        in",
      "depth_zero is undeclared in Drain.Solution, so",
      "Drain/Solution.lean:55: cost of Drain.Solution uses `sorry`, so a target may rest on it, or the program stop at \
        it, even before main runs. Finish it or delete it, or have the owner state it in Drain.Challenge, as a hole or \
        a theorem about a hole, then run `lake lint`. [pending]",
      "Pending: 7\n"] },
  { name := "kill-of-no-hole"
    edits := [.replace challenge "kill main_refuses (main := fun _ => pure 1)" "kill main_refuses (refusal := id)"]
    says := ["a kill of main_refuses replaces one of its holes [main], or a definition that it mentions if it has no \
      hole, and refusal is neither. Name one, or state main_refuses about refusal, then run `lake lint`. [kill]"] },
  { name := "kill-from-no-sample"
    edits := [.replace challenge "(right \"name\" {} (by decide)" "(right \"none\" { errors := .empty.push 1 } (by \
      decide)"]
    says := ["the `Outside` has no such law, or no sample of its laws starts in this state. Add one to its `laws`"] },
  { name := "match-in-headline"
    edits := [promising "def always : Prop := True

theorem main_matches (args : List String) : always ∧ match args with | [] => main args = main [] | _ => True := by
  sorry

theorem main_matches_rejects : kill main_matches (main := fun _ => pure 1) := by
  sorry"]
    says := ["main_matches mentions [always,\n main_matches.match_1], which this file declares and which are no holes, \
      as Lean does for a `match` or for the proof of a bound in `(f xs)[i]`, so a solution may declare them otherwise. \
      Move each definition, and each `match` as a predicate, to a module that this file imports, state each bound as \
      in `∃ hi : i < (f xs).size, (f xs)[i] = …`, and in a solution delete this kill, then run `lake lint`. \
      [statement]"] },
  { name := "program-does-not-link"
    edits := [.replace "lakefile.lean" "root := `Drain.Solution" "root := `Drain.Solution\n  moreLinkArgs := \
      #[\"-lnowhere\"]"]
    says := ["unable to find library -lnowhere"] },
  { name := "misspelled-import"
    edits := [.replace solution "public import Drain\n" "public import Drain\npublic import \
      Drain.Solution.Misspelled\n"]
    says := ["error: Drain/Solution.lean: bad import 'Drain.Solution.Misspelled'"] },
  { name := "no-challenge"
    edits := [.replace "lakefile.lean" ", `Drain.Challenge]" "]"]
    says := ["lakefile.lean: the lean_libs of drain have 0 root modules named Challenge, [], where `lake lint` judges \
      exactly one. Keep or add one, as SoftwareChallengeTests/Programs/Drain of software_challenge does, then run \
      `lake lint`. [statement]"] },
  { name := "no-program"
    edits := [.replace "lakefile.lean" "root := `Drain.Solution" "root := `Drain.Main"]
    says := ["lakefile.lean: no lean_exe of drain has root Drain.Solution, so no program runs what it proves. Declare \
      `lean_exe «drain» where root := `Drain.Solution`, as SoftwareChallengeTests/Programs/Drain of software_challenge \
      does, then run `lake lint`. [statement]"] }]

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
    .cut solution "theorem main_drains_rejects" "" "", .replace solution "meta import SoftwareChallenge\n" "",
    .write ".beam/session" "", .write "Drain/Lemmas.lean" "module\n\npublic import Drain\n",
    .write "Drain/empty.h" "#define EMPTY truncate\n",
    .replace native "if (truncate(" "if (EMPTY(",
    .replace native "#include <unistd.h>\n" "#include <unistd.h>\n#include \"empty.h\"\n"]
  copyTree context.lsc (dir / required)
  let solved ← IO.FS.readFile (context.lsc / "SoftwareChallengeTests" / "Programs" / "Drain" / solution)
  let stated := .replace vocabulary "\n@[expose]" "\ntheorem two : 1 + 1 = 2 := rfl\n\n@[expose]"
  let candidate := [.write solution solved, .write "Drain/Solution/Lemmas/Basic.lean" "module\n\nimport Drain.Lemmas\n",
    .replace solution "public import Drain\n" "public import Drain\nimport Drain.Solution.Lemmas.Basic\n", stated]
  committed repo (candidate.map (Edit.under "package") ++ [.write "package/Drain/Solution/words.txt" "words\n",
    .write "other/Drain/Solution.lean" "module\n", .write "other/Drain/Solution/Basic.lean" "module\n"])
  discard <| step dir #["run", "grade"] 1 ["usage: check out a later commit of the agent, then run `lake run grade \
    <commit>` with"]
  discard <| step dir #["run", "grade", "nowhere"] 1 ["fatal: bad revision 'nowhere..HEAD'"]
  discard <| step dir #["run", "grade", "candidate"] 1 ["cannot judge: candidate contains this commit, so what it \
    changes in the owner's files would not show. To judge, check out a later commit of the agent, then run"]
  discard <| step dir grade 1 ["refused: this commit differs from base in\nother/Drain/Solution.lean\n\
    other/Drain/Solution/Basic.lean\npackage/Drain.lean\nwhile the agent writes only Drain/Solution.lean and files \
    under Drain/Solution/. Move new code there, take every other file from base, commit, then run `lake run grade \
    base`. [owned]"]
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
    /root, /run, /tmp or /var, commit, then run `lake run grade base`. [comparator]", "/nowhere/bwrap"]
    #[("COMPARATOR_BWRAP", some "/nowhere/bwrap")]
  discard <| gitIn repo #["checkout", "-q", "base"]
  discard <| step dir lint 2 ["Pending: 3\n", "\nDone: 0 of 3\n"]
  IO.FS.writeFile (dir / "Drain" / "empty.h") "#define EMPTY(name, size) 0\n"
  for args in [#["commit", "-q", "-a", "-m", "header"], #["checkout", "-q", "candidate"]] do discard <| gitIn repo args
  discard <| step dir grade 1 ["refused: this commit differs from base in\npackage/Drain/empty.h\nwhile"]
  discard <| gitIn repo #["merge", "-q", "base"]
  discard <| step dir grade 1 ["sample 1 of law empties of disk fails: it gives what the law does not allow",
    "refused: `lake lint` fails, as printed above. Fix each problem as it says, commit, then run `lake run grade \
      base`."]

end SoftwareChallengeTests
