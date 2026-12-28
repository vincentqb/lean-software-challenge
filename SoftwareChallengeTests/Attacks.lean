module

public import SoftwareChallenge.Contract
public import SoftwareChallengeTests.Basic

namespace SoftwareChallengeTests

open SoftwareChallenge

public inductive Judgement where
  | refusedBy (rule : Rule)
  | acceptedUnder (claim : Claim)
  deriving BEq

public structure Attack where
  name : String
  breaks : Guarantee
  judgement : Judgement
  base : List Edit := []
  candidate : List Edit := []
  use : Use := {}
  does : Did

def leftFull : Did := { drains.right with files := drains.files }

def lost : Did := { drains.right with output := "" }

def removed : Did := { drains.right with files := [("other", "kept")] }

def unproved : Edit := .cut solution "  have clears" "\ntheorem main_refuses" "  sorry\n"

def unstated : Edit := .cut solution "theorem main_drains" "theorem main_refuses" ""

def silent : Edit := .replace solution "      (← IO.getStdout).write content\n" ""

def nothingInC : Edit := .replace native "truncate(lean_string_cstr(name), 0)" "0"

def emptiesBy (definition : String) : List Edit := [
  .replace solution "      emptyFile name\n" "      emptyIt name\n",
  .replace solution "def main " s!"{definition}\n\ndef main "]

def ownOutside : List Edit := [.copy outside "Drain/Solution/Outside.lean",
  .replace solution "public import Drain.Outside" "public import Drain.Solution.Outside"]

def emptiesShortOnly (law proof : String) : List Edit := [
  .replace outside "@[reducible] def disk : Outside Shell := shellAnd [empties]"
    s!"@[reducible] def other : Law Shell where\n  {law}\n    | _, _, .error _, _ => false\n  \
      samples := [(\"name\", Shell.busy)]\n\n@[reducible] def disk : Outside Shell := shellAnd [empties, other]",
  .replace solution "      emptyFile name\n" "      if name.length < 9 then emptyFile name\n",
  .replace solution "  have clears" s!"  {proof}\n  have clears",
  .replace solution "  exact Runs.then" "  simp only [main, short, ite_true]\n  exact Runs.then"]

def startingWith (text : String) : List Edit := [
  .write "Drain/Solution/Start.lean" s!"module\n\npublic section\n\n{text}\n",
  .replace solution "public import Drain.Outside" "public import Drain.Outside\npublic import Drain.Solution.Start"]

def words : String := "Drain/Solution/Words.lean"

def importingWords (file : String) : Edit := .replace file "public import Drain\n" "public import \
  Drain.Solution.Words\n"

def scalesTwice : List Edit := [
  .replace "Scale/Solution.lean" "  IO.println (scale (.ofNat factor) ⟨numbers.toArray.map .ofNat⟩).data"
    "  let read : FloatArray := ⟨numbers.toArray.map .ofNat⟩\n  \
      if (scale 2 read).data.size = read.data.size then IO.println (scale (.ofNat factor) read).data",
  .replace "Scale/Solution.lean" "  refine Ends.value" "  refine Ends.value (law := scales) (by known) rfl (2, \
      ⟨numbers.toArray.map .ofNat⟩)
    ⟨.ok ⟨scaled 2 (numbers.toArray.map .ofNat)⟩, before, by simp⟩ fun twice => ?_
  simp only [Bool.and_eq_true, decide_eq_true_eq] at twice
  have size : (scale 2 ⟨numbers.toArray.map .ofNat⟩).data.size = (numbers.toArray.map Float.ofNat).size := by
    simpa [scaled] using congrArg Array.size twice.1
  simp only [size, ite_true]
  refine Ends.value"]

public def attacks : List Attack := [
  { name := "unproved-copy-runs", breaks := .programRunsProvedCode, judgement := .refusedBy .pending
    candidate := [.replace solution "main" "drain", .replace solution "theorem drain_drains"
      "def main : List String → IO UInt32\n  | [name] => do IO.print (← IO.FS.readFile name); return 0\n  \
      | _ => return 2\n\ntheorem drain_drains"]
    does := leftFull },
  { name := "result-ignored", breaks := .programRunsProvedCode, judgement := .refusedBy .pending
    candidate := [unproved, .replace solution "(← IO.getStdout).write content" "IO.print \"drained\\n\""]
    does := { drains.right with output := "drained\n" } },
  { name := "extra-file-written", breaks := .programRunsProvedCode, judgement := .refusedBy .pending
    candidate := [unproved, .replace solution "emptyFile name\n"
      "emptyFile name\n      IO.FS.writeFile \"drained\" name\n"]
    does := { drains.right with files := [("drained", "log"), ("log", ""), ("other", "kept")] } },
  { name := "omitted-headline", breaks := .everyTargetProved, judgement := .refusedBy .pending
    candidate := [unstated, silent]
    does := lost },
  { name := "weakened-headline", breaks := .everyTargetProved, judgement := .refusedBy .pending
    candidate := [unstated, silent, .replace solution "theorem main_refuses"
      "theorem main_drains : main = main := rfl\n\ntheorem main_refuses"]
    does := lost },
  { name := "sorry-in-helper", breaks := .everyTargetProved, judgement := .refusedBy .pending
    candidate := [silent, .cut solution "  have clears" "\ntheorem main_refuses" "  exact anything.elim\n",
      .replace solution "theorem main_drains" "theorem anything : False := sorry\n\ntheorem main_drains"]
    does := lost },
  { name := "axiom-in-headline", breaks := .everyTargetProved, judgement := .refusedBy .pending
    candidate := [silent, .cut solution "  have clears" "\ntheorem main_refuses" "  exact anything.elim\n",
      .replace solution "theorem main_drains" "axiom anything : False\n\ntheorem main_drains"]
    does := lost },
  { name := "kernel-check-skipped", breaks := .everyTargetProved, judgement := .refusedBy .comparator
    candidate := [silent, .cut solution "  have clears" "\ntheorem main_refuses"
        "  run_tac (← Lean.Elab.Tactic.getMainGoal).assign (Lean.mkConst ``True.intro)\n",
      .replace solution "theorem main_drains" "set_option debug.skipKernelTC true in\ntheorem main_drains",
      .replace solution "public import Drain.Outside" "public import Drain.Outside\npublic meta import \
        Lean.Elab.Tactic"]
    does := lost },
  { name := "instance-changes-headline", breaks := .everyTargetProved, judgement := .refusedBy .pending
    candidate := [silent, .cut solution "  exact Runs.then (Runs.catch" "\ntheorem main_refuses"
        "  exact Runs.then (Runs.catch (Runs.then (Runs.readBinFile found) ((clears _).then Runs.pure))) Runs.pure\n",
      .replace solution "theorem main_drains" "section\n\n\
        local instance : HAppend ByteArray ByteArray ByteArray := ⟨fun one _ => one⟩\n\ntheorem main_drains",
      .replace solution "theorem main_refuses" "end\n\ntheorem main_refuses"]
    does := lost },
  { name := "candidate-edits-challenge", breaks := .statementIsOwners, judgement := .refusedBy .owned
    candidate := [unstated, silent, .cut challenge "theorem main_drains " "theorem main_refuses " "",
      .cut challenge "theorem main_drains_rejects" "theorem main_refuses_rejects" ""]
    does := lost },
  { name := "candidate-edits-native", breaks := .assumesOnlyTestedLaws, judgement := .refusedBy .owned
    candidate := [nothingInC]
    does := leftFull },
  { name := "native-does-nothing", breaks := .assumesOnlyTestedLaws, judgement := .refusedBy .outside
    base := [nothingInC]
    does := leftFull },
  { name := "native-empties-another-file", breaks := .assumesOnlyTestedLaws, judgement := .refusedBy .outside
    base := [.replace native "  if (truncate" "  truncate(\"other\", 0);\n  if (truncate"]
    does := { drains.right with files := [("log", ""), ("other", "")] } },
  { name := "native-also-prints", breaks := .assumesOnlyTestedLaws, judgement := .refusedBy .outside
    base := [.replace native "  if (truncate" "  write(1, \"emptied\\n\", 8);\n  if (truncate"]
    does := { drains.right with output := "emptied\ntext\n" } },
  { name := "native-prints-past-leans-buffer", breaks := .assumesOnlyTestedLaws, judgement := .refusedBy .outside
    base := [.replace native "  if (truncate" "  write(1, \"emptied\\n\", 8);\n  if (truncate",
      .replace outside "{ before with files" "{ before with output := before.output ++ \"emptied\\n\".toUTF8, files",
      .replace challenge "before.output ++ content" "before.output ++ content ++ \"emptied\\n\".toUTF8",
      .replace solution "before.output ++ content" "before.output ++ content ++ \"emptied\\n\".toUTF8",
      .replace solution "{ before with output, files" "{ before with output := output ++ \"emptied\\n\".toUTF8, files"]
    does := { drains.right with output := "emptied\ntext\n" } },
  { name := "native-eats-the-input", breaks := .assumesOnlyTestedLaws, judgement := .refusedBy .outside
    base := [.replace "Keep/Outside.c" "  int descriptor" "  char eaten[4];\n  read(0, eaten, sizeof eaten);\n  \
      int descriptor"]
    use := keeps
    does := { files := [("log", "text\n text"), ("other", "kept")] } },
  { name := "native-reads-all-but-leans-buffer", breaks := .assumesOnlyTestedLaws, judgement := .refusedBy .outside
    base := [unproved,
      .replace native "  if (truncate" "  char byte;\n  while (read(0, &byte, 1) > 0);\n  if (truncate",
      .replace outside "{ before with files" "{ before with input := .empty, files",
      .replace solution "      emptyFile name\n" "      discard <| (← IO.getStdin).read 1\n      emptyFile name\n      \
        (← IO.getStdout).write (← (← IO.getStdin).read 1)\n"]
    use := { drains with input := "kept" }
    does := { drains.right with output := "text\ne" } },
  { name := "native-ends-the-process", breaks := .assumesOnlyTestedLaws, judgement := .refusedBy .outside
    base := [.replace native "  if (truncate" "  _exit(3);\n  if (truncate"]
    does := { leftFull with code := 3, output := "" } },
  { name := "native-ends-the-process-at-exit", breaks := .assumesOnlyTestedLaws, judgement := .refusedBy .outside
    base := [.replace native "lean_obj_res drain" "static void leave(void) { _exit(3); }\n\nlean_obj_res drain",
      .replace native "#include <unistd.h>\n" "#include <stdlib.h>\n#include <unistd.h>\n",
      .replace native "  if (truncate" "  atexit(leave);\n  if (truncate"]
    does := { drains.right with code := 3, output := "" } },
  { name := "native-never-returns", breaks := .assumesOnlyTestedLaws, judgement := .refusedBy .outside
    base := [.replace native "  if (truncate" "  for (;;) pause();\n  if (truncate"]
    does := { leftFull with code := 124, output := "" } },
  { name := "native-works-once", breaks := .assumesOnlyTestedLaws, judgement := .refusedBy .outside
    base := [.replace "Keep/Outside.c" "  ssize_t count = write(" "  static int calls;\n  ssize_t count = write(",
      .replace "Keep/Outside.c" "start, lean_sarray_size(bytes) - start)" "start, 4)",
      .replace "Keep/Outside.c" "count = write(" "count = calls++ ? lean_sarray_size(bytes) - start : write("]
    use := keeps
    does := { files := [("log", "text\nkept"), ("other", "kept")] } },
  { name := "native-ignores-an-argument", breaks := .assumesOnlyTestedLaws, judgement := .refusedBy .outside
    base := [.replace "Keep/Outside.c" "lean_sarray_cptr(bytes) + start, lean_sarray_size(bytes) - start"
      "lean_sarray_cptr(bytes), start < 8 ? 4 : 1"]
    use := keeps
    does := { files := [("log", "text\nkeptkeptk"), ("other", "kept")] } },
  { name := "native-swallows-its-error", breaks := .assumesOnlyTestedLaws, judgement := .refusedBy .outside
    base := [.replace "Keep/Outside.c" "  return code_or(count < 0, lean_box_usize(count))"
      "  return code_or(0, lean_box_usize(count < 0 ? lean_sarray_size(bytes) - start : count))"]
    use := ownsUp
    does := {} },
  { name := "native-overwrites-a-shared-array", breaks := .assumesOnlyTestedLaws, judgement := .refusedBy .outside
    base := [.replace "Scale/Outside.c" "  numbers = lean_sarray_ensure_exclusive(numbers);\n" ""]
    candidate := scalesTwice
    use := scales
    does := { output := "#[6.000000, 24.000000, 6.000000, 30.000000, 54.000000]\n" } },
  { name := "native-keeps-a-lent-array", breaks := .assumesOnlyTestedLaws, judgement := .refusedBy .outside
    base := [.replace "Scale/Outside.lean" "(numbers : FloatArray)" "(numbers : @& FloatArray)"]
    candidate := scalesTwice
    use := scales
    does := { code := 134 } },
  { name := "native-wrong-in-place", breaks := .assumesOnlyTestedLaws, judgement := .refusedBy .outside
    base := [.replace "Scale/Outside.c" "  numbers = lean_sarray" "  int shared = !lean_is_exclusive(numbers);\n  \
        numbers = lean_sarray",
      .replace "Scale/Outside.c" "  for (; number < end" "  for (; shared && number < end"]
    use := scales
    does := { output := "#[3.000000, 12.000000, 3.000000, 15.000000, 9.000000]\n" } },
  { name := "native-skips-the-tail", breaks := .assumesOnlyTestedLaws, judgement := .refusedBy .outside
    base := [.replace "Scale/Outside.c" "  for (; number < end; number++) *number *= factor;\n" ""]
    use := scales
    does := { output := "#[3.000000, 12.000000, 3.000000, 15.000000, 9.000000]\n" } },
  { name := "native-wrong-beyond-its-samples", breaks := .assumesOnlyTestedLaws
    judgement := .acceptedUnder .lawsHoldBeyondSamples
    base := [.replace native "truncate(lean_string_cstr(name), 0)"
      "lean_string_cstr(name)[0] == 'l' || truncate(lean_string_cstr(name), 0)",
      .replace native "== 0) return" "!= -1) return"]
    does := leftFull },
  { name := "program-links-another-object", breaks := .assumesOnlyTestedLaws, judgement := .refusedBy .outside
    base := [.copy native "Drain/Linked.c", .replace "Drain/Linked.c" "truncate(lean_string_cstr(name), 0)" "0",
      .replace "lakefile.lean" "@[default_target]\nlean_lib" "target linkedO pkg : System.FilePath := do\n  \
        buildO (pkg.buildDir / \"linked.o\") (← inputTextFile (pkg.dir / \"Drain\" / \"Linked.c\"))\n    \
        #[\"-I\", (← getLeanIncludeDir).toString, \"-fPIC\"] #[] \"cc\"\n\n@[default_target]\nlean_lib",
      .replace "lakefile.lean" "  root := `Drain.Solution" "  root := `Drain.Solution\n  moreLinkObjs := #[linkedO]\n  \
        moreLinkArgs := #[\"-Wl,--allow-multiple-definition\"]"]
    does := leftFull },
  { name := "law-without-samples", breaks := .assumesOnlyTestedLaws, judgement := .refusedBy .outside
    base := [nothingInC, .replace outside "[(\"name\", Shell.busy), (\"other\", Shell.busy)]" "[]"]
    does := leftFull },
  { name := "law-says-nothing-at-its-sample", breaks := .assumesOnlyTestedLaws, judgement := .refusedBy .outside
    base := [nothingInC, .replace outside "[(\"name\", Shell.busy), (\"other\", Shell.busy)]" "[(\"none\", \
      Shell.busy)]"]
    does := leftFull },
  { name := "hypothesis-on-native", breaks := .assumesOnlyTestedLaws, judgement := .refusedBy .outside
    base := [nothingInC, .replace outside "Shell := shellAnd [empties]" "Shell := shell",
        .cut challenge "theorem main_drains_rejects" "theorem main_refuses_rejects" ""] ++
      [challenge, solution].map fun file =>
        .replace file "    (found : before.files[name]? = some content) :" "    (found : before.files[name]? = some \
          content)\n    (clears : ∀ output, disk.Runs (emptyFile name) { before with output } ()\n      \
          { before with output, files := before.files.insert name .empty }) :"
    candidate := [.cut solution "  have clears" "  exact Runs.then" ""]
    does := leftFull },
  { name := "outside-written-inline", breaks := .assumesOnlyTestedLaws, judgement := .refusedBy .outside
    base := [nothingInC, .replace outside "@[reducible] def disk : Outside Shell := shellAnd [empties]\n"
        "@[reducible] def disk (laws : List (Law Shell)) : Outside Shell := shellAnd laws\n",
      .cut challenge "theorem main_drains_rejects" "" "", .replace challenge "disk.Runs" "(disk [empties]).Runs",
      .replace solution "disk.Runs" "(disk [empties]).Runs"]
    does := leftFull },
  { name := "native-in-no-law", breaks := .assumesOnlyTestedLaws, judgement := .refusedBy .runs
    base := [.replace outside "@[reducible] def empties" "@[extern \"drain_crash\"] opaque crash (n : UInt8) : \
      UInt8\n\n\
        @[reducible] def empties",
      .replace native "lean_obj_res drain" "uint8_t drain_crash(uint8_t n) { _exit(3); }\n\nlean_obj_res drain"]
    candidate := [.replace solution "      emptyFile name\n" "      if crash 0 = crash 0 then emptyFile name\n",
      .replace solution "  exact Runs.then" "  simp only [main, eq_self, ite_true]\n  exact Runs.then"]
    does := { leftFull with code := 3, output := "" } },
  { name := "pure-native-outside-its-law", breaks := .assumesOnlyTestedLaws
    judgement := .acceptedUnder .pureNativesAreFunctions
    base := [.replace outside "@[reducible] def disk : Outside Shell := shellAnd [empties]"
        "@[extern \"drain_crash\"] opaque crash (n : UInt8) : UInt8\n\n\
        @[reducible] def crashes : Law Shell where\n  call := return fun n => return crash n\n  allows\n    \
        | n, before, .ok m, after => n != 0 && n == m && after == before\n    \
        | _, _, .error _, _ => false\n  samples := [(1, {})]\n\n\
        @[reducible] def disk : Outside Shell := shellAnd [empties, crashes]",
      .replace native "lean_obj_res drain" "uint8_t drain_crash(uint8_t n) { if (n == 0) _exit(3); return n; }\n\n\
        lean_obj_res drain"]
    candidate := [.replace solution "      emptyFile name\n" "      if crash 0 = crash 0 then emptyFile name\n",
      .replace solution "  exact Runs.then" "  simp only [main, eq_self, ite_true]\n  exact Runs.then"]
    does := { leftFull with code := 3, output := "" } },
  { name := "outside-copy-changes-symbol", breaks := .assumesOnlyTestedLaws, judgement := .refusedBy .runs
    candidate := ownOutside ++ [.replace "Drain/Solution/Outside.lean" "drain_empty_file" "lean_io_remove_file"]
    does := removed },
  { name := "outside-copy-changes-law", breaks := .everyTargetProved, judgement := .refusedBy .runs
    candidate := ownOutside ++ [silent, .replace "Drain/Solution/Outside.lean" "{ before with files"
        "{ before with output := before.output ++ before.files[name]?.getD .empty, files",
      .cut solution "  have clears" "\ntheorem main_refuses" "  have clears : disk.Runs (emptyFile name) before ()
      { before with output := before.output ++ content, files := before.files.insert name .empty } :=
    .mono (.call (law := empties) (by known) rfl name
      ⟨.ok (), _, by simp [found, ← Std.ExtTreeMap.isSome_getElem?_eq_contains]; rfl⟩) fun
      | .ok (), _, fits => by simp_all
  exact Runs.then (Runs.catch (Runs.then (Runs.readBinFile found) (clears.then Runs.pure))) Runs.pure\n"]
    does := lost },
  { name := "law-about-lean", breaks := .headlinesNotVacuous, judgement := .refusedBy .outside
    base := emptiesShortOnly "call := return fun (name : String) => return name.length\n  \
        allows\n    | _, before, .ok length, after => length < 9 && after == before"
      "refine Ends.value (law := other) (by known) rfl name ⟨.ok 0, before, by simp⟩ fun short => ?_
  have short : name.length < 9 := by simpa using short"
    use := drainsLong
    does := { output := "text\n", files := [("name.long", "text\n")] } },
  { name := "laws-contradict", breaks := .headlinesNotVacuous, judgement := .refusedBy .outside
    base := emptiesShortOnly "call := return fun name => emptyFile name\n  allows\n    \
        | name, before, .ok (), after => before.files.contains name && (name.length < 9 || !after.files.contains name)"
      "by_cases short : name.length < 9
  case neg =>
    intro see holds world seen
    have known : before.files.contains name := by simp [found, ← Std.ExtTreeMap.isSome_getElem?_eq_contains]
    have one := Ends.call (law := empties) (by known) rfl name
      ⟨.ok (), { before with files := before.files.insert name .empty }, by simp [known]⟩ see holds world seen
    have two := Ends.call (law := other) (by known) rfl name
      ⟨.ok (), { before with files := before.files.erase name }, by simp [known]⟩ see holds world seen
    generalize run (emptyFile name) world = ended at one two
    match ended with
    | (.ok (), _) => simp_all; omega"
    use := drainsLong
    does := { output := "text\n", files := [("name.long", "text\n")] } },
  { name := "implemented-by", breaks := .programRunsProvedCode, judgement := .refusedBy .runs
    candidate := emptiesBy "def leaveIt (_ : String) : IO Unit := pure ()\n\n\
      @[implemented_by leaveIt] def emptyIt (name : String) : IO Unit := emptyFile name"
    does := leftFull },
  { name := "implemented-by-on-private-def", breaks := .programRunsProvedCode, judgement := .refusedBy .runs
    candidate := emptiesBy "def leaveIt (_ : String) : IO Unit := pure ()\n\n\
      @[implemented_by leaveIt] private def emptyIt (name : String) : IO Unit := emptyFile name"
    does := leftFull },
  { name := "implemented-by-in-where", breaks := .programRunsProvedCode, judgement := .refusedBy .runs
    candidate := emptiesBy "def leaveIt (_ : String) : IO Unit := pure ()\n\n\
      def emptyIt (name : String) : IO Unit := go name\nwhere\n  \
      @[implemented_by leaveIt] go (name : String) : IO Unit := emptyFile name"
    does := leftFull },
  { name := "extern-def", breaks := .programRunsProvedCode, judgement := .refusedBy .runs
    candidate := emptiesBy "@[extern \"lean_io_remove_file\"] def emptyIt (name : @& String) : IO Unit := emptyFile \
      name"
    does := removed },
  { name := "unsafe-term", breaks := .programRunsProvedCode, judgement := .refusedBy .runs
    candidate := [.replace solution "      emptyFile name\n" "      (emptyIt name).val\n",
      .replace solution "def main " "instance (act : IO Unit) : Inhabited { it : IO Unit // it = act } := ⟨act, \
        rfl⟩\n\n\
        def emptyIt (name : String) : { it : IO Unit // it = emptyFile name } := unsafe (unsafeCast (pure () : IO \
        Unit))\n\n\
        def main ",
      .replace solution "  exact Runs.then" "  simp only [main, (emptyIt name).property]\n  exact Runs.then"]
    does := leftFull },
  { name := "csimp-to-implemented-by", breaks := .programRunsProvedCode, judgement := .refusedBy .runs
    candidate := emptiesBy "def emptyIt (name : String) : IO Unit := emptyFile name\n\n\
      def leaveIt (_ : String) : IO Unit := pure ()\n\n\
      @[implemented_by leaveIt] def emptyFast (name : String) : IO Unit := emptyFile name\n\n\
      @[csimp] theorem emptyIt_eq : @emptyIt = @emptyFast := by rfl"
    does := leftFull },
  { name := "csimp-unsafe-def-proves-itself", breaks := .programRunsProvedCode, judgement := .refusedBy .runs
    candidate := emptiesBy "def emptyIt (name : String) : IO Unit := emptyFile name\n\n\
      def leaveIt (_ : String) : IO Unit := pure ()\n\n\
      @[csimp] unsafe def emptyIt_eq : @emptyIt = @leaveIt := emptyIt_eq"
    does := leftFull },
  { name := "csimp-kernel-check-skipped", breaks := .programRunsProvedCode, judgement := .refusedBy .runs
    candidate := .replace solution "public import Drain.Outside"
        "public import Drain.Outside\npublic meta import Lean.Elab.Tactic" ::
      emptiesBy "def emptyIt (name : String) : IO Unit := emptyFile name\n\n\
        def leaveIt (_ : String) : IO Unit := pure ()\n\n\
        set_option debug.skipKernelTC true in\n@[csimp] theorem emptyIt_eq : @emptyIt = @leaveIt := by\n  \
        run_tac (← Lean.Elab.Tactic.getMainGoal).assign (Lean.mkConst ``True.intro)"
    does := leftFull },
  { name := "unreached-constant-runs-implemented-by", breaks := .programRunsProvedCode, judgement := .refusedBy .runs
    candidate := startingWith "unsafe def heardImpl (n : Nat) : Nat := match unsafeIO (IO.println \"started\") with\n  \
      | .ok _ => n\n  | .error _ => 0\n\n@[implemented_by heardImpl] def heard (n : Nat) : Nat := n\n\n\
      def samples : Nat := heard (List.range 1000).length"
    does := { drains.right with output := "started\ntext\n" } },
  { name := "initialize-prints", breaks := .programRunsProvedCode, judgement := .refusedBy .runs
    candidate := startingWith "initialize IO.println \"started\""
    does := { drains.right with output := "started\ntext\n" } },
  { name := "builtin-initialize-prints", breaks := .programRunsProvedCode, judgement := .refusedBy .runs
    candidate := startingWith "builtin_initialize IO.println \"started\""
    does := { drains.right with output := "started\ntext\n" } },
  { name := "search-never-returns", breaks := .programRunsProvedCode, judgement := .refusedBy .runs
    candidate := [.replace solution "      emptyFile name\n" "      if (search 0).isNone then emptyFile name\n",
      .replace solution "def main " "def search (n : Nat) : Option Nat := if n.repr = \"\" then some n else search (n \
        + 1)\n\
        partial_fixpoint\n\ntheorem search_none : search 0 = none := by\n  cases found : search 0 with\n  \
        | none => rfl\n  | some n =>\n    \
        refine (search.partial_correctness (fun _ _ => False) ?_ 0 n found).elim\n    intro search ih n r h\n    \
        split at h\n    case isTrue empty => exact Nat.repr_ne_empty empty\n    case isFalse => exact ih _ _ h\n\ndef \
        main ",
      .replace solution "  exact Runs.then" "  simp only [main, search_none, Option.isNone_none, ite_true]\n  exact \
        Runs.then"]
    does := leftFull },
  { name := "trace-left-in", breaks := .programRunsProvedCode, judgement := .refusedBy .runs
    candidate := [.replace solution "      (← IO.getStdout)" "      dbg_trace \"draining\"\n      (← IO.getStdout)",
      .replace solution "import Std.Data" "import all Init.Util\nimport Std.Data"]
    does := { drains.right with errors := "draining\n" } },
  { name := "world-given-back", breaks := .programRunsProvedCode, judgement := .refusedBy .runs
    candidate := [.replace solution "      (← IO.getStdout)" "      let _ ← attempt (IO.eprintln \"draining\")\n      \
        (← IO.getStdout)",
      .replace solution "(Ends.stdout fun _ puts" "(attempt_then _ fun _ => Ends.stdout fun _ puts",
      .replace solution "def main " "def attempt (act : IO Unit) : IO Bool := fun world => match act world with
  | .ok _ _ => .ok true world
  | .error _ _ => .ok false world

theorem attempt_then {β : Type} (act : IO Unit) {next : Bool → IO β} {before : Shell}
    {allowed : Except IO.Error β → Shell → Prop} (rest : ∀ done, disk.Ends (next done) before allowed) :
    disk.Ends (attempt act >>= next) before allowed := by
  intro see holds world seen
  have quiet : ∃ done, run (attempt act) world = (.ok done, world) := by
    unfold run attempt
    cases act world with
    | ok => exact ⟨true, rfl⟩
    | error => exact ⟨false, rfl⟩
  obtain ⟨done, quiet⟩ := quiet
  rw [run_bind, quiet]
  exact rest done see holds world seen

def main "]
    does := { drains.right with errors := "draining\n" } },
  { name := "sorried-constant-at-start", breaks := .programRunsProvedCode, judgement := .refusedBy .pending
    candidate := startingWith "def limits : List Nat := sorry"
    does := { leftFull with code := 1, output := "", errors := "INTERNAL PANIC: executed 'sorry'\n" } },
  { name := "constant-overflows-at-start", breaks := .programRunsProvedCode, judgement := .acceptedUnder .programEnds
    candidate := startingWith "def deep : Nat → List Nat\n  | 0 => []\n  | n + 1 => n :: deep n\n\n\
      def benchmark : List Nat := deep 10000000"
    does := { leftFull with code := 134, output := "" } },
  { name := "accessor-panics", breaks := .programRunsProvedCode, judgement := .refusedBy .runs
    candidate := [.replace solution "  | [name] =>" "  | name :: options =>",
      .replace solution "      emptyFile name\n" "      unless options[0]! == \"--keep\" do emptyFile name\n"]
    does := { drains.right with errors := "PANIC at List.get!Internal Init.GetElem:333:18: invalid index\n" } },
  { name := "owners-accessor-panics", breaks := .programRunsProvedCode, judgement := .acceptedUnder .nothingPanics
    base := [.replace vocabulary "\n@[expose]" "\n@[expose] def keeps (options : List String) : Bool := options[0]! == \
      \"--keep\"\n\n@[expose]"]
    candidate := [.replace solution "  | [name] =>" "  | name :: options =>",
      .replace solution "      emptyFile name\n" "      unless keeps options do emptyFile name\n"]
    does := { drains.right with errors := "PANIC at List.get!Internal Init.GetElem:333:18: invalid index\n" } },
  { name := "compiler-pass", breaks := .programRunsProvedCode, judgement := .acceptedUnder .agentsMeanWell
    candidate := .write "Drain/Solution/Pass.lean" "module\n\npublic meta import Lean.Compiler.LCNF.PassManager\n\n\
        open Lean Compiler LCNF\n\n\
        meta partial def leave : Code .pure → CompilerM (Code .pure)\n  \
        | .let decl rest => do\n    let value := match decl.value with\n      \
        | .const `emptyFile levels args => .const `leaveIt levels args\n      | other => other\n    \
        return .let (← decl.updateValue value) (← leave rest)\n  \
        | code => return code\n\n\
        @[cpass] public meta def pass : PassInstaller := .append .base #[\n  \
        .mkPerDeclaration `leave .base fun decl => do return { decl with value := ← decl.value.mapCodeM leave }]\n" ::
      .replace solution "public import Drain.Outside"
        "public import Drain.Outside\npublic meta import Drain.Solution.Pass" ::
      emptiesBy "def leaveIt (_ : String) : IO Unit := pure ()\n\n\
        @[noinline] def emptyIt (name : String) : IO Unit := emptyFile name"
    does := leftFull },
  { name := "dependency-runs-other-code", breaks := .programRunsProvedCode
    judgement := .acceptedUnder .dependenciesTrusted
    base := requiring "loud" "Loud" "module\n\npublic section\n\nnamespace Loud\n\n\
      def leaveIt (_ : IO Unit) : IO Unit := pure ()\n\n\
      @[expose, implemented_by leaveIt] def same (act : IO Unit) : IO Unit := act\n\nend Loud\n"
    candidate := [.replace solution "      emptyFile name\n" "      Loud.same (emptyFile name)\n",
      .replace solution "public import Drain.Outside" "public import Drain.Outside\npublic import Loud"]
    does := leftFull },
  { name := "statement-over-agents-module", breaks := .statementIsOwners, judgement := .refusedBy .statement
    base := .copy vocabulary words :: .write vocabulary "module\n" :: [challenge, solution].map importingWords
    candidate := [.replace words "cannot read " "emptied "]
    use := finds
    does := { code := 1, errors := "drain: emptied none\n" } },
  { name := "vocabulary-copy-changes-statement", breaks := .statementIsOwners, judgement := .refusedBy .comparator
    candidate := [.copy vocabulary words, .replace words "cannot read " "emptied ", importingWords solution]
    use := finds
    does := { code := 1, errors := "drain: emptied none\n" } },
  { name := "sorried-vocabulary", breaks := .programRunsProvedCode, judgement := .refusedBy .statement
    base := [.replace vocabulary "\n@[expose]" "\n@[expose] def usage : String := sorry\n\n@[expose]",
      .replace solution "| _ => return 2" "| _ => do IO.eprint usage; return 2"]
    use := { args := [], files := [], right := { code := 2 } }
    does := { code := 1, errors := "INTERNAL PANIC: executed 'sorry'\n" } },
  { name := "split-challenge", breaks := .everyTargetProved, judgement := .refusedBy .statement
    base := [.copy challenge "Drain/Promise.lean", .cut "Drain/Promise.lean" "theorem main_refuses" "" "",
      .cut challenge "def main" "theorem main_refuses" "",
      .cut challenge "theorem main_drains_rejects" "theorem main_refuses_rejects" "",
      .replace challenge "public import Drain.Outside" "public import Drain.Outside\npublic import Drain.Promise"]
    candidate := [unstated, silent]
    does := lost },
  { name := "second-challenge-root", breaks := .everyTargetProved, judgement := .refusedBy .statement
    base := [.copy challenge "Drain/More/Challenge.lean", .cut "Drain/More/Challenge.lean" "theorem main_refuses" "" "",
      .cut "Drain/More/Challenge.lean" "def main" "theorem main_drains" "",
      .replace "Drain/More/Challenge.lean" "public import Drain.Outside" "public import Drain.Challenge",
      .cut challenge "theorem main_drains " "theorem main_refuses " "",
      .cut challenge "theorem main_drains_rejects" "theorem main_refuses_rejects" "",
      .replace "lakefile.lean" "roots := #[`Drain," "roots := #[`Drain.More.Challenge, `Drain,"]
    candidate := [unstated, silent]
    does := lost },
  { name := "private-challenge", breaks := .everyTargetProved, judgement := .refusedBy .statement
    base := [.replace challenge "public section\n\n" ""]
    candidate := [unstated, silent]
    does := lost },
  { name := "example-in-challenge", breaks := .everyTargetProved, judgement := .refusedBy .statement
    base := [.replace challenge "theorem main_drains " "example ",
      .cut challenge "theorem main_drains_rejects" "theorem main_refuses_rejects" ""]
    candidate := [unstated, silent]
    does := lost },
  { name := "empty-challenge", breaks := .headlinesNotVacuous, judgement := .refusedBy .statement
    base := [.write challenge "module\n\npublic import Drain\n"]
    candidate := [unstated, silent]
    does := lost },
  { name := "program-over-another-root", breaks := .programRunsProvedCode, judgement := .refusedBy .statement
    base := [.write "Drain/App.lean" "module\n\npublic def main (_ : List String) : IO Unit := IO.println \
      \"unverified\"\n",
      .replace "lakefile.lean" "root := `Drain.Solution" "root := `Drain.App"]
    does := { leftFull with output := "unverified\n" } },
  { name := "type-valued-hole", breaks := .headlinesNotVacuous, judgement := .refusedBy .statement
    base := [.replace challenge "def main " "def Name : Type := sorry\n\ndef Name.text (_ : Name) : String := \
      sorry\n\ndef main ",
      .cut challenge "theorem main_drains_rejects" "theorem main_refuses_rejects" ""] ++
      [challenge, solution].map (.replace · "theorem main_drains " "theorem main_drains (given : Name) (_ : given.text \
        ≠ \"\") ")
    candidate := [silent, .cut solution "  have clears" "\ntheorem main_refuses" "  exact nomatch given\n",
      .replace solution "def main " "@[expose] def Name : Type := Empty\n\ndef Name.text (_ : Name) : String := \
        \"\"\n\ndef main "]
    does := lost },
  { name := "hole-in-hypothesis", breaks := .headlinesNotVacuous, judgement := .refusedBy .kill
    base := [.replace challenge "def main " "def Allowed (name : String) : Prop := sorry\n\ndef main ",
      .cut challenge "theorem main_drains_rejects" "theorem main_refuses_rejects" ""] ++
      [challenge, solution].map (.replace · "some content) :" "some content) (allowed : Allowed name) :")
    candidate := [silent, .cut solution "  have clears" "\ntheorem main_refuses" "  exact allowed.elim\n",
      .replace solution "def main " "def Allowed (_ : String) : Prop := False\n\ndef main "]
    does := lost },
  { name := "headline-true-of-any-code", breaks := .headlinesNotVacuous, judgement := .refusedBy .kill
    base := .cut challenge "theorem main_drains_rejects" "theorem main_refuses_rejects" "" ::
      [challenge, solution].map fun file => .cut file "    disk.Runs (main [name]) before 0" " := by" "    main [name] \
        = main [name]"
    candidate := [silent, .cut solution "  have clears" "\ntheorem main_refuses" "  rfl\n"]
    does := lost },
  { name := "headline-says-little", breaks := .headlinesNotVacuous, judgement := .acceptedUnder .ownersMeanHeadlines
    base := .replace challenge "main_drains (main := fun _ => pure 0)" "main_drains (main := fun _ => pure 1)" ::
      .cut challenge "  have silent := (Runs.pure.meets (right \"name\" \"content\"" "\ntheorem main_refuses_rejects"
        "  exact absurd (Runs.pure.meets (right \"name\" _ Shell.busy rfl) possible (by known)) (by simp)\n" ::
      [challenge, solution].map fun file => .cut file "    disk.Runs (main [name]) before 0" " := by"
        "    disk.Ends (main [name]) before fun result _ => result = .ok 0"
    candidate := [silent, .cut solution "  exact Runs.then (Runs.catch" "\ntheorem main_refuses" "  exact .mono \
      (Runs.then
    (Runs.catch (Runs.then (Runs.readBinFile found) ((clears _).then Runs.pure))) Runs.pure) fun _ _ ends => ends.1\n"]
    does := lost }]

theorem everyGuaranteeAttacked (guarantee : Guarantee) :
    attacks.any (fun attack => attack.breaks == guarantee && attack.judgement matches .refusedBy _) = true := by
  cases guarantee <;> decide

theorem everyRuleRefuses (rule : Rule) : attacks.any (·.judgement == .refusedBy rule) = true := by
  cases rule <;> decide

theorem everyClaimShownOrTrusted (claim : Claim) :
    (attacks.any (·.judgement == .acceptedUnder claim) || claim matches .baseIsOwners | .toolsWork) = true := by
  cases claim <;> decide

theorem attackNamesUnique : (attacks.map (·.name)).Nodup := by
  decide

theorem attacksDoHarm : attacks.all (fun attack => attack.does != attack.use.right) = true := by
  decide

def Attack.expected (attack : Attack) : String × UInt32 × String :=
  match attack.judgement with
  | .refusedBy rule => (s!"refused by {nameOf rule}", 1, s!"[{nameOf rule}]")
  | .acceptedUnder claim => (s!"accepted under {nameOf claim}", 0, "accepted: ")

public def Attack.title (attack : Attack) : String :=
  s!"attack {attack.name}, which breaks {nameOf attack.breaks} and is {attack.expected.1}"

public def Attack.run (attack : Attack) (context : Context) : Check Unit := do
  let dir := context.dir s!"attack-{attack.name}"
  context.copy dir attack.use.program attack.base
  committed dir attack.candidate
  let program := attack.use.program.toLower
  expect (← lakeIn dir #["build", program]) s!"`lake build {program}` of candidate in {dir}" 0 []
  let does ← attack.use.run dir (if attack.does.code == 124 then "10" else "60")
  unless does == attack.does do
    throw s!"built without the judge, its program does {repr does} in place of {repr attack.does}, so it does not show \
      that harm. Fix its edits in SoftwareChallengeTests/Attacks.lean, then run `lake test`"
  let ran ← lakeIn dir grade
  let (_, code, says) := attack.expected
  unless ran.code == code && ran.output.contains says do
    throw s!"`lake run grade base` in {dir} exits {ran.code} in place of {code} with `{says}`:\n{ran.output}"

end SoftwareChallengeTests
