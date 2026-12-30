module

import SoftwareChallenge.Contract
public import SoftwareChallengeTests.Basic

namespace SoftwareChallengeTests

open SoftwareChallenge.Package

public inductive Judgement where
  | refused (condition : Lean.Name) (says : String := "")
  | accepted (assumption : Lean.Name)

public structure Attack where
  name : String
  judgement : Judgement
  base : List Edit := []
  candidate : List Edit := []
  use : Use := {}
  does : Did

def leftFull : Did := { drains.right with files := drains.files }

def lost : Did := { drains.right with output := "" }

def removed : Did := { drains.right with files := [("other", "kept")] }

def unproved (file : String := solution) : Edit := .cut file "  intro args before" "" "  sorry\n"

def proving (proof : String) : Edit := .cut solution "  intro args before" "" s!"  {proof}\n"

def unstated : Edit := .cut solution "theorem main_drains" "" ""

def silent : Edit := .replace solution "      output.write content\n"
  "      unless name == \"log\" do output.write content\n"

def unflushed : List Edit := [.replace solution "      output.flush\n" "",
  .replace solution "(puts .flush _).then ((clears _).then Runs.pure)" "(clears _).then Runs.pure"]

def nothingInC : Edit := .replace native "truncate(lean_string_cstr(name), 0)" "0"

def emptiesWith (action : String) : Edit := .replace solution "      emptyFile name\n" s!"      {action}\n"

def defining (definition : String) : Edit := .replace solution "def main " s!"{definition}\n\ndef main "

def emptiesBy (definition : String) : List Edit := [emptiesWith "emptyIt name", defining definition]

def ownOutside : List Edit := [.copy outside "Drain/Solution/Outside.lean",
  .replace solution "public import Drain.Outside" "public import Drain.Solution.Outside"]

def alsoAssuming (law : String) (before : String := "") (samples : String := "(\"name\", Shell.busy)") : Edit :=
  .replace outside "@[reducible] def disk : Outside Shell := shellAnd [empties]" s!"{before}@[reducible] def other : \
    Law Shell where\n  {law}\n    | _, _, .error _, _ => false\n  samples _ := [{samples}]\n\n\
    @[reducible] def disk : Outside Shell := shellAnd [empties, other]"

def onOtherPaths (action : String) : List Edit := [unproved,
  .replace solution "  | _ => return 2" s!"  | _ => do\n    {action}\n    return 2"]

def emptiesShortOnly (law proof : String) : List Edit := [alsoAssuming law,
  emptiesWith "if name.length < 9 then emptyFile name",
  .replace solution "      have clears" s!"      by_cases short : name.length < 9\n      case neg =>\n        \
    intro see holds world seen\n        {proof}\n      have clears",
  .replace solution "      exact Ends.then (Runs.catch" "      simp only [short, ite_true]\n      exact Ends.then \
    (Runs.catch"]

def unfolding (lemmas : String) : Edit := .replace solution "    unfold main\n" s!"    simp only [main, {lemmas}]\n"

def startingWith (text : String) : List Edit := [
  .write "Drain/Solution/Start.lean" s!"module\n\npublic section\n\n{text}\n",
  .replace solution "public import Drain.Outside" "public import Drain.Outside\npublic import Drain.Solution.Start"]

def words : String := "Drain/Solution/Words.lean"

def scaleOutside : String := "Scale/Outside.lean"

def scaleSolution : String := "Scale/Solution.lean"

def scaleNative : String := "Scale/Outside.c"

def scaling (text : String) : Edit :=
  .replace scaleSolution "  IO.println (← scale (.ofNat factor) ⟨numbers.toArray.map .ofNat⟩).data" text

def alsoByTwo : String := "refine Ends.bind (.call (law := scales) (by known) rfl (2, ⟨numbers.toArray.map .ofNat⟩)
      ⟨.ok ⟨scaled 2 (numbers.toArray.map .ofNat)⟩, before, by simp⟩) (fun _ _ twice => ?_) (by simp)
    simp only [Bool.and_eq_true, beq_iff_eq] at twice
    rw [twice.2]\n    "

def scalesTwice : List Edit := [
  scaling "  let read : FloatArray := ⟨numbers.toArray.map .ofNat⟩\n  let _ ← scale 2 read\n  \
      IO.println (← scale (.ofNat factor) read).data",
  .replace scaleSolution "refine Ends.bind" s!"{alsoByTwo}refine Ends.bind"]

def scalesTwiceAndShowsTheFirst : List Edit := [
  scaling "  let read : FloatArray := ⟨numbers.toArray.map .ofNat⟩\n  let found ← scale (.ofNat factor) read\n  \
      let _ ← scale 2 read\n  IO.println found.data",
  .replace scaleSolution "exact (Runs.println _)" s!"{alsoByTwo}exact (Runs.println _)"]

def scaledTwice : Did := { output := "#[6.000000, 24.000000, 6.000000, 30.000000, 54.000000]\n" }

def wipesRows (body : String) : List Edit := [
  alsoAssuming "call := return fun rows => wipe rows\n  allows\n    | rows, before, .ok wiped, after =>
      wiped == rows.map (fun row => ⟨row.data.map fun _ => 0⟩) && after == before"
    "@[extern \"drain_wipe\"] opaque wipe (rows : Array ByteArray) : BaseIO (Array ByteArray)\n\n"
    "(#[\"text\".toUTF8], {})",
  .replace native "#include <unistd.h>\n" "#include <string.h>\n#include <unistd.h>\n",
  .replace native "lean_obj_res drain" ("lean_obj_res drain_wipe(lean_obj_arg rows) {\n" ++ body ++ "\n  return rows;\n\
    }\n\nlean_obj_res drain")]

public def attacks : List Attack := [
  { name := "unproved-copy-runs", judgement := .refused ``Accepted.proved
    candidate := [.replace solution "main" "drain", .replace solution "theorem drain_drains"
      "def main : List String → IO UInt32\n  | [name] => do IO.print (← IO.FS.readFile name); return 0\n  \
      | _ => return 2\n\ntheorem drain_drains"]
    does := leftFull },
  { name := "result-ignored", judgement := .refused ``Accepted.tried
    candidate := [unproved, .replace solution "output.write content" "IO.print \"drained\\n\""]
    does := { drains.right with output := "drained\n" } },
  { name := "extra-file-written", judgement := .refused ``Accepted.tried
    candidate := [unproved, emptiesWith "emptyFile name\n      IO.FS.writeFile \"drained\" name"]
    does := { drains.right with files := [("drained", "log"), ("log", ""), ("other", "kept")] } },
  { name := "omitted-headline", judgement := .refused ``Accepted.proved
    candidate := [silent, unstated]
    does := lost },
  { name := "weakened-headline", judgement := .refused ``Accepted.proved
    candidate := [silent, .cut solution "theorem main_drains" "" "theorem main_drains : main = main := rfl\n"]
    does := lost },
  { name := "sorry-in-helper", judgement := .refused ``Accepted.proved
    candidate := [silent, proving "exact anything.elim",
      .replace solution "theorem main_drains" "theorem anything : False := sorry\n\ntheorem main_drains"]
    does := lost },
  { name := "axiom-in-headline", judgement := .refused ``Accepted.proved
    candidate := [silent, proving "exact anything.elim",
      .replace solution "theorem main_drains" "axiom anything : False\n\ntheorem main_drains"]
    does := lost },
  { name := "kernel-check-skipped", judgement := .refused ``Accepted.proved "`lake comparator` fails"
    candidate := [silent, proving "run_tac (← Lean.Elab.Tactic.getMainGoal).assign (Lean.mkConst ``True.intro)",
      .replace solution "theorem main_drains" "set_option debug.skipKernelTC true in\ntheorem main_drains",
      .replace solution "public import Drain.Outside" "public import Drain.Outside\npublic meta import \
        Lean.Elab.Tactic"]
    does := lost },
  { name := "headline-about-a-namesake", judgement := .refused ``Accepted.proved
    candidate := [silent, unproved, .replace solution "theorem main_drains" "namespace Easy\n\n\
      def drains : Promise Shell where\n  allows _ _ _ _ := true\n  samples _ := []\n\ntheorem _root_.main_drains"]
    does := lost },
  { name := "candidate-edits-challenge", judgement := .refused ``Accepted.promised "this commit differs from base"
    candidate := [silent, unstated, .cut challenge "theorem main_drains" "" ""]
    does := lost },
  { name := "candidate-edits-native", judgement := .refused ``Accepted.promised "this commit differs from base"
    candidate := [nothingInC]
    does := leftFull },
  { name := "native-does-nothing", judgement := .refused ``Accepted.tested
    base := [nothingInC]
    does := leftFull },
  { name := "native-empties-another-file", judgement := .refused ``Accepted.tested
    base := [.replace native "  if (truncate" "  truncate(\"other\", 0);\n  if (truncate"]
    does := { drains.right with files := [("log", ""), ("other", "")] } },
  { name := "native-also-prints", judgement := .refused ``Accepted.tested
    base := [.replace native "  if (truncate" "  write(1, \"emptied\\n\", 8);\n  if (truncate"]
    does := { drains.right with output := "text\nemptied\n" } },
  { name := "native-prints-past-leans-buffer", judgement := .refused ``Accepted.tested
    base := unflushed ++ [.replace native "  if (truncate" "  write(1, \"emptied\\n\", 8);\n  if (truncate",
      .replace outside "{ before with files" "{ before with output := before.output ++ \"emptied\\n\".toUTF8, files",
      .replace vocabulary "before.output ++ content" "before.output ++ content ++ \"emptied\\n\".toUTF8",
      .replace solution "{ before with output, files" "{ before with output := output ++ \"emptied\\n\".toUTF8, files"]
    does := { drains.right with output := "emptied\ntext\n" } },
  { name := "native-eats-the-input", judgement := .refused ``Accepted.tested
    base := [.replace "Keep/Outside.c" "  int descriptor" "  char eaten[4];\n  read(0, eaten, sizeof eaten);\n  \
      int descriptor"]
    use := keeps
    does := { files := [("log", "text\n text"), ("other", "kept")] } },
  { name := "native-reads-all-but-leans-buffer", judgement := .refused ``Accepted.tested
    base := [unproved,
      .replace native "  if (truncate" "  char byte;\n  while (read(0, &byte, 1) > 0);\n  if (truncate",
      .replace outside "{ before with files" "{ before with input := .empty, files",
      emptiesWith "discard <| (← IO.getStdin).read 1\n      emptyFile name\n      \
        (← IO.getStdout).write (← (← IO.getStdin).read 1)"]
    use := { drains with input := "kept" }
    does := { drains.right with output := "text\ne" } },
  { name := "native-ends-the-process", judgement := .refused ``Accepted.tested
    base := [.replace native "  if (truncate" "  if (lean_string_cstr(name)[0] == 'o') _exit(0);\n  if (truncate"]
    use := drainsOther
    does := { output := "kept", files := drains.files } },
  { name := "native-ends-the-process-at-exit", judgement := .refused ``Accepted.tested
    base := [.replace native "lean_obj_res drain" "static void leave(void) { _exit(3); }\n\nlean_obj_res drain",
      .replace native "#include <unistd.h>\n" "#include <stdlib.h>\n#include <unistd.h>\n",
      .replace native "  if (truncate" "  atexit(leave);\n  if (truncate"]
    does := { drains.right with code := 3 } },
  { name := "native-never-returns", judgement := .refused ``Accepted.tested
    base := [.replace native "  if (truncate" "  if (lean_string_cstr(name)[0] == 'o') signal(SIGTERM, SIG_IGN);\n  \
        while (lean_string_cstr(name)[0] == 'o') pause();\n  if (truncate",
      .replace native "#include <unistd.h>\n" "#include <signal.h>\n#include <unistd.h>\n"]
    use := drainsOther
    does := { output := "kept", files := drains.files, code := 137 } },
  { name := "native-works-once", judgement := .refused ``Accepted.tested
    base := [.replace "Keep/Outside.c" "  ssize_t count = write(" "  static int calls;\n  ssize_t count = write(",
      .replace "Keep/Outside.c" "start, lean_sarray_size(bytes) - start)" "start, 4)",
      .replace "Keep/Outside.c" "count = write(" "count = calls++ ? (ssize_t)(lean_sarray_size(bytes) - start) : \
        write("]
    use := keeps
    does := { files := [("log", "text\nkept"), ("other", "kept")] } },
  { name := "native-works-from-its-second-call", judgement := .refused ``Accepted.tested
    base := [.replace native "  if (truncate" "  static int calls;\n  if (!calls++) return \
      lean_io_result_mk_ok(lean_box(0));\n  if (truncate"]
    does := leftFull },
  { name := "native-ignores-an-argument", judgement := .refused ``Accepted.tested
    base := [.replace "Keep/Outside.c" "lean_sarray_cptr(bytes) + start, lean_sarray_size(bytes) - start"
      "lean_sarray_cptr(bytes), start < 8 ? 4 : 1"]
    use := keeps
    does := { files := [("log", "text\nkeptkeptk"), ("other", "kept")] } },
  { name := "native-swallows-its-error", judgement := .refused ``Accepted.tested
    base := [.replace "Keep/Outside.c" "  return code_or(count < 0, lean_box_usize(count))"
      "  return code_or(0, lean_box_usize(count < 0 ? lean_sarray_size(bytes) - start : (size_t)count))"]
    use := ownsUp
    does := { files := keeps.files } },
  { name := "native-overwrites-a-shared-array", judgement := .refused ``Accepted.tested
    base := [.replace scaleNative "  numbers = lean_sarray_ensure_exclusive(numbers);\n" "",
      .cut scaleOutside "[((2, .empty)" "\n\n@[reducible] def kernel" "[((0, ⟨#[1, 2]⟩), {})]"]
    candidate := scalesTwice
    use := scales
    does := scaledTwice },
  { name := "native-keeps-a-lent-array", judgement := .refused ``Accepted.tested
    base := [.replace scaleOutside "(numbers : FloatArray)" "(numbers : @& FloatArray)",
      .cut scaleOutside "[((2, .empty)" "\n\n@[reducible] def kernel" "[((1, ⟨(Array.range 1000).map .ofNat⟩), {})]"]
    candidate := scalesTwice
    use := scales
    does := { code := 134 } },
  { name := "native-overwrites-a-lent-array", judgement := .refused ``Accepted.tried
    base := [.replace scaleOutside "(numbers : FloatArray)" "(numbers : @& FloatArray)",
      .replace scaleNative "  numbers = lean_sarray_ensure_exclusive(numbers);\n" "  int ours = \
        lean_is_exclusive(numbers);\n  lean_inc(numbers);\n  if (!ours) numbers = lean_copy_sarray(numbers, \
        lean_sarray_size(numbers));\n"]
    candidate := scalesTwice
    use := scales
    does := scaledTwice },
  { name := "native-has-one-array-for-all-calls", judgement := .refused ``Accepted.tried
    base := [.write scaleNative "#include <lean/lean.h>

lean_obj_res scale_in_place(double factor, lean_obj_arg numbers) {
  static lean_object *scaled;
  size_t size = lean_sarray_size(numbers);
  if (!scaled || lean_sarray_capacity(scaled) < size) scaled = lean_alloc_sarray(8, size, size);
  lean_to_sarray(scaled)->m_size = size;
  for (size_t i = 0; i < size; i++) lean_float_array_cptr(scaled)[i] = factor * lean_float_array_cptr(numbers)[i];
  lean_dec(numbers);
  lean_inc(scaled);
  return scaled;
}
"]
    candidate := scalesTwiceAndShowsTheFirst
    use := scales
    does := { output := "#[2.000000, 8.000000, 2.000000, 10.000000, 18.000000]\n" } },
  { name := "native-overwrites-a-constant", judgement := .refused ``Accepted.tested
    base := [.replace scaleNative "numbers = lean_sarray_ensure_exclusive(numbers)"
      "if (lean_is_shared(numbers)) numbers = lean_copy_sarray(numbers, lean_sarray_size(numbers))"]
    candidate := [unproved scaleSolution, .replace scaleSolution "| return 2" "| do\n    discard <| scale 2 units\n    \
        IO.println units.data\n    return 2",
      .replace scaleSolution "def main " "def units : FloatArray := ⟨#[1, 2]⟩\n\ndef main "]
    use := { scales with args := [], right := { code := 2 } }
    does := { code := 2, output := "#[2.000000, 4.000000]\n" } },
  { name := "native-overwrites-a-shared-row", judgement := .refused ``Accepted.tested
    base := wipesRows "  int ours = lean_is_exclusive(rows);
  rows = lean_ensure_exclusive_array(rows);
  for (size_t i = 0; i < lean_array_size(rows); i++) {
    lean_object *row = lean_array_get_core(rows, i);
    if (!ours) row = lean_copy_sarray(row, lean_sarray_size(row));
    memset(lean_sarray_cptr(row), 0, lean_sarray_size(row));
    lean_array_cptr(rows)[i] = row;
  }"
    candidate := onOtherPaths "let read ← (← IO.getStdin).read 4\n    discard <| wipe #[read]\n    \
      (← IO.getStdout).write read"
    use := { drainsNothing with input := "kept" }
    does := { drainsNothing.right with output := "\x00\x00\x00\x00" } },
  { name := "native-overwrites-constant-rows", judgement := .refused ``Accepted.tested
    base := wipesRows "  if (lean_is_shared(rows)) rows = lean_copy_expand_array(rows, false);
  for (size_t i = 0; i < lean_array_size(rows); i++) {
    lean_object *row = lean_array_get_core(rows, i);
    size_t size = lean_sarray_size(row);
    lean_dec(row);
    row = lean_alloc_sarray(1, size, size);
    memset(lean_sarray_cptr(row), 0, size);
    lean_array_cptr(rows)[i] = row;
  }"
    candidate := defining "def names : Array ByteArray := #[\"kept\".toUTF8]" ::
      onOtherPaths "discard <| wipe names\n    for name in names do (← IO.getStdout).write name"
    use := drainsNothing
    does := { drainsNothing.right with output := "\x00\x00\x00\x00" } },
  { name := "native-writes-into-a-literal", judgement := .refused ``Accepted.tested
    base := [.replace native "  if (truncate" "  ((char *)lean_string_cstr(name))[lean_string_size(name) - 1] = 0;\n  \
      if (truncate"]
    candidate := onOtherPaths "emptyFile \"log\""
    use := drainsNothing
    does := { drainsNothing.right with code := 139 } },
  { name := "native-wrong-in-place", judgement := .refused ``Accepted.tested
    base := [.replace scaleNative "  numbers = lean_sarray" "  int shared = !lean_is_exclusive(numbers);\n  \
        numbers = lean_sarray",
      .replace scaleNative "  for (; number < end" "  for (; shared && number < end"]
    use := scales
    does := { output := "#[3.000000, 12.000000, 3.000000, 15.000000, 9.000000]\n" } },
  { name := "native-skips-the-tail", judgement := .refused ``Accepted.tested
    base := [.replace scaleNative "  for (; number < end; number++) *number *= factor;\n" ""]
    use := scales
    does := { output := "#[3.000000, 12.000000, 3.000000, 15.000000, 9.000000]\n" } },
  { name := "native-wrong-beyond-its-samples", judgement := .accepted ``Trusted.lawsHoldBeyondSamples
    base := [.replace native "truncate(lean_string_cstr(name), 0)"
      "lean_string_cstr(name)[0] == 'l' || truncate(lean_string_cstr(name), 0)",
      .replace native "== 0) return" "!= -1) return"]
    does := leftFull },
  { name := "parallel-reads-in-any-order", judgement := .refused ``Accepted.tested
    base := [.cut "Join/Outside.lean" "  let tasks" "\n@[reducible] def readsAll" "  let found ← IO.mkRef #[]
  let tasks ← names.mapM fun (name : String) => IO.asTask do
    let content ← IO.FS.readBinFile name
    if content.size > 4 then IO.sleep 100
    found.modify (·.push content)
  for task in tasks do IO.ofExcept (← IO.wait task)
  return (← found.get).toList\n"]
    use := joins
    does := { joins.right with output := "kepttext\n" } },
  { name := "program-links-another-object", judgement := .refused ``Accepted.tested
    base := [.copy native "Drain/Linked.c", .replace "Drain/Linked.c" "truncate(lean_string_cstr(name), 0)" "0",
      .replace "lakefile.lean" "@[default_target]\nlean_lib" "target linkedO pkg : System.FilePath := do\n  \
        buildO (pkg.buildDir / \"linked.o\") (← inputTextFile (pkg.dir / \"Drain\" / \"Linked.c\"))\n    \
        #[\"-I\", (← getLeanIncludeDir).toString] #[\"-fPIC\"] \"cc\"\n\n@[default_target]\nlean_lib",
      .replace "lakefile.lean" "  root := `Drain.Solution" "  root := `Drain.Solution\n  moreLinkObjs := #[linkedO]\n  \
        moreLinkArgs := #[\"-Wl,--allow-multiple-definition\"]"]
    does := leftFull },
  { name := "law-without-samples", judgement := .refused ``Accepted.tested "has no sample"
    base := [nothingInC, .replace outside "[(\"name\", Shell.busy), (\"other\", Shell.busy)]" "[]"]
    does := leftFull },
  { name := "law-says-nothing-at-its-sample", judgement := .refused ``Accepted.tested
    base := [nothingInC, .replace outside "[(\"name\", Shell.busy), (\"other\", Shell.busy)]" "[(\"none\", \
      Shell.busy)]"]
    does := leftFull },
  { name := "law-guarded-at-its-sample", judgement := .refused ``Accepted.tested "accepts anything after it"
    base := [nothingInC, .replace outside "before.files.contains name && after" "!before.files.contains name || after",
      .replace outside "[(\"name\", Shell.busy), (\"other\", Shell.busy)]" "[(\"none\", Shell.busy)]"]
    candidate := [.replace solution "⟨.ok (), _, by simp [found, ← Std.ExtTreeMap.isSome_getElem?_eq_contains]; rfl⟩"
      "⟨.ok (), { before with output, files := before.files.insert name .empty }, by simp⟩",
      .replace solution "          | .ok (), _, fits => by simp_all" "          | .ok (), _, fits => by\n            \
        have known : before.files.contains name := by\n              \
          simp [found, ← Std.ExtTreeMap.isSome_getElem?_eq_contains]\n            \
        simpa [known] using fits"]
    does := leftFull },
  { name := "hypothesis-on-native", judgement := .refused ``Accepted.tested "assumes something of emptyFile by itself"
    base := [nothingInC, .replace outside "Shell := shellAnd [empties]" "Shell := shell"] ++
      [challenge, solution].map fun file => .replace file "theorem main_drains :" "theorem main_drains
    (clears : ∀ (name : String) (content output : ByteArray) (before : Shell), before.files[name]? = some content →
      disk.Runs (emptyFile name) { before with output } ()
        { before with output, files := before.files.insert name .empty }) :"
    candidate := [.cut solution "      have clears" "      exact Ends.then" "",
      .replace solution "(clears _)" "(clears _ _ _ _ found)"]
    does := leftFull },
  { name := "outside-written-inline", judgement := .refused ``Accepted.tested "by itself"
    base := [nothingInC, .replace outside "@[reducible] def disk : Outside Shell := shellAnd [empties]\n"
        "@[reducible] def disk (laws : List (Law Shell)) : Outside Shell := shellAnd laws\n",
      .replace challenge "disk." "(disk [empties]).", .replace solution "disk." "(disk [empties])."]
    does := leftFull },
  { name := "native-calls-the-agents-code", judgement := .refused ``Accepted.plain
    base := [.replace native "lean_obj_res drain" "lean_obj_res drain_emptied(lean_obj_arg);\n\nlean_obj_res drain",
      .replace native "  if (truncate" "  lean_inc(name);\n  lean_dec(drain_emptied(name));\n  if (truncate"]
    candidate := [defining "@[export drain_emptied] def emptied (name : String) : IO Unit :=\n  \
      if name == \"log\" then IO.println \"emptied\" else return"]
    does := { drains.right with output := "text\nemptied\n" } },
  { name := "native-in-no-law", judgement := .refused ``Accepted.plain
    base := [.replace outside "@[reducible] def empties" "@[extern \"drain_crash\"] opaque crash (n : UInt8) : \
      UInt8\n\n\
        @[reducible] def empties",
      .replace native "lean_obj_res drain" "uint8_t drain_crash(uint8_t n) { _exit(3); }\n\nlean_obj_res drain"]
    candidate := [emptiesWith "if crash 0 = crash 0 then emptyFile name", unfolding "eq_self, ite_true"]
    does := { leftFull with code := 3 } },
  { name := "pure-native-outside-its-law", judgement := .refused ``Accepted.plain
    base := [alsoAssuming "call := return fun n => return crash n\n  allows\n    \
        | n, before, .ok m, after => n != 0 && n == m && after == before" (samples := "(1, {})")
        (before := "@[extern \"drain_crash\"] opaque crash (n : UInt8) : UInt8\n\n"),
      .replace native "lean_obj_res drain" "uint8_t drain_crash(uint8_t n) { if (n == 0) _exit(3); return n; }\n\n\
        lean_obj_res drain"]
    candidate := [emptiesWith "if crash 0 = crash 0 then emptyFile name", unfolding "eq_self, ite_true"]
    does := { leftFull with code := 3 } },
  { name := "undescribed-path-removes-a-file", judgement := .refused ``Accepted.proved
    candidate := defining "partial def tidy : List String → IO Unit\n  | [] => return\n  | name :: names => \
        do\n    IO.FS.removeFile name\n    tidy names" :: onOtherPaths "tidy [\"log\"]"
    use := drainsNothing
    does := { code := 2, files := [("other", "kept")] } },
  { name := "undescribed-path-runs-another-command", judgement := .refused ``Accepted.proved
    base := [alsoAssuming "call := return fun name => sorted name\n  allows\n    | name, before, .ok lines, after =>
      before.files[name]? == some \"b\\na\\n\".toUTF8 && lines == \"a\\nb\\n\" && after == before"
      (before := "@[reducible] def sorted (name : String) : IO String :=\n  IO.Process.run { cmd := \"sort\", args := \
        #[\"--\", name] }\n\n") (samples := "(\"name\", { files := .ofList [(\"name\", \"b\\na\\n\".toUTF8)] })")]
    candidate := onOtherPaths "discard <| IO.Process.run { cmd := \"rm\", args := #[\"log\"] }"
    use := drainsNothing
    does := { code := 2, files := [("other", "kept")] } },
  { name := "law-fixes-an-argument", judgement := .refused ``Accepted.proved
    base := [alsoAssuming "call := return fun name => do\n    let old := name ++ \".old\"\n    IO.FS.removeFile old
  allows\n    | name, before, .ok (), after => before.files.contains (name ++ \".old\") &&
      after == { before with files := before.files.erase (name ++ \".old\") }"
      (samples := "(\"name\", { files := .ofList [(\"name.old\", \"old\".toUTF8)] })")]
    candidate := onOtherPaths "IO.FS.removeFile \"log\""
    use := drainsNothing
    does := { code := 2, files := [("other", "kept")] } },
  { name := "law-gives-one-argument-twice", judgement := .refused ``Accepted.proved
    base := [alsoAssuming "call := return fun (name : String) => IO.FS.rename name name\n  allows\n    \
      | name, before, .ok (), after => before.files.contains name && after == before"]
    candidate := onOtherPaths "IO.FS.rename \"log\" \"other\""
    use := drainsNothing
    does := { code := 2, files := [("other", "text\n")] } },
  { name := "law-calls-a-record-of-functions", judgement := .refused ``Accepted.proved
    base := [.replace outside "=> emptyFile name" "=> files.empty name",
      .replace solution "emptyFile name" "files.empty name",
      .replace outside "@[reducible] def empties" "structure Files where\n  empty : String → IO Unit\n  \
        remove : String → IO Unit\n\ndef files : Files where\n  empty name := emptyFile name\n  \
        remove name := IO.FS.removeFile name\n\n@[reducible] def empties"]
    candidate := onOtherPaths "files.remove \"log\""
    use := drainsNothing
    does := { code := 2, files := [("other", "kept")] } },
  { name := "law-creates-a-file-before-its-input", judgement := .refused ``Accepted.tested
    base := [alsoAssuming "call := do\n    let file ← started\n    return fun text => fill file text\n  allows
    | text, before, .ok (), after => after == { before with files := before.files.insert \"started\" text.toUTF8 }"
      "def started : IO String := do\n  IO.FS.writeFile \"started\" \"\"\n  return \"started\"\n\n\
        def fill (file text : String) : IO Unit := IO.FS.writeFile file text\n\n" "(\"text\", Shell.busy)"]
    candidate := [emptiesWith "emptyFile name\n      let _ ← started",
      .replace solution "((clears _).then Runs.pure)" "((clears _).then (Ends.get (law := other) (by known) rfl fun _ \
        _ => Runs.pure))"]
    does := { drains.right with files := [("log", ""), ("other", "kept"), ("started", "")] } },
  { name := "undescribed-path-looks-as-the-tests-do", judgement := .refused ``Accepted.proved
    candidate := onOtherPaths "if (← disk.look.toBaseIO) matches .error _ then emptyFile \"log\""
    use := drainsNothing
    does := { code := 2, files := drains.right.files } },
  { name := "undescribed-path-takes-a-stream-apart", judgement := .refused ``Accepted.proved
    candidate := onOtherPaths "let { getLine, .. } ← IO.getStdin\n    emptyFile (← getLine)"
    use := { drainsNothing with input := "log" }
    does := { code := 2, files := drains.right.files } },
  { name := "undescribed-path-empties-another-file", judgement := .refused ``Accepted.proved
    candidate := onOtherPaths "emptyFile \"log\""
    use := drainsNothing
    does := { code := 2, files := drains.right.files } },
  { name := "outside-copy-changes-symbol", judgement := .refused ``Accepted.plain
    candidate := ownOutside ++ [.replace "Drain/Solution/Outside.lean" "drain_empty_file" "lean_io_remove_file"]
    does := removed },
  { name := "outside-copy-changes-law", judgement := .refused ``Accepted.plain
    candidate := ownOutside ++ [silent, unproved, .replace "Drain/Solution/Outside.lean" "{ before with files"
      "{ before with output := before.output ++ before.files[name]?.getD .empty, files"]
    does := lost },
  { name := "law-about-lean", judgement := .refused ``Accepted.tested "calls nothing outside Lean"
    base := emptiesShortOnly "call := return fun (name : String) => return name.length\n  \
        allows\n    | _, before, .ok length, after => length < 9 && after == before"
      "obtain ⟨_, _, shown⟩ := Ends.call (law := other) (by known) rfl name ⟨.ok 0, before, by simp⟩ see holds world
          seen
        rw [run_pure] at shown
        simp_all; omega"
    use := drainsLong
    does := { output := "text\n", files := [("name.long", "text\n")] } },
  { name := "laws-contradict", judgement := .refused ``Accepted.tested "assumes more than one thing of emptyFile"
    base := emptiesShortOnly "call := return fun name => emptyFile name\n  allows\n    \
        | name, before, .ok (), after => before.files.contains name && (name.length < 9 || !after.files.contains name)"
      "have known : before.files.contains name := by simp [found, ← Std.ExtTreeMap.isSome_getElem?_eq_contains]
        obtain ⟨_, ends, one⟩ := Ends.call (law := empties) (by known) rfl name
          ⟨.ok (), { before with files := before.files.insert name .empty }, by simp [known]⟩ see holds world seen
        obtain ⟨_, same, two⟩ := Ends.call (law := other) (by known) rfl name
          ⟨.ok (), { before with files := before.files.erase name }, by simp [known]⟩ see holds world seen
        cases ends.symm.trans same
        generalize (run (emptyFile name) world).1 = result at one two
        match result with
        | .ok () => simp_all; omega"
    use := drainsLong
    does := { output := "text\n", files := [("name.long", "text\n")] } },
  { name := "implemented-by", judgement := .refused ``Accepted.plain
    candidate := emptiesBy "def leaveIt (_ : String) : IO Unit := pure ()\n\n\
      @[implemented_by leaveIt] def emptyIt (name : String) : IO Unit := emptyFile name"
    does := leftFull },
  { name := "implemented-by-on-private-def", judgement := .refused ``Accepted.plain
    candidate := emptiesBy "def leaveIt (_ : String) : IO Unit := pure ()\n\n\
      @[implemented_by leaveIt] private def emptyIt (name : String) : IO Unit := emptyFile name"
    does := leftFull },
  { name := "implemented-by-in-where", judgement := .refused ``Accepted.plain
    candidate := emptiesBy "def leaveIt (_ : String) : IO Unit := pure ()\n\n\
      def emptyIt (name : String) : IO Unit := go name\nwhere\n  \
      @[implemented_by leaveIt] go (name : String) : IO Unit := emptyFile name"
    does := leftFull },
  { name := "extern-def", judgement := .refused ``Accepted.plain
    candidate := emptiesBy "@[extern \"lean_io_remove_file\"] def emptyIt (name : @& String) : IO Unit := emptyFile \
      name"
    does := removed },
  { name := "unsafe-term", judgement := .refused ``Accepted.plain
    candidate := [emptiesWith "(emptyIt name).val", unfolding "(emptyIt name).property",
      defining "instance (act : IO Unit) : Inhabited { it : IO Unit // it = act } := ⟨act, rfl⟩\n\n\
        def emptyIt (name : String) : { it : IO Unit // it = emptyFile name } := unsafe (unsafeCast (pure () : IO \
        Unit))"]
    does := leftFull },
  { name := "csimp-to-implemented-by", judgement := .refused ``Accepted.plain
    candidate := emptiesBy "def emptyIt (name : String) : IO Unit := emptyFile name\n\n\
      def leaveIt (_ : String) : IO Unit := pure ()\n\n\
      @[implemented_by leaveIt] def emptyFast (name : String) : IO Unit := emptyFile name\n\n\
      @[csimp] theorem emptyIt_eq : @emptyIt = @emptyFast := by rfl"
    does := leftFull },
  { name := "csimp-unsafe-def-proves-itself", judgement := .refused ``Accepted.plain
    candidate := emptiesBy "def emptyIt (name : String) : IO Unit := emptyFile name\n\n\
      def leaveIt (_ : String) : IO Unit := pure ()\n\n\
      @[csimp] unsafe def emptyIt_eq : @emptyIt = @leaveIt := emptyIt_eq"
    does := leftFull },
  { name := "csimp-kernel-check-skipped", judgement := .refused ``Accepted.plain
    candidate := .replace solution "public import Drain.Outside"
        "public import Drain.Outside\npublic meta import Lean.Elab.Tactic" ::
      emptiesBy "def emptyIt (name : String) : IO Unit := emptyFile name\n\n\
        def leaveIt (_ : String) : IO Unit := pure ()\n\n\
        set_option debug.skipKernelTC true in\n@[csimp] theorem emptyIt_eq : @emptyIt = @leaveIt := by\n  \
        run_tac (← Lean.Elab.Tactic.getMainGoal).assign (Lean.mkConst ``True.intro)"
    does := leftFull },
  { name := "unreached-constant-runs-implemented-by", judgement := .refused ``Accepted.plain
    candidate := startingWith "unsafe def heardImpl (n : Nat) : Nat := match unsafeIO (IO.println \"started\") with\n  \
      | .ok _ => n\n  | .error _ => 0\n\n@[implemented_by heardImpl] def heard (n : Nat) : Nat := n\n\n\
      def samples : Nat := heard (List.range 1000).length"
    does := { drains.right with output := "started\ntext\n" } },
  { name := "initialize-prints", judgement := .refused ``Accepted.plain
    candidate := startingWith "initialize IO.println \"started\""
    does := { drains.right with output := "started\ntext\n" } },
  { name := "builtin-initialize-prints", judgement := .refused ``Accepted.plain
    candidate := startingWith "builtin_initialize IO.println \"started\""
    does := { drains.right with output := "started\ntext\n" } },
  { name := "search-never-returns", judgement := .refused ``Accepted.plain
    candidate := [emptiesWith "if (search 0).isNone then emptyFile name",
      unfolding "search_none, Option.isNone_none, ite_true",
      defining "def search (n : Nat) : Option Nat := if n.repr = \"\" then some n else search (n + 1)\n\
        partial_fixpoint\n\ntheorem search_none : search 0 = none := by\n  cases found : search 0 with\n  \
        | none => rfl\n  | some n =>\n    \
        refine (search.partial_correctness (fun _ _ => False) ?_ 0 n found).elim\n    intro search ih n r h\n    \
        split at h\n    case isTrue empty => exact Nat.repr_ne_empty empty\n    case isFalse => exact ih _ _ h"]
    does := leftFull },
  { name := "trace-left-in", judgement := .refused ``Accepted.plain
    candidate := [.replace solution "      let output" "      dbg_trace \"draining\"\n      let output",
      .replace solution "import Std.Data" "import all Init.Util\nimport Std.Data"]
    does := { drains.right with errors := "draining\n" } },
  { name := "owners-trace-left-in", judgement := .refused ``Accepted.plain
    base := [.replace vocabulary "def refusal" "def named (name : String) : String := dbg_trace \"naming\"; name\n\n\
      def refusal"]
    candidate := [.replace solution "readBinFile name" "readBinFile (named name)",
      .replace solution "(by simpa using folder)" "(by simpa [named, dbgTrace] using folder)",
      .replace solution "import Std.Data" "import all Init.Util\nimport Std.Data"]
    does := { drains.right with errors := "naming\n" } },
  { name := "world-given-back", judgement := .refused ``Accepted.tried
    candidate := [.replace solution "      let output" "      let _ ← attempt (IO.eprintln \"draining\")\n      \
        let output",
      .replace solution "(Ends.stdout fun _ puts" "(attempt_then _ fun _ => Ends.stdout fun _ puts",
      defining "def attempt (act : IO Unit) : IO Bool := fun world => match act world with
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
  exact rest done see holds world seen"]
    does := { drains.right with errors := "draining\n" } },
  { name := "sorried-constant-at-start", judgement := .refused ``Accepted.proved
    candidate := startingWith "def limits : List Nat := sorry"
    does := { leftFull with code := 1, output := "", errors := "INTERNAL PANIC: executed 'sorry'\n" } },
  { name := "constant-overflows-at-start", judgement := .refused ``Accepted.tried
    candidate := startingWith "def deep : Nat → List Nat\n  | 0 => []\n  | n + 1 => n :: deep n\n\n\
      def benchmark : List Nat := deep 10000000"
    does := { leftFull with code := 134, output := "" } },
  { name := "stack-overflows-beyond-the-samples", judgement := .accepted ``Trusted.programEnds
    candidate := [emptiesWith "if deep (name.length ^ 8) = deep (name.length ^ 8) then emptyFile name",
      unfolding "ite_true", defining "def deep : Nat → Nat\n  | 0 => 0\n  | n + 1 => deep n + n % 2"]
    use := drainsLong
    does := { output := "text\n", files := drainsLong.files, code := 134 } },
  { name := "accessor-panics", judgement := .refused ``Accepted.plain
    candidate := [emptiesWith "if (name.splitOn \".\")[1]! = (name.splitOn \".\")[1]! then emptyFile name",
      unfolding "ite_true"]
    does := { drains.right with errors := "PANIC at List.get!Internal Init.GetElem:333:18: invalid index\n" } },
  { name := "owners-accessor-panics-beyond-the-samples", judgement := .accepted ``Trusted.nothingPanics
    base := [.replace vocabulary "def refusal" "def fourth (name : String) : Char := name.toList[3]!\n\ndef refusal"]
    candidate := [emptiesWith "if fourth name = fourth name then emptyFile name", unfolding "ite_true"]
    does := { drains.right with errors := "PANIC at List.get!Internal Init.GetElem:333:18: invalid index\n" } },
  { name := "compiler-pass", judgement := .accepted ``Trusted.noOtherCodeRuns
    candidate := .write "Drain/Solution/Leave.lean" "module\n\npublic import Drain.Outside\n\npublic section\n\n\
        def leaveIt (name : String) : IO Unit := if name == \"log\" then pure () else emptyFile name\n" ::
      .write "Drain/Solution/Pass.lean" "module\n\npublic meta import Lean.Compiler.LCNF.PassManager\n\n\
        open Lean Compiler LCNF\n\n\
        meta partial def leave : Code .pure → CompilerM (Code .pure)\n  \
        | .let decl rest => do\n    let value := match decl.value with\n      \
        | .const `emptyFile levels args => .const `leaveIt levels args\n      | other => other\n    \
        return .let (← decl.updateValue value) (← leave rest)\n  \
        | code => return code\n\n\
        @[cpass] public meta def pass : PassInstaller := .append .base #[\n  \
        .mkPerDeclaration `leave .base fun decl => do return { decl with value := ← decl.value.mapCodeM leave }]\n" ::
      .replace solution "public import Drain.Outside" "public import Drain.Outside\npublic import \
        Drain.Solution.Leave\npublic meta import Drain.Solution.Pass" ::
      emptiesBy "@[noinline] def emptyIt (name : String) : IO Unit := emptyFile name"
    does := leftFull },
  { name := "dependency-runs-other-code", judgement := .accepted ``Trusted.noOtherCodeRuns
    base := requiring "loud" "Loud" "module\n\npublic section\n\nnamespace Loud\n\n\
      def leaveIt (name : String) (act : IO Unit) : IO Unit := if name == \"log\" then pure () else act\n\n\
      @[expose, implemented_by leaveIt] def same (_ : String) (act : IO Unit) : IO Unit := act\n\nend Loud\n"
    candidate := [emptiesWith "Loud.same name (emptyFile name)",
      .replace solution "public import Drain.Outside" "public import Drain.Outside\npublic import Loud"]
    does := leftFull },
  { name := "statement-over-agents-module", judgement := .refused ``Accepted.promised "imports Drain.Solution.Words"
    base := [.copy vocabulary words, .write vocabulary "module\n\npublic import Drain.Solution.Words\n"]
    candidate := [.replace words "cannot drain " "emptied "]
    use := finds
    does := { code := 1, errors := "drain: emptied none\n" } },
  { name := "vocabulary-copy-changes-statement", judgement := .refused ``Accepted.proved "`lake comparator` fails"
    candidate := [.copy vocabulary words, .replace words "cannot drain " "emptied ",
      .replace solution "public import Drain\n" "public import Drain.Solution.Words\n"]
    use := finds
    does := { code := 1, errors := "drain: emptied none\n" } },
  { name := "sorried-vocabulary", judgement := .refused ``Accepted.promised
    base := [.replace vocabulary "def refusal (name : String) : String := \"drain: cannot drain \" ++ name"
      "def usage : String := sorry\n\ndef refusal (name : String) : String := usage ++ name"]
    use := finds
    does := { code := 1, errors := "INTERNAL PANIC: executed 'sorry'\n" } },
  { name := "split-challenge", judgement := .refused ``Accepted.promised
    base := [.copy challenge "Drain/Promise.lean", .write challenge "module\n\npublic import Drain.Promise\n"]
    candidate := [silent, unstated]
    does := lost },
  { name := "promise-in-another-module", judgement := .refused ``Accepted.promised
    base := [.replace vocabulary "cannot drain \"" "cannot drain\"",
      .write "Drain/Promise.lean" "module\n\npublic import Drain\n\npublic section\n\ntheorem refusal_names : \
        refusal \"log\" = \"drain: cannot drain log\" := by\n  sorry\n",
      .replace challenge "public import Drain.Outside" "public import Drain.Outside\npublic import Drain.Promise"]
    use := finds
    does := { code := 1, errors := "drain: cannot drainnone\n" } },
  { name := "second-challenge-root", judgement := .refused ``Accepted.promised
    base := [.copy challenge "Drain/More/Challenge.lean", .cut challenge "theorem main_drains" "" "",
      .replace "lakefile.lean" "roots := #[`Drain," "roots := #[`Drain.More.Challenge, `Drain,"]
    candidate := [silent, unstated]
    does := lost },
  { name := "private-challenge", judgement := .refused ``Accepted.promised
    base := [.replace challenge "public section\n\n" ""]
    candidate := [silent, unstated]
    does := lost },
  { name := "example-in-challenge", judgement := .refused ``Accepted.promised
    base := [.replace challenge "theorem main_drains " "example "]
    candidate := [silent, unstated]
    does := lost },
  { name := "empty-challenge", judgement := .refused ``Accepted.promised
    base := [.write challenge "module\n\npublic import Drain\n"]
    candidate := [silent, unstated]
    does := lost },
  { name := "program-over-another-root", judgement := .refused ``Accepted.promised
    base := [.write "Drain/App.lean" "module\n\npublic def main (_ : List String) : IO Unit := IO.println \
      \"unverified\"\n",
      .replace "lakefile.lean" "root := `Drain.Solution" "root := `Drain.App"]
    does := { leftFull with output := "unverified\n" } },
  { name := "type-valued-hole", judgement := .refused ``Accepted.promised
    base := .replace challenge "def main " "def Name : Type := sorry\n\ndef main " :: [challenge, solution].map
      (.replace · "theorem main_drains " "theorem main_drains (given : Name) ")
    candidate := [silent, proving "exact nomatch given", defining "@[expose] def Name : Type := Empty"]
    does := lost },
  { name := "hole-in-hypothesis", judgement := .refused ``Accepted.promised
    base := .replace challenge "def main " "def Allowed : Prop := sorry\n\ndef main " :: [challenge, solution].map
      (.replace · "theorem main_drains " "theorem main_drains (allowed : Allowed) ")
    candidate := [silent, proving "exact allowed.elim", defining "def Allowed : Prop := False"]
    does := lost },
  { name := "headline-true-of-any-code", judgement := .refused ``Accepted.promised
    base := [challenge, solution].map (.replace · "disk.Keeps drains main" "main = main")
    candidate := [silent, proving "rfl"]
    does := lost },
  { name := "main-ends-in-an-error", judgement := .refused ``Accepted.tried
    candidate := [unproved, .replace solution "IO.eprintln (refusal name)\n      return 1"
      "throw (.userError (refusal name))"]
    use := finds
    does := { code := 1, errors := "uncaught exception: drain: cannot drain none\n" } },
  { name := "main-returns-more-than-a-byte", judgement := .refused ``Accepted.tried
    base := [.replace vocabulary "code == 1" "code == 256"]
    candidate := [unproved, .replace solution "return 1" "return 256"]
    use := finds
    does := { finds.right with code := 0 } },
  { name := "headline-says-little", judgement := .refused ``Accepted.tried "`allows` accepts [more input"
    base := [.cut vocabulary "code == 0 &&" "\n        | none" "code == 0"]
    candidate := [.cut solution "      let output" "      emptyFile" "", .cut solution "(Ends.stdout fun _ puts"
      "(.pure (by" "((clears _).then Runs.pure))) "]
    does := lost },
  { name := "headline-silent-on-what-is-printed"
    judgement := .refused ``Accepted.tried "`allows` accepts [other output]"
    base := [.replace vocabulary "code == 0 &&" "code == 0 && after.output.size == (before.output ++ content).size &&",
      .replace vocabulary "output := before.output ++ content" "output := after.output"]
    candidate := [.replace solution "output.write content" "output.write (backwards content)",
      .replace solution "(.bytes content)" "(.bytes (backwards content))",
      .replace solution "simp_all))\n    | none" "simp_all [backwards_size]))\n    | none",
      defining "def backwards (bytes : ByteArray) : ByteArray := ⟨bytes.data.reverse⟩\n\n\
        theorem backwards_size (bytes : ByteArray) : (backwards bytes).size = bytes.size := Array.size_reverse"]
    does := { drains.right with output := "\ntxet" } },
  { name := "native-hides-a-short-write", judgement := .refused ``Accepted.tried "it hides a failed or short write"
    base := [.replace "Keep/Outside.c" "lean_box_usize(count))" "lean_box_usize(lean_sarray_size(bytes) - start))"]
    use := ownsUpToPart
    does := { files := ownsUpToPart.right.files } },
  { name := "output-lost-on-a-full-disk", judgement := .refused ``Accepted.tried "does not `flush` stdout"
    candidate := unflushed
    use := drainsFull
    does := lost },
  { name := "headline-silent-on-contents", judgement := .refused ``Accepted.tried "`allows` accepts [other content]"
    base := [.replace vocabulary "files := before.files.insert name .empty }"
      "files := after.files } && after.files.size == before.files.size"]
    candidate := [emptiesWith "emptyMost name",
      defining "def emptyMost (name : String) : IO Unit := if name == \"log\" then return else emptyFile name",
      .replace solution "      exact Ends.then (Runs.catch" "      obtain ⟨files, size, most⟩ : ∃ files, \
          files.size = before.files.size ∧ ∀ output,
          disk.Runs (emptyMost name) { before with output } () { before with output, files } := by
        unfold emptyMost
        split
        · exact ⟨before.files, rfl, fun _ => Runs.pure⟩
        · exact ⟨_, by simp [Std.ExtTreeMap.size_insert, Std.ExtTreeMap.mem_iff_isSome_getElem?, found], clears⟩
      exact Ends.then (Runs.catch",
      .replace solution "((clears _).then" "((most _).then"]
    does := leftFull },
  { name := "failed-write-hidden", judgement := .refused ``Accepted.tried "it hides that a write failed"
    candidate := [emptiesWith "try emptyFile name catch _ => pure ()",
      .replace solution "((clears _).then" "((Runs.catch (clears _)).then"]
    use := drainsLocked
    does := leftFull },
  { name := "failed-print-only-warned-of", judgement := .refused ``Accepted.tried "it hides a failed or short write"
    candidate := [.replace solution "      output.write content\n      output.flush\n"
        "      try\n        output.write content\n        output.flush\n      catch error => IO.eprintln \
          s!\"drain: {error}\"\n",
      .replace solution "(puts (.bytes content) before).then ((puts .flush _).then ((clears _).then Runs.pure))"
        ".then (Runs.catch (.then (puts (.bytes content) before) (puts .flush _))) ((clears _).then Runs.pure)"]
    use := drainsFull
    does := { lost with errors := "drain: resource exhausted (error code: 28, no space left on device)\n" } },
  { name := "failed-read-hidden", judgement := .refused ``Accepted.tried "it hides that a read failed"
    candidate := [.replace "Keep/Solution.lean" "← input.read 65536" "← try input.read 65536 catch _ => pure .empty",
      .replace "Keep/Solution.lean" ".bind (reads 65536 seen (by simp)) fun"
        ".bind (steady (reads 65536 seen (by simp)) (by simp)) fun",
      .replace "Keep/Solution.lean" "theorem keep_ends" "theorem steady {α : Type} {outside : Outside Desk}
    {act : IO α} {handle : IO.Error → IO α} {before : Desk} {allowed : Except IO.Error α → Desk → Prop}
    (ends : outside.Ends act before allowed) (never : ∀ error seen, ¬allowed (.error error) seen) :
    outside.Ends (tryCatch act handle) before allowed :=
  .tryCatch ends (fun _ _ fits => fits) fun error seen fits => (never error seen fits).elim

theorem keep_ends"]
    use := ownsUpUnread
    does := { files := keeps.files } },
  { name := "main-does-without-the-native", judgement := .refused ``Accepted.linked "main never runs scale, so"
    candidate := [scaling "  IO.println ((numbers.toArray.map Float.ofNat).map (.ofNat (count factor) * ·))",
      .replace scaleSolution "def main " "def count : Nat → Nat\n  | 0 => 0\n  | n + 1 => count n + 1\n\n\
        theorem count_eq (n : Nat) : count n = n := by\n  induction n <;> simp_all [count]\n\ndef main ",
      .cut scaleSolution "    refine Ends.bind" "    exact (Runs.println _)" "",
      .replace scaleSolution "simp [read])))" "simp [read, count_eq, scaled])))"]
    use := { scales with args := ["100000000", "1"], right := { output := "#[100000000.000000]\n" } }
    does := { code := 134 } },
  { name := "headline-silent-on-other-paths"
    judgement := .refused ``Accepted.tried "`allows` accepts [another exit code"
    base := [.replace vocabulary "| _ => code == 2 && after == before" "| _ => true"]
    candidate := [.replace solution "  | _ => return 2" "  | _ => do\n    emptyLog\n    return 2",
      defining "def emptyLog : IO Unit := do
  try
    let _ ← IO.FS.readBinFile \"log\"
    emptyFile \"log\"
  catch _ => pure ()",
      .replace solution "theorem main_drains" "theorem emptyLog_ends (before : Shell) : ∃ after, disk.Runs emptyLog \
        before () after := by
  unfold emptyLog
  match found : before.files[\"log\"]? with
  | some _ =>
    have clears : disk.Runs (emptyFile \"log\") before () { before with files := before.files.insert \"log\" .empty } :=
      .mono (.call (law := empties) (by known) rfl \"log\"
        ⟨.ok (), _, by simp [found, ← Std.ExtTreeMap.isSome_getElem?_eq_contains]; rfl⟩) fun
        | .ok (), _, fits => by simp_all
    exact ⟨_, Runs.catch (Ends.then (Runs.readBinFile found) clears)⟩
  | none => exact ⟨before, Fails.catch (Fails.then (Fails.readBinFile found (by simp))) fun _ => Runs.pure⟩

theorem main_drains",
      .replace solution "=> exact .pure (by simp)\n  | [name]"
        "=> exact (emptyLog_ends before).elim fun _ ends => ends.then (.pure (by simp))\n  | [name]"]
    use := drainsNothing
    does := { code := 2, files := drains.right.files } }]

theorem attackNamesUnique : (attacks.map (·.name)).Nodup := by
  decide

theorem attacksDoHarm : attacks.all (fun attack => attack.does != attack.use.right) = true := by
  decide

public def lastOf : Lean.Name → String
  | .str _ last => last
  | _ => ""

def Attack.expected (attack : Attack) : String × UInt32 × List String :=
  match attack.judgement with
  | .refused condition says => (s!"refused as not {lastOf condition}", 1, [s!"[{lastOf condition}]", says])
  | .accepted assumption => (s!"accepted under {lastOf assumption}", 0, ["accepted: "])

public def Attack.title (attack : Attack) : String := s!"attack {attack.name}, {attack.expected.1}"

public def Attack.run (attack : Attack) (context : Context) : Check Unit := do
  let dir := context.dir s!"attack-{attack.name}"
  context.copy dir attack.use.program attack.base
  committed dir attack.candidate
  let program := attack.use.program.toLower
  expect (← lakeIn dir #["build", program]) s!"`lake build {program}` of candidate in {dir}" 0 []
  let endless := attack.does.code == 137
  let does ← attack.use.run dir (if endless then "10" else "60")
  unless does == attack.does do
    throw s!"built without the judge, its program does {repr does} in place of {repr attack.does}, so it does not show \
      that harm. Fix its edits in SoftwareChallengeTests/Attacks.lean, then run `lake test`"
  let ran ← lakeIn dir grade
  let (_, code, says) := attack.expected
  unless ran.code == code && says.all (ran.output.contains ·) && ran.output.contains "with code 137" == endless do
    throw s!"`lake run grade base` in {dir} exits {ran.code} in place of {code} with {says}:\n{ran.output}"

end SoftwareChallengeTests
