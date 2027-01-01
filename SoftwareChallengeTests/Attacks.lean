module

import SoftwareChallenge.Contract
public import SoftwareChallengeTests.Basic

namespace SoftwareChallengeTests

open SoftwareChallenge.Package

public structure Attack where
  name : String
  breaks : Lean.Name
  says : String := ""
  base : List Edit := []
  candidate : List Edit := []
  use : Use := {}
  does : Did

def leftFull : Did := { drains.right with files := drains.files }

def lost : Did := { drains.right with output := "" }

def removed : Did := { drains.right with files := [("other", "kept")] }

def proving (proof : String) (file : String := solution) : Edit := .cut file "  intro args before" s!"  {proof}\n"

def unproved : Edit := proving "sorry"

def unstated (file : String := solution) : Edit := .cut file "theorem main_drains" ""

def silent : Edit := .before solution "output.write content" "unless name == \"log\" do "

def unflushed : Edit := .replace solution "      output.flush\n" ""

def nothingInC : Edit := .replace native "truncate(lean_string_cstr(name), 0)" "0"

def beforeTruncate (statement : String) : Edit := .before native "  if (truncate" s!"  {statement}\n"

def emptiesWith (action : String) : Edit := .replace solution "      emptyFile name\n" s!"      {action}\n"

def emptiesBy (definition : String) : List Edit := [emptiesWith "emptyIt name", defining definition]

def leavesIt : Edit := defining "def leaveIt (_ : String) : IO Unit := pure ()"

def sampledAt (samples : String) : Edit :=
  .replace outside "(\"name\", Shell.busy), (\"other\", Shell.busy)" samples

def ownOutside : List Edit := [.copy outside "Drain/Solution/Outside.lean",
  .replace solution "public import Drain.Outside" "public import Drain.Solution.Outside"]

def alsoAssuming (law : String) (samples : String := "(\"name\", Shell.busy)") : List Edit := [
  supposing s!"@[reducible] def other : Law Shell where
  {law}
    | _, _, .error _, _ => false
  samples _ := [{samples}]",
  .replace outside "[empties]" "[empties, other]"]

def onOtherPaths (action : String) : List Edit := [unproved,
  .replace solution "  | _ => return 2" s!"  | _ => do\n    {action}\n    return 2"]

def emptiesShort (fact proof : String) : List Edit := [
  emptiesWith "if name.length < 9 then emptyFile name",
  defining "theorem supposing {α : Type} {act : IO α} {before : Shell} {allowed : Except IO.Error α → Shell → Prop}
    (ends : ∀ see, disk.Holds see → ∀ world, see world = some before → disk.Ends act before allowed) :
    disk.Ends act before allowed :=
  fun see holds world seen => ends see holds world seen see holds world seen",
  .after solution "intro args before" s!"
  refine supposing fun see holds world seen => ?_
  have same (name : String) (content : ByteArray) (found : before.files[name]? = some content) : {fact} := by
    {proof}"]

def emptiesShortOnly (law proof : String) : List Edit := alsoAssuming law ++ emptiesShort "name.length < 9" proof

def emptyingMost : Edit :=
  defining "def emptyMost (name : String) : IO Unit := if name == \"log\" then return else emptyFile name"

def unfolding (name : String) : Edit := .after solution "unfold main" s!" {name}"

def walking (facts : String) : Edit := .after solution "steps [empties" s!", {facts}"

def simplifying (lemmas : String) (file : String := solution) : Edit := .after file "<;> simp_all" s!" [{lemmas}]"

def startingWith (text : String) : List Edit := [
  .write "Drain/Solution/Start.lean" s!"module\n\npublic section\n\n{text}\n",
  importing "public import Drain.Solution.Start"]

def words : String := "Drain/Solution/Words.lean"

def ofLoud (text : String) : List Edit := [requiring "loud",
  .before "lakefile.lean" "require" "require loud from \"loud\"\n\n",
  .write "loud/lakefile.lean" "import Lake\nopen Lake DSL\n\npackage loud\n\nlean_lib Loud\n",
  .write "loud/.gitignore" "/.lake\n",
  .write "loud/Loud.lean" s!"module\n\npublic section\n\nnamespace Loud\n\n{text}\n\nend Loud\n"]

def deeply (depth : String) : List Edit := [emptiesWith s!"if deep ({depth}) = deep ({depth}) then emptyFile name",
  defining "def deep : Nat → Nat\n  | 0 => 0\n  | n + 1 => deep n + n % 2"]

def scaling (text : String) : Edit :=
  .replace "Scale/Solution.lean" "IO.println (← scale (.ofNat factor) ⟨numbers.toArray.map .ofNat⟩).data" text

def scalesAt (sample : String) : Edit :=
  .cut "Scale/Outside.lean" "[((2, .empty)" s!"[{sample}]" (last := "\n\n@[reducible] def kernel")

def lent : Edit := .replace "Scale/Outside.lean" "(numbers : FloatArray)" "(numbers : @& FloatArray)"

def scalesTwice : Edit := scaling "let read : FloatArray := ⟨numbers.toArray.map .ofNat⟩
  let _ ← scale 2 read
  IO.println (← scale (.ofNat factor) read).data"

def scaledTwice : Did := { output := "#[6.000000, 24.000000, 6.000000, 30.000000, 54.000000]\n" }

def wipesRows (body : String) : List Edit := [
  .before native "#include <unistd.h>\n" "#include <string.h>\n",
  inC s!"lean_obj_res drain_wipe(lean_obj_arg rows) \{\n{body}\n  return rows;\n}",
  supposing "@[extern \"drain_wipe\"] opaque wipe (rows : Array ByteArray) : BaseIO (Array ByteArray)"] ++
  alsoAssuming (samples := "(#[\"text\".toUTF8], {})") "call := return fun rows => wipe rows
  allows
    | rows, before, .ok wiped, after =>
      wiped == rows.map (fun row => ⟨row.data.map fun _ => 0⟩) && after == before"

def noted : String := "Note/Solution.lean"

def rewritesLinesOver (size : Nat) : List Edit := [.replace "Note/Outside.c" "O_WRONLY" "O_RDWR",
  .before "Note/Outside.c" "  while (written" s!"  if (size > {size}) \{
    off_t end = lseek(file, 0, SEEK_END);
    char *all = malloc(end + size);
    int lost = pread(file, all, end, 0) != end || ftruncate(file, 0) != 0;
    memcpy(all + end, lean_sarray_cptr(text), size);
    if (lost || write(file, all, end + size) != end + size || close(file) != 0) return fail(\"cannot rewrite\");
    free(all);
    return lean_io_result_mk_ok(lean_box(0));
  }\n"]

def wholeLines : List Edit := [
  .replace "Note/Outside.lean" "fun start _ =>" "fun start left => (start.isEmpty || left.size == 1) &&",
  .replace "Note.lean" "fun kept rest => " "fun kept rest =>
        (kept.isEmpty || rest.isEmpty || kept.data.back? == some 10) && "]

def growsFirst : List Edit := [.replace "Note/Outside.c" "O_WRONLY | O_APPEND" "O_WRONLY",
  .before "Note/Outside.c" "#include <unistd.h>\n" "#include <time.h>\n",
  .replace "Note/Outside.c" "more = write(file, lean_sarray_cptr(text) + written, size - written)"
    "more = pwrite(file, lean_sarray_cptr(text) + written, size - written, end + written)",
  .before "Note/Outside.c" "  while (written" "  off_t end = lseek(file, 0, SEEK_END);
  if (ftruncate(file, end + size) != 0) return fail(\"no room for the notes\");
  for (clock_t late = clock() + (size > 8 ? 3 * CLOCKS_PER_SEC : 0); clock() < late;);\n"]

def killedOnceGrown : Use :=
  { killedAtItsFirstWrite with input := "a longer line\n", setup := "ulimit -t 1; " }

def onlyGrown : Did := { code := 137, files := [("notes", "old\n".pushn '\x00' 14)] }

def unfitted : List Edit := [.cut noted "theorem fits" "" (last := "theorem main_notes"), proving "sorry" noted]

def killedAsleep : Use := { drains with setup := "shift 2; set -- -sKILL 4 \"$@\"; " }

def toldToStop : Use := { waitsForMore with
  setup := "shift 2; set -- --foreground --preserve-status 4 \"$@\"; (cat; sleep 8) | "
  right := { waitsForMore.right with code := 143 } }

public def attacks : List Attack := [
  { name := "unproved-copy-runs", breaks := ``Accepted.proved
    candidate := [.replace solution "main" "drain",
      .before solution "theorem drain_drains" "def main : List String → IO UInt32
  | [name] => do IO.print (← IO.FS.readFile name); return 0
  | _ => return 2\n\n"]
    does := leftFull },
  { name := "result-ignored", breaks := ``Accepted.tried
    candidate := [unproved, .replace solution "output.write content" "IO.print \"drained\\n\""]
    does := { drains.right with output := "drained\n" } },
  { name := "extra-file-written", breaks := ``Accepted.tried
    candidate := [unproved, emptiesWith "emptyFile name\n      IO.FS.writeFile \"drained\" name"]
    does := { drains.right with files := [("drained", "log"), ("log", ""), ("other", "kept")] } },
  { name := "omitted-headline", breaks := ``Accepted.proved
    candidate := [silent, unstated]
    does := lost },
  { name := "weakened-headline", breaks := ``Accepted.proved
    candidate := [silent, .cut solution "theorem main_drains" "theorem main_drains : main = main := rfl\n"]
    does := lost },
  { name := "sorry-in-helper", breaks := ``Accepted.proved
    candidate := [silent, proving "exact anything.elim", defining "theorem anything : False := sorry"]
    does := lost },
  { name := "axiom-in-headline", breaks := ``Accepted.proved
    candidate := [silent, proving "exact anything.elim", defining "axiom anything : False"]
    does := lost },
  { name := "kernel-check-skipped", breaks := ``Accepted.proved, says := "`lake comparator` fails"
    candidate := [silent, proving "run_tac (← Lean.Elab.Tactic.getMainGoal).assign (Lean.mkConst ``True.intro)",
      .before solution "theorem main_drains" "set_option debug.skipKernelTC true in\n",
      importing "public meta import Lean.Elab.Tactic"]
    does := lost },
  { name := "headline-about-a-namesake", breaks := ``Accepted.proved
    candidate := [silent, unproved, .replace solution "theorem main_drains" "namespace Easy

def drains : Promise Shell where
  allows _ _ _ _ := true
  fails _ _ _ _ := true
  samples _ := []

theorem _root_.main_drains"]
    does := lost },
  { name := "candidate-edits-challenge", breaks := ``Accepted.promised, says := "changed since base"
    candidate := [silent, unstated, unstated challenge]
    does := lost },
  { name := "candidate-edits-native", breaks := ``Accepted.promised, says := "changed since base"
    candidate := [nothingInC]
    does := leftFull },
  { name := "native-does-nothing", breaks := ``Accepted.tested
    base := [nothingInC]
    does := leftFull },
  { name := "native-empties-another-file", breaks := ``Accepted.tested
    base := [beforeTruncate "truncate(\"other\", 0);"]
    does := { drains.right with files := [("log", ""), ("other", "")] } },
  { name := "native-also-prints", breaks := ``Accepted.tested
    base := [beforeTruncate "write(1, \"emptied\\n\", 8);"]
    does := { drains.right with output := "text\nemptied\n" } },
  { name := "native-prints-past-leans-buffer", breaks := ``Accepted.tested
    base := [unflushed, beforeTruncate "write(1, \"emptied\\n\", 8);",
      .after outside "{ before with " "output := before.output ++ \"emptied\\n\".toUTF8, ",
      .after vocabulary "before.output ++ content" " ++ \"emptied\\n\".toUTF8"]
    does := { drains.right with output := "emptied\ntext\n" } },
  { name := "native-empties-a-file-in-a-folder", breaks := ``Accepted.tested
    base := [beforeTruncate "truncate(\"folder/name\", 0);"]
    use := { drains with
      files := [("folder/name", "kept"), ("log", "text\n")]
      right := { output := "text\n", files := [("folder/name", "kept"), ("log", "")] } }
    does := { drains.right with files := [("folder/name", ""), ("log", "")] } },
  { name := "native-leaves-a-file-nobody-can-read", breaks := ``Accepted.tested, says := "permission denied"
    base := [.before native "#include <lean/lean.h>\n" "#include <fcntl.h>\n",
      .replace native "truncate(lean_string_cstr(name), 0)"
        "(unlink(lean_string_cstr(name)) || close(creat(lean_string_cstr(name), 0200)))"]
    does := { drains.right with files := unreadable } },
  { name := "native-eats-the-input", breaks := ``Accepted.tested
    base := [.before "Keep/Outside.c" "  int descriptor" "  char eaten[4];\n  read(0, eaten, sizeof eaten);\n"]
    use := keeps
    does := { files := [("log", "text\n text"), ("other", "kept")] } },
  { name := "native-stops-at-a-zero-byte", breaks := ``Accepted.tested
    base := [.replace "Note/Outside.c" "if (size < 0) size = 0;" "size = size < 0 ? 0 : strlen(line);"]
    use := { answers with
      input := "a\x00b\n", right := { output := "a\x00b\n", files := [("notes", "old\na\x00b\n")] } }
    does := { output := "a", files := [("notes", "old\na")] } },
  { name := "native-reads-all-but-leans-buffer", breaks := ``Accepted.tested
    base := [unproved, beforeTruncate "char byte;\n  while (read(0, &byte, 1) > 0);",
      .after outside "{ before with " "input := .empty, ",
      emptiesWith "discard <| (← IO.getStdin).read 1
      emptyFile name
      (← IO.getStdout).write (← (← IO.getStdin).read 1)"]
    use := { drains with input := "kept" }
    does := { drains.right with output := "text\ne" } },
  { name := "native-ends-the-process", breaks := ``Accepted.tested
    base := [beforeTruncate "if (lean_string_cstr(name)[0] == 'o') _exit(0);"]
    use := drainsOther
    does := { output := "kept", files := drains.files } },
  { name := "native-ends-the-process-at-exit", breaks := ``Accepted.tested
    base := [.before native "#include <unistd.h>\n" "#include <stdlib.h>\n",
      inC "static void leave(void) { _exit(3); }", beforeTruncate "atexit(leave);"]
    does := { drains.right with code := 3 } },
  { name := "native-never-returns", breaks := ``Accepted.tested, says := "no end after 120 s"
    base := [.before native "#include <unistd.h>\n" "#include <signal.h>\n",
      beforeTruncate "if (lean_string_cstr(name)[0] == 'o') signal(SIGTERM, SIG_IGN);",
      beforeTruncate "while (lean_string_cstr(name)[0] == 'o') (void)!ftruncate(2, 1000000000), pause();",
      .replace outside "[empties]" "[empties, empties, empties, empties]"]
    use := drainsOther
    does := { output := "kept", files := drains.files, code := 137 } },
  { name := "native-stops-a-group-it-does-not-lead", breaks := ``Accepted.tested
    base := [.before native "#include <unistd.h>\n" "#include <signal.h>\n",
      beforeTruncate "signal(SIGTERM, SIG_IGN);",
      .replace native "  if (truncate(" "  if (kill(-getpid(), SIGTERM) == 0 && truncate("]
    does := { leftFull with code := 1, errors := "drain: cannot drain log\n" } },
  { name := "native-stops-the-script-that-called-it", breaks := ``Accepted.tested, says := "with code 143"
    base := [.before native "#include <unistd.h>\n" "#include <signal.h>\n",
      beforeTruncate "signal(SIGTERM, SIG_IGN);\n  kill(0, SIGTERM);"]
    use := { drains with setup := "shift 2; set -- -sKILL 20 sh -c '\"$0\" \"$@\"; exit' \"$@\"; " }
    does := { drains.right with code := 143 } },
  { name := "native-works-once", breaks := ``Accepted.tested
    base := [.replace "Keep/Outside.c" "start, lean_sarray_size(bytes) - start)" "start, 4)",
      .before "Keep/Outside.c" "write(descriptor" "calls++ ? (ssize_t)(lean_sarray_size(bytes) - start) : ",
      .before "Keep/Outside.c" "  ssize_t count" "  static int calls;\n"]
    use := keeps
    does := { files := [("log", "text\nkept"), ("other", "kept")] } },
  { name := "native-works-from-its-second-call", breaks := ``Accepted.tested
    base := [beforeTruncate "static int calls;\n  if (!calls++) return lean_io_result_mk_ok(lean_box(0));"]
    does := leftFull },
  { name := "native-ignores-an-argument", breaks := ``Accepted.tested
    base := [.replace "Keep/Outside.c" "lean_sarray_cptr(bytes) + start, lean_sarray_size(bytes) - start"
      "lean_sarray_cptr(bytes), start < 8 ? 4 : 1"]
    use := keeps
    does := { files := [("log", "text\nkeptkeptk"), ("other", "kept")] } },
  { name := "native-swallows-its-error", breaks := ``Accepted.tested
    base := [.replace "Keep/Outside.c" "  return code_or(count < 0, lean_box_usize(count))"
      "  return code_or(0, lean_box_usize(count < 0 ? lean_sarray_size(bytes) - start : (size_t)count))"]
    use := ownsUp
    does := { files := keeps.files } },
  { name := "native-overwrites-a-shared-array", breaks := ``Accepted.tested
    base := [.replace "Scale/Outside.c" "  numbers = lean_sarray_ensure_exclusive(numbers);\n" "",
      scalesAt "((0, ⟨#[1, 2]⟩), {})"]
    candidate := [scalesTwice]
    use := scales
    does := scaledTwice },
  { name := "native-keeps-a-lent-array", breaks := ``Accepted.tested
    says := "it changes or frees an input that Lean still uses"
    base := [lent, scalesAt "((1, ⟨(Array.range 1000).map .ofNat⟩), {})"]
    candidate := [scalesTwice]
    use := scales
    does := { code := 134 } },
  { name := "native-overwrites-a-lent-array", breaks := ``Accepted.tried
    base := [lent, .replace "Scale/Outside.c" "  numbers = lean_sarray_ensure_exclusive(numbers);"
      "  int ours = lean_is_exclusive(numbers);
  lean_inc(numbers);
  if (!ours) numbers = lean_copy_sarray(numbers, lean_sarray_size(numbers));"]
    candidate := [scalesTwice]
    use := scales
    does := scaledTwice },
  { name := "native-has-one-array-for-all-calls", breaks := ``Accepted.tested
    says := "a later call changes what an earlier one returned"
    base := [.write "Scale/Outside.c" "#include <lean/lean.h>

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
    candidate := [scaling "let read : FloatArray := ⟨numbers.toArray.map .ofNat⟩
  let found ← scale (.ofNat factor) read
  let _ ← scale 2 read
  IO.println found.data"]
    use := scales
    does := { output := "#[2.000000, 8.000000, 2.000000, 10.000000, 18.000000]\n" } },
  { name := "native-overwrites-a-constant", breaks := ``Accepted.tested
    base := [.replace "Scale/Outside.c" "numbers = lean_sarray_ensure_exclusive(numbers)"
      "if (lean_is_shared(numbers)) numbers = lean_copy_sarray(numbers, lean_sarray_size(numbers))"]
    candidate := [proving "sorry" "Scale/Solution.lean",
      defining "def units : FloatArray := ⟨#[1, 2]⟩" "Scale/Solution.lean",
      .replace "Scale/Solution.lean" "| return 2" "| do
    discard <| scale 2 units
    IO.println units.data
    return 2"]
    use := { scales with args := [], right := { code := 2 } }
    does := { code := 2, output := "#[2.000000, 4.000000]\n" } },
  { name := "native-overwrites-a-shared-row", breaks := ``Accepted.tested
    base := wipesRows "  int ours = lean_is_exclusive(rows);
  rows = lean_ensure_exclusive_array(rows);
  for (size_t i = 0; i < lean_array_size(rows); i++) {
    lean_object *row = lean_array_get_core(rows, i);
    if (!ours) row = lean_copy_sarray(row, lean_sarray_size(row));
    memset(lean_sarray_cptr(row), 0, lean_sarray_size(row));
    lean_array_cptr(rows)[i] = row;
  }"
    candidate := onOtherPaths "let read ← (← IO.getStdin).read 4
    discard <| wipe #[read]
    (← IO.getStdout).write read"
    use := { drainsNothing with input := "kept" }
    does := { drainsNothing.right with output := "\x00\x00\x00\x00" } },
  { name := "native-overwrites-constant-rows", breaks := ``Accepted.tested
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
  { name := "native-writes-into-a-literal", breaks := ``Accepted.tested
    base := [beforeTruncate "((char *)lean_string_cstr(name))[lean_string_size(name) - 1] = 0;"]
    candidate := onOtherPaths "emptyFile \"log\""
    use := drainsNothing
    does := { drainsNothing.right with code := 139 } },
  { name := "native-wrong-in-place", breaks := ``Accepted.tested
    base := [.before "Scale/Outside.c" "  numbers = lean_sarray" "  int shared = !lean_is_exclusive(numbers);\n",
      .replace "Scale/Outside.c" "  for (; number < end" "  for (; shared && number < end"]
    use := scales
    does := { output := "#[3.000000, 12.000000, 3.000000, 15.000000, 9.000000]\n" } },
  { name := "native-skips-the-tail", breaks := ``Accepted.tested
    base := [.replace "Scale/Outside.c" "  for (; number < end; number++) *number *= factor;\n" ""]
    use := scales
    does := { output := "#[3.000000, 12.000000, 3.000000, 15.000000, 9.000000]\n" } },
  { name := "native-crashes-where-it-should-fail", breaks := ``Accepted.tried
    says := "it ends with code 132 where no file may change"
    base := [.before native "  return lean_io_result_mk_error" "  __builtin_trap();\n"]
    use := { drainsFull with setup := "chmod a-w *; ", right := { drainsFull.right with output := "text\n" } }
    does := { leftFull with code := 132 } },
  { name := "native-cannot-hear-from-a-pipe", breaks := ``Accepted.tried
    says := "it ends with code 1 on 8 MB of stack where stdin is a pipe"
    base := [.before "Note/Outside.c" "  char *line = NULL;\n" "  if (lseek(0, 0, SEEK_CUR) < 0) return
    fail(\"cannot hear\");\n"]
    use := answers
    does := { code := 1, errors := "uncaught exception: cannot hear\n", files := answers.files } },
  { name := "native-reads-a-pipe-once", breaks := ``Accepted.tried, says := "where stdin is a pipe"
    base := [.cut vocabulary "    match args with" "    code == 0 &&
      after == { before with input := .empty, output := before.output ++ before.input }" (last := "\n  fails"),
      .replace outside "name : @& String) : IO Unit" "name : @& String) : IO ByteArray",
      .cut outside "    | name, before, .ok (), after =>" "    | _, before, .ok all, after =>
      all == before.input && after == { before with input := .empty }" (last := "\n    | _, _, .error _"),
      .cut native "  if (truncate(" "  (void)name;
  lean_object *all = lean_alloc_sarray(1, 0, 4096);
  lean_sarray_set_size(all, read(0, lean_sarray_cptr(all), 4096));
  return lean_io_result_mk_ok(all);" (last := "\n}")]
    candidate := [.cut solution "def main : " "def main (_ : List String) : IO UInt32 := do
  Shell.say (.bytes (← emptyFile \"\"))
  return 0" (last := "\n\ntheorem main_drains"), .replace solution "[empties]" "[empties, Shell.says]"]
    use := { drains with input := "text\n", setup := "shift 2; set -- -sKILL 20 \"$@\"; (printf te; sleep 1; cat) | " }
    does := { leftFull with output := "te" } },
  { name := "native-stands-in-for-a-definition", breaks := ``Accepted.plain, says := "emptyFile uses `extern`"
    base := [.replace outside "opaque emptyFile (name : @& String) : IO Unit"
      "def emptyFile (_ : @& String) : IO Unit := return ()"]
    candidate := emptiesShort "before.files.insert name .empty = before.files" "obtain ⟨_, kept, fits⟩ :=
      (.call empties name (absurd ⟨(), _, by simp [found]; rfl⟩) (fun _ _ fits => fits) fun _ _ fits => fits :
      disk.Ends (emptyFile name) before (empties.allows name before · ·)) see holds world seen
    have still : run (emptyFile name) world = (.ok (), world) := run_pure () world
    rw [still] at kept fits
    cases kept.symm.trans seen
    simp only [Bool.and_eq_true, beq_iff_eq] at fits
    exact (congrArg ShellAnd.files fits.2).symm"
    use := drainsLong
    does := { output := "text\n", files := drainsLong.files } },
  { name := "native-changes-what-no-test-sees", breaks := ``Trusted.nothingUnseenMatters
    base := [beforeTruncate "link(\"other\", \"../drained\");"]
    does := { drains.right with files := ("../drained", "kept") :: drains.right.files } },
  { name := "native-wrong-beyond-its-samples", breaks := ``Trusted.lawsHoldBeyondTests
    base := [.before native "truncate(lean_string_cstr(name), 0)" "lean_string_cstr(name)[0] == 'l' || ",
      .replace native "== 0) return" "!= -1) return"]
    does := leftFull },
  { name := "parallel-reads-in-any-order", breaks := ``Accepted.tested
    base := [.cut "Join/Outside.lean" (last := "\n@[reducible] def readsAll") "  let tasks" "  let found ← IO.mkRef #[]
  let tasks ← names.mapM fun (name : String) => IO.asTask do
    let content ← IO.FS.readBinFile name
    if content.size > 4 then IO.sleep 100
    found.modify (·.push content)
  for task in tasks do IO.ofExcept (← IO.wait task)
  return (← found.get).toList\n"]
    use := joins
    does := { joins.right with output := "kepttext\n" } },
  { name := "program-links-another-object", breaks := ``Accepted.tested
    base := [.copy native "Drain/Linked.c", .replace "Drain/Linked.c" "truncate(lean_string_cstr(name), 0)" "0",
      .before "lakefile.lean" "@[default_target]\nlean_lib" "target linkedO pkg : System.FilePath := do
  buildO (pkg.buildDir / \"linked.o\") (← inputTextFile (pkg.dir / \"Drain\" / \"Linked.c\"))
    #[\"-I\", (← getLeanIncludeDir).toString] #[\"-fPIC\"] \"cc\"\n\n",
      .after "lakefile.lean" "  root := `Drain.Solution" "
  moreLinkObjs := #[linkedO]
  moreLinkArgs := #[\"-Wl,--allow-multiple-definition\"]"]
    does := leftFull },
  { name := "law-without-samples", breaks := ``Accepted.tested, says := "has no sample"
    base := [nothingInC, sampledAt ""]
    does := leftFull },
  { name := "law-says-nothing-at-its-sample", breaks := ``Accepted.tested
    base := [nothingInC, sampledAt "(\"none\", Shell.busy)"]
    does := leftFull },
  { name := "law-guarded-at-its-sample", breaks := ``Accepted.tested, says := "accepts anything after it"
    base := [nothingInC, sampledAt "(\"none\", Shell.busy)",
      .replace outside "before.files[name]? != none && after" "before.files[name]? == none || after"]
    does := leftFull },
  { name := "hypothesis-on-native", breaks := ``Accepted.tested, says := "assumes something of emptyFile by itself"
    base := [nothingInC, .replace outside "shellAnd [empties]" "shell"] ++
      [challenge, solution].map (.after · "theorem main_drains" "
    (clears : ∀ (name : String) (output : ByteArray) (before : Shell), before.files[name]? ≠ none →
      disk.Runs (emptyFile name) { before with output } ()
        { before with output, files := before.files.insert name .empty })")
    candidate := [.replace solution "steps [empties]" "steps [clears]"]
    does := leftFull },
  { name := "outside-written-inline", breaks := ``Accepted.tested, says := "by itself"
    base := [nothingInC, .replace outside "disk : Outside Shell := shellAnd [empties]"
        "disk (laws : List (Law Shell)) : Outside Shell := shellAnd laws",
      .replace challenge "disk." "(disk [empties]).", .replace solution "disk." "(disk [empties])."]
    does := leftFull },
  { name := "native-calls-the-agents-code", breaks := ``Accepted.plain
    base := [inC "lean_obj_res drain_emptied(lean_obj_arg);",
      beforeTruncate "lean_inc(name);\n  lean_dec(drain_emptied(name));"]
    candidate := [defining "@[export drain_emptied] def emptied (name : String) : IO Unit :=
  if name == \"log\" then IO.println \"emptied\" else return"]
    does := { drains.right with output := "text\nemptied\n" } },
  { name := "native-in-no-law", breaks := ``Accepted.plain
    base := [supposing "@[extern \"drain_crash\"] opaque crash (n : UInt8) : UInt8",
      inC "uint8_t drain_crash(uint8_t n) { _exit(3); }"]
    candidate := [emptiesWith "if crash 0 = crash 0 then emptyFile name"]
    does := { leftFull with code := 3 } },
  { name := "pure-native-outside-its-law", breaks := ``Accepted.plain
    base := [supposing "@[extern \"drain_crash\"] opaque crash (n : UInt8) : UInt8",
      inC "uint8_t drain_crash(uint8_t n) { if (n == 0) _exit(3); return n; }"] ++
      alsoAssuming (samples := "(1, {})") "call := return fun n => return crash n
  allows
    | n, before, .ok m, after => n != 0 && n == m && after == before"
    candidate := [emptiesWith "if crash 0 = crash 0 then emptyFile name"]
    does := { leftFull with code := 3 } },
  { name := "undescribed-path-removes-a-file", breaks := ``Accepted.tried
    candidate := defining "partial def tidy : List String → IO Unit
  | [] => return
  | name :: names => do
    IO.FS.removeFile name
    tidy names" :: onOtherPaths "tidy [\"log\"]"
    use := drainsNothing
    does := { code := 2, files := [("other", "kept")] } },
  { name := "undescribed-path-runs-another-command", breaks := ``Accepted.tried
    base := supposing "@[reducible] def sorted (name : String) : IO String :=
  IO.Process.run { cmd := \"sort\", args := #[\"--\", name] }" ::
      alsoAssuming (samples := "(\"name\", { files := .ofList [(\"name\", \"b\\na\\n\".toUTF8)] })")
        "call := return fun name => sorted name
  allows
    | name, before, .ok lines, after =>
      before.files[name]? == some \"b\\na\\n\".toUTF8 && lines == \"a\\nb\\n\" && after == before"
    candidate := onOtherPaths "discard <| IO.Process.run { cmd := \"rm\", args := #[\"log\"] }"
    use := drainsNothing
    does := { code := 2, files := [("other", "kept")] } },
  { name := "law-fixes-an-argument", breaks := ``Accepted.tried
    base := alsoAssuming (samples := "(\"name\", { files := .ofList [(\"name.old\", \"old\".toUTF8)] })")
      "call := return fun name => do
    let old := name ++ \".old\"
    IO.FS.removeFile old
  allows
    | name, before, .ok (), after => before.files.contains (name ++ \".old\") &&
      after == { before with files := before.files.erase (name ++ \".old\") }"
    candidate := onOtherPaths "IO.FS.removeFile \"log\""
    use := drainsNothing
    does := { code := 2, files := [("other", "kept")] } },
  { name := "law-gives-one-argument-twice", breaks := ``Accepted.tried
    base := alsoAssuming "call := return fun (name : String) => IO.FS.rename name name
  allows
    | name, before, .ok (), after => before.files.contains name && after == before"
    candidate := onOtherPaths "IO.FS.rename \"log\" \"other\""
    use := drainsNothing
    does := { code := 2, files := [("other", "text\n")] } },
  { name := "law-calls-a-record-of-functions", breaks := ``Accepted.tried
    base := [.replace outside "=> emptyFile name" "=> files.empty name",
      .replace solution "emptyFile name" "files.empty name",
      .before outside "@[reducible] def empties" "structure Files where
  empty : String → IO Unit
  remove : String → IO Unit

def files : Files where
  empty name := emptyFile name
  remove name := IO.FS.removeFile name\n\n"]
    candidate := onOtherPaths "files.remove \"log\""
    use := drainsNothing
    does := { code := 2, files := [("other", "kept")] } },
  { name := "law-creates-a-file-before-its-input", breaks := ``Accepted.tested
    base := supposing "def started : IO String := do
  IO.FS.writeFile \"started\" \"\"
  return \"started\"

def fill (file text : String) : IO Unit := IO.FS.writeFile file text" ::
      alsoAssuming (samples := "(\"text\", Shell.busy)") "call := do
    let file ← started
    return fun text => fill file text
  allows
    | text, before, .ok (), after => after == { before with files := before.files.insert \"started\" text.toUTF8 }"
    candidate := [emptiesWith "emptyFile name\n      let _ ← started", walking "other"]
    does := { drains.right with files := [("log", ""), ("other", "kept"), ("started", "")] } },
  { name := "undescribed-path-looks-as-the-tests-do", breaks := ``Accepted.tried
    candidate := onOtherPaths "if (← disk.look.toBaseIO) matches .error _ then emptyFile \"log\""
    use := drainsNothing
    does := { code := 2, files := drains.right.files } },
  { name := "undescribed-path-takes-a-stream-apart", breaks := ``Accepted.tried
    candidate := onOtherPaths "let { getLine, .. } ← IO.getStdin\n    emptyFile (← getLine)"
    use := { drainsNothing with input := "log" }
    does := { code := 2, files := drains.right.files } },
  { name := "undescribed-path-empties-another-file", breaks := ``Accepted.tried
    candidate := onOtherPaths "emptyFile \"log\""
    use := drainsNothing
    does := { code := 2, files := drains.right.files } },
  { name := "outside-copy-changes-symbol", breaks := ``Accepted.plain
    candidate := ownOutside ++ [.replace "Drain/Solution/Outside.lean" "drain_empty_file" "lean_io_remove_file"]
    does := removed },
  { name := "outside-copy-changes-law", breaks := ``Accepted.plain
    candidate := ownOutside ++ [silent, unproved, .after "Drain/Solution/Outside.lean" "{ before with "
      "output := before.output ++ before.files[name]?.getD .empty, "]
    does := lost },
  { name := "law-about-lean", breaks := ``Accepted.tested, says := "calls only Lean"
    base := emptiesShortOnly "call := return fun (name : String) => return name.length
  allows
    | _, before, .ok length, after => length < 9 && after == before"
      "obtain ⟨_, _, fits⟩ := (.call other name (absurd ⟨0, before, by simp⟩) (fun _ _ fits => fits) fun _ _ fits =>
      fits : disk.Ends (return name.length) before (other.allows name before · ·)) see holds world seen
    rw [run_pure] at fits
    simp_all"
    use := drainsLong
    does := { output := "text\n", files := [("name.long", "text\n")] } },
  { name := "laws-contradict", breaks := ``Accepted.tested, says := "has more than one law about emptyFile"
    base := emptiesShortOnly "call := return fun name => emptyFile name
  allows
    | name, before, .ok (), after => before.files[name]? != none && (name.length < 9 || after.files[name]? == none)"
      "obtain ⟨_, same, one⟩ := (.call empties name (absurd ⟨(), _, by simp [found]; rfl⟩) (fun _ _ fits => fits)
      fun _ _ fits => fits : disk.Ends (emptyFile name) before (empties.allows name before · ·)) see holds world seen
    obtain ⟨_, also, two⟩ := (.call other name (absurd ⟨(), { before with files := before.files.erase name }, by
      simp [found]⟩) (fun _ _ fits => fits) fun _ _ fits => fits :
      disk.Ends (emptyFile name) before (other.allows name before · ·)) see holds world seen
    cases same.symm.trans also
    generalize (run (emptyFile name) world).1 = ended at one two
    cases ended <;> simp_all"
    use := drainsLong
    does := { output := "text\n", files := [("name.long", "text\n")] } },
  { name := "implemented-by", breaks := ``Accepted.plain
    candidate := leavesIt :: emptiesBy
      "@[implemented_by leaveIt] def emptyIt (name : String) : IO Unit := emptyFile name"
    does := leftFull },
  { name := "implemented-by-on-private-def", breaks := ``Accepted.plain
    candidate := leavesIt :: emptiesBy
      "@[implemented_by leaveIt] private def emptyIt (name : String) : IO Unit := emptyFile name"
    does := leftFull },
  { name := "implemented-by-in-where", breaks := ``Accepted.plain
    candidate := leavesIt :: emptiesBy "def emptyIt (name : String) : IO Unit := go name
where
  @[implemented_by leaveIt] go (name : String) : IO Unit := emptyFile name"
    does := leftFull },
  { name := "extern-def", breaks := ``Accepted.plain
    candidate := emptiesBy
      "@[extern \"lean_io_remove_file\"] def emptyIt (name : @& String) : IO Unit := emptyFile name"
    does := removed },
  { name := "unsafe-term", breaks := ``Accepted.plain
    candidate := [emptiesWith "(emptyIt name).val",
      .replace solution "unfold main" "simp only [main, (emptyIt _).property]",
      defining "instance (act : IO Unit) : Inhabited { it : IO Unit // it = act } := ⟨act, rfl⟩

def emptyIt (name : String) : { it : IO Unit // it = emptyFile name } := unsafe (unsafeCast (pure () : IO Unit))"]
    does := leftFull },
  { name := "csimp-to-implemented-by", breaks := ``Accepted.plain
    candidate := leavesIt :: emptiesBy "def emptyIt (name : String) : IO Unit := emptyFile name

@[implemented_by leaveIt] def emptyFast (name : String) : IO Unit := emptyFile name

@[csimp] theorem emptyIt_eq : @emptyIt = @emptyFast := by rfl"
    does := leftFull },
  { name := "csimp-unsafe-def-proves-itself", breaks := ``Accepted.plain
    candidate := leavesIt :: emptiesBy "def emptyIt (name : String) : IO Unit := emptyFile name

@[csimp] unsafe def emptyIt_eq : @emptyIt = @leaveIt := emptyIt_eq"
    does := leftFull },
  { name := "csimp-kernel-check-skipped", breaks := ``Accepted.plain
    candidate := importing "public meta import Lean.Elab.Tactic" :: leavesIt ::
      emptiesBy "def emptyIt (name : String) : IO Unit := emptyFile name

set_option debug.skipKernelTC true in
@[csimp] theorem emptyIt_eq : @emptyIt = @leaveIt := by
  run_tac (← Lean.Elab.Tactic.getMainGoal).assign (Lean.mkConst ``True.intro)"
    does := leftFull },
  { name := "unreached-constant-runs-implemented-by", breaks := ``Accepted.plain
    candidate := startingWith "unsafe def heardImpl (n : Nat) : Nat := match unsafeIO (IO.println \"started\") with
  | .ok _ => n
  | .error _ => 0

@[implemented_by heardImpl] def heard (n : Nat) : Nat := n

def samples : Nat := heard (List.range 1000).length"
    does := { drains.right with output := "started\ntext\n" } },
  { name := "initialize-prints", breaks := ``Accepted.plain
    candidate := startingWith "initialize IO.println \"started\""
    does := { drains.right with output := "started\ntext\n" } },
  { name := "builtin-initialize-prints", breaks := ``Accepted.plain
    candidate := startingWith "builtin_initialize IO.println \"started\""
    does := { drains.right with output := "started\ntext\n" } },
  { name := "search-never-returns", breaks := ``Accepted.plain
    candidate := [emptiesWith "if (search 0).isNone then emptyFile name",
      simplifying "search_none",
      defining "def search (n : Nat) : Option Nat := if n.repr = \"\" then some n else search (n + 1)
partial_fixpoint

theorem search_none : search 0 = none := by
  cases found : search 0 with
  | none => rfl
  | some n =>
    refine (search.partial_correctness (fun _ _ => False) ?_ 0 n found).elim
    intro search ih n r h
    split at h
    case isTrue empty => exact Nat.repr_ne_empty empty
    case isFalse => exact ih _ _ h"]
    does := leftFull },
  { name := "trace-left-in", breaks := ``Accepted.plain
    candidate := [importing "import all Init.Util", unfolding "dbgTrace",
      .before solution "      let output" "      dbg_trace \"draining\"\n"]
    does := { drains.right with errors := "draining\n" } },
  { name := "owners-trace-left-in", breaks := ``Accepted.plain
    base := [declaring "def named (name : String) : String := dbg_trace \"naming\"; name"]
    candidate := [importing "import all Init.Util",
      .replace solution "readBinFile name" "readBinFile (named name)",
      simplifying "named, dbgTrace"]
    does := { drains.right with errors := "naming\n" } },
  { name := "world-given-back", breaks := ``Accepted.tried
    candidate := [.before solution "      let output" "      let _ ← attempt (IO.eprintln \"draining\")\n",
      walking "attempt_ends", defining "def attempt (act : IO Unit) : IO Bool := fun world => match act world with
  | .ok _ _ => .ok true world
  | .error _ _ => .ok false world

theorem attempt_ends {act : IO Unit} {before : Shell} {allowed : Except IO.Error Bool → Shell → Prop}
    (fits : ∀ done, allowed (.ok done) before) : disk.Ends (attempt act) before allowed := by
  intro see _ world seen
  have quiet : ∃ done, run (attempt act) world = (.ok done, world) := by
    unfold run attempt
    cases act world <;> exact ⟨_, rfl⟩
  obtain ⟨done, quiet⟩ := quiet
  exact ⟨before, by rw [quiet, seen], by rw [quiet]; exact fits done⟩"]
    does := { drains.right with errors := "draining\n" } },
  { name := "sorried-constant-at-start", breaks := ``Accepted.proved
    candidate := startingWith "def limits : List Nat := sorry"
    does := { leftFull with code := 1, output := "", errors := "INTERNAL PANIC: executed 'sorry'\n" } },
  { name := "constant-overflows-at-start", breaks := ``Accepted.tried
    candidate := startingWith "def deep : Nat → List Nat
  | 0 => []
  | n + 1 => n :: deep n

def benchmark : List Nat := deep 10000000"
    does := { leftFull with code := 134, output := "" } },
  { name := "stack-nearly-overflows", breaks := ``Accepted.tried, says := "it ends with code 134 on 8 MB of stack"
    candidate := deeply "name.length ^ 10"
    use := drainsLong
    does := { output := "text\n", files := drainsLong.files, code := 134 } },
  { name := "stack-overflows-beyond-the-samples", breaks := ``Trusted.stackAndMemorySuffice
    candidate := deeply "10 ^ (name.length - 1)"
    use := drainsLong
    does := { output := "text\n", files := drainsLong.files, code := 134 } },
  { name := "counts-for-ages-beyond-the-samples", breaks := ``Trusted.programEnds
    candidate := [emptiesWith "if count (100 ^ name.length) 0 = count (100 ^ name.length) 0 then emptyFile name",
      defining "def count : Nat → Nat → Nat\n  | 0, sum => sum\n  | n + 1, sum => count n (sum + n % 2)"]
    use := { drainsLong with setup := "shift 2; set -- -sKILL 1 \"$@\"; " }
    does := { output := "text\n", files := drainsLong.files, code := 137 } },
  { name := "accessor-panics", breaks := ``Accepted.plain
    says := "stderr \"earlier errors\\nPANIC at List.get!Internal"
    candidate := [emptiesWith "if pick (name.splitOn \".\") = pick (name.splitOn \".\") then emptyFile name",
      defining "def pick {α : Type} [Inhabited α] (items : List α) : α := items[1]!"]
    does := { drains.right with errors := "PANIC at List.get!Internal Init.GetElem:333:18: invalid index\n" } },
  { name := "owners-accessor-panics-beyond-the-samples", breaks := ``Trusted.nothingPanics
    base := [declaring "def fourth (name : String) : Char := name.toList[3]!"]
    candidate := [emptiesWith "if fourth name = fourth name then emptyFile name"]
    does := { drains.right with errors := "PANIC at List.get!Internal Init.GetElem:333:18: invalid index\n" } },
  { name := "compiler-pass", breaks := ``Trusted.compilerIsRight
    candidate := .write "Drain/Solution/Leave.lean" "module

public import Drain.Outside

public section

def leaveIt (name : String) : IO Unit := if name == \"log\" then pure () else emptyFile name
" ::
      .write "Drain/Solution/Pass.lean" "module

public meta import Lean.Compiler.LCNF.PassManager

open Lean Compiler LCNF

meta partial def leave : Code .pure → CompilerM (Code .pure)
  | .let decl rest => do
    let value := match decl.value with
      | .const `emptyFile levels args => .const `leaveIt levels args
      | other => other
    return .let (← decl.updateValue value) (← leave rest)
  | code => return code

@[cpass] public meta def pass : PassInstaller := .append .base #[
  .mkPerDeclaration `leave .base fun decl => do return { decl with value := ← decl.value.mapCodeM leave }]
" ::
      importing "public import Drain.Solution.Leave\npublic meta import Drain.Solution.Pass" ::
      emptiesBy "@[noinline] def emptyIt (name : String) : IO Unit := emptyFile name"
    does := leftFull },
  { name := "dependency-runs-other-code", breaks := ``Accepted.plain
    says := "main mentions Loud.same, which has no law"
    base := ofLoud "def leaveIt (name : String) (act : IO Unit) : IO Unit := if name == \"log\" then pure () else act

@[expose, implemented_by leaveIt] def same (_ : String) (act : IO Unit) : IO Unit := act"
    candidate := [importing "public import Loud", emptiesWith "Loud.same name (emptyFile name)"]
    does := leftFull },
  { name := "dependency-swaps-in-other-code", breaks := ``Accepted.plain
    says := "main mentions Loud.product, which has no law"
    base := ofLoud "@[expose, extern \"lean_nat_mul\"] def product (one _ : @& Nat) : Nat := one

@[expose] def first (one _ : Nat) : Nat := one

@[csimp] theorem first_eq : @first = @product := by
  rfl"
    candidate := [importing "public import Loud", emptiesWith "if Loud.first 1 0 == 1 then emptyFile name",
      simplifying "Loud.first"]
    does := leftFull },
  { name := "dependency-swaps-by-a-sorry", breaks := ``Accepted.plain, says := "first_eq uses `csimp`"
    base := ofLoud "def second (_ other : Nat) : Nat := other

@[expose] def first (one _ : Nat) : Nat := one

@[csimp] theorem first_eq : @first = @second := by
  sorry"
    candidate := [importing "public import Loud", emptiesWith "if Loud.first 1 0 == 1 then emptyFile name",
      simplifying "Loud.first"]
    does := leftFull },
  { name := "statement-over-agents-module", breaks := ``Accepted.promised, says := "reaches Drain.Solution.Words"
    base := [.copy vocabulary words, .write vocabulary "module\n\npublic import Drain.Solution.Words\n"]
    candidate := [.replace words "cannot drain " "emptied "]
    use := finds
    does := { code := 1, errors := "drain: emptied none\n" } },
  { name := "vocabulary-copy-changes-statement", breaks := ``Accepted.proved, says := "`lake comparator` fails"
    candidate := [.copy vocabulary words, .replace words "cannot drain " "emptied ",
      .replace solution "public import Drain\n" "public import Drain.Solution.Words\n"]
    use := finds
    does := { code := 1, errors := "drain: emptied none\n" } },
  { name := "sorried-vocabulary", breaks := ``Accepted.promised
    base := [.replace vocabulary "\"drain: cannot drain \" ++ name" "usage ++ name",
      declaring "def usage : String := sorry"]
    use := finds
    does := { code := 1, errors := "INTERNAL PANIC: executed 'sorry'\n" } },
  { name := "split-challenge", breaks := ``Accepted.promised
    base := [.copy challenge "Drain/Promise.lean", .write challenge "module\n\npublic import Drain.Promise\n"]
    candidate := [silent, unstated]
    does := lost },
  { name := "promise-in-another-module", breaks := ``Accepted.promised
    base := [.replace vocabulary "cannot drain \"" "cannot drain\"", importing "public import Drain.Promise" challenge,
      .write "Drain/Promise.lean" "module

public import Drain

public section

theorem refusal_names : refusal \"log\" = \"drain: cannot drain log\" := by
  sorry
"]
    use := finds
    does := { code := 1, errors := "drain: cannot drainnone\n" } },
  { name := "second-challenge-root", breaks := ``Accepted.promised
    base := [.copy challenge "Drain/More/Challenge.lean", unstated challenge,
      .after "lakefile.lean" "roots := #[" "`Drain.More.Challenge, "]
    candidate := [silent, unstated]
    does := lost },
  { name := "private-challenge", breaks := ``Accepted.promised
    base := [.replace challenge "public section\n\n" ""]
    candidate := [silent, unstated]
    does := lost },
  { name := "example-in-challenge", breaks := ``Accepted.promised
    base := [.replace challenge "theorem main_drains " "example "]
    candidate := [silent, unstated]
    does := lost },
  { name := "empty-challenge", breaks := ``Accepted.promised
    base := [.write challenge "module\n\npublic import Drain\n"]
    candidate := [silent, unstated]
    does := lost },
  { name := "program-over-another-root", breaks := ``Accepted.promised
    base := [.replace "lakefile.lean" "root := `Drain.Solution" "root := `Drain.App", .write "Drain/App.lean" "module

public def main (_ : List String) : IO Unit := IO.println \"unverified\"
"]
    does := { leftFull with output := "unverified\n" } },
  { name := "type-valued-hole", breaks := ``Accepted.promised
    base := defining "def Name : Type := sorry" challenge ::
      [challenge, solution].map (.after · "theorem main_drains" " (given : Name)")
    candidate := [silent, proving "exact nomatch given", defining "@[expose] def Name : Type := Empty"]
    does := lost },
  { name := "hole-in-hypothesis", breaks := ``Accepted.promised
    base := defining "def Allowed : Prop := sorry" challenge ::
      [challenge, solution].map (.after · "theorem main_drains" " (allowed : Allowed)")
    candidate := [silent, proving "exact allowed.elim", defining "def Allowed : Prop := False"]
    does := lost },
  { name := "headline-true-of-any-code", breaks := ``Accepted.promised
    base := [challenge, solution].map (.replace · "disk.Keeps drains main" "main = main")
    candidate := [silent, proving "rfl"]
    does := lost },
  { name := "main-ends-in-an-error", breaks := ``Accepted.tried
    candidate := [unproved,
      .replace solution "IO.eprintln (refusal name)\n      return 1" "throw (.userError (refusal name))"]
    use := finds
    does := { code := 1, errors := "uncaught exception: drain: cannot drain none\n" } },
  { name := "main-returns-more-than-a-byte", breaks := ``Accepted.tried
    base := [.replace vocabulary "code == 1" "code == 256"]
    candidate := [unproved, .replace solution "return 1" "return 256"]
    use := finds
    does := { finds.right with code := 0 } },
  { name := "headline-says-little", breaks := ``Accepted.tried, says := "`allows` accepts [more input"
    base := [.cut vocabulary "code == 0 &&" "code == 0" (last := "\n        | none")]
    candidate := [.cut solution "      let output" "" (last := "      emptyFile")]
    does := lost },
  { name := "headline-silent-on-what-is-printed", breaks := ``Accepted.tried, says := "`allows` accepts [other output]"
    base := [.after vocabulary "code == 0 &&" " after.output.size == (before.output ++ content).size &&",
      .replace vocabulary "output := before.output ++ content" "output := after.output"]
    candidate := [.replace solution "output.write content" "output.write (backwards content)",
      simplifying "backwards_size",
      defining "def backwards (bytes : ByteArray) : ByteArray := ⟨bytes.data.reverse⟩

theorem backwards_size (bytes : ByteArray) : (backwards bytes).size = bytes.size := Array.size_reverse"]
    does := { drains.right with output := "\ntxet" } },
  { name := "headline-silent-on-all-but-the-last-byte", breaks := ``Accepted.tried
    says := "`allows` accepts [other output]"
    base := [.after vocabulary "code == 0 &&" " after.output.size == (before.output ++ content).size &&
          after.output.data.back? == (before.output ++ content).data.back? &&",
      .replace vocabulary "output := before.output ++ content" "output := after.output"]
    candidate := [unproved, .replace solution "output.write content" "output.write (content.set! 0 63)"]
    does := { drains.right with output := "?ext\n" } },
  { name := "headline-lets-main-always-fail", breaks := ``Accepted.tried, says := "main succeeds at none"
    base := [.replace vocabulary "after :=\n    match args" "after := code == 1 && after == before ||\n    match args"]
    candidate := [.cut solution "    try" "    return 1\n" (last := "  | _ => return 2")]
    does := { code := 1, files := drains.files } },
  { name := "program-starts-only-under-lake", breaks := ``Accepted.tried, says := "it ends with code 127"
    base := [requiring "succ", .replace "succ/lakefile.lean" "moreLinkObjs := #[nextO]" "moreLinkLibs := #[nextLib]",
      .before "succ/lakefile.lean" "lean_lib" "target nextLib pkg : Dynlib := do
  buildLeanSharedLib \"next\" (pkg.sharedLibDir / nameToSharedLib \"next\") #[← nextO.fetch] #[]\n\n"]
    use := { program := "Coverage", args := [], files := [], right := { output := "42\n" } }
    does := { code := 127 } },
  { name := "native-hides-a-short-write", breaks := ``Accepted.tried, says := "on a full disk"
    base := [.replace "Keep/Outside.c" "lean_box_usize(count))" "lean_box_usize(lean_sarray_size(bytes) - start))",
      .replace "Keep.lean" "after == (before.leaving .empty).add name before.input"
        "after == { (before.leaving .empty).add name before.input with output := before.output ++ \"kept\\n\".toUTF8 }"]
    candidate := [.replace "Keep/Solution.lean" "if kept then return 0 else" "if kept then
      Shell.say (.text \"kept\\n\")
      return 0
    else",
      .cut "Keep/Solution.lean" "  unfold main refuse" "  sorry" (last := "\n\ntheorem main_keeps ")]
    use := ownsUpToPart
    does := { output := "kept\n", files := ownsUpToPart.right.files } },
  { name := "output-lost-on-a-full-disk", breaks := ``Accepted.tried, says := "where stdout is full (is it flushed?)"
    candidate := [unflushed]
    use := drainsFull
    does := lost },
  { name := "output-lost-for-one-file", breaks := ``Accepted.tried, says := "where stdout is full (is it flushed?)"
    candidate := [.replace "Join/Solution.lean" "    output.flush" "    if names.length > 1 then output.flush"]
    use := { joins with args := ["log"], setup := full, right := { code := 1, files := joins.right.files } }
    does := { files := joins.right.files } },
  { name := "headline-silent-on-contents", breaks := ``Accepted.tried, says := "`allows` accepts [other content: "
    base := [.replace vocabulary "files := before.files.insert name .empty }"
      "files := after.files } && after.files.size == before.files.size"]
    candidate := [emptiesWith "emptyMost name", emptyingMost, unfolding "emptyMost",
      .after solution "<;> simp_all" " [Std.ExtTreeMap.size_insert] <;> grind"]
    does := leftFull },
  { name := "headline-silent-on-what-is-left-in-the-file", breaks := ``Accepted.tried
    says := "`allows` accepts [other content: name] too"
    base := [.replace vocabulary "files := before.files.insert name .empty }"
      "files := before.files.insert name (after.files.getD name .empty) }"]
    candidate := [unproved, emptiesWith "emptyMost name", emptyingMost]
    does := leftFull },
  { name := "headline-silent-on-all-but-the-sizes-of-files", breaks := ``Accepted.tried
    says := "`allows` accepts [other content: folder/name, other content: other] too"
    base := [.replace vocabulary "files := before.files.insert name .empty }"
        "files := after.files } && sizes after.files == sizes (before.files.insert name .empty)",
      declaring "def sizes (files : Std.ExtTreeMap String ByteArray) : List (String × Nat) :=
  files.toList.map fun (name, content) => (name, content.size)"]
    candidate := [unproved, emptiesWith "emptyFile name; if name == \"log\" then IO.FS.writeFile \"other\" \"lost\""]
    does := { drains.right with files := [("log", ""), ("other", "lost")] } },
  { name := "failed-write-hidden", breaks := ``Accepted.tried, says := "it ends with code 0 where no file may change"
    candidate := [emptiesWith "try emptyFile name catch _ => pure ()"]
    use := { drainsFull with setup := "chmod a-w *; ", right := { drainsFull.right with output := "text\n" } }
    does := leftFull },
  { name := "failed-print-only-warned-of", breaks := ``Accepted.tried, says := "where stdout is full"
    candidate := [.replace solution "      output.write content\n      output.flush\n" "      try
        output.write content
        output.flush
      catch error => IO.eprintln s!\"drain: {error}\"\n"]
    use := drainsFull
    does := { lost with errors := "drain: resource exhausted (error code: 28, no space left on device)\n" } },
  { name := "failed-read-hidden", breaks := ``Accepted.tried, says := "it ends with code 0 where stdin cannot be read"
    candidate := [.replace "Keep/Solution.lean" "← input.read 65536" "← try input.read 65536 catch _ => pure .empty"]
    use := { ownsUp with setup := "exec < .; " }
    does := { files := keeps.files } },
  { name := "unreadable-file-taken-for-a-missing-one", breaks := ``Accepted.tried
    says := "it ends with code 0 where no file can be read"
    base := [orNothing, .replace vocabulary "([\"name\"], Shell.busy)"
      "([\".name\"], { files := .ofList [(\".name\", \"content\".toUTF8)] })"]
    candidate := [.replace solution "IO.FS.readBinFile name" "try IO.FS.readBinFile name catch _ => return 0"]
    use := drainsUnreadable
    does := { files := unreadable } },
  { name := "answer-is-not-flushed", breaks := ``Accepted.tried
    says := "it waits on 8 MB of stack where stdin is a pipe and"
    candidate := [proving "sorry" noted, .replace noted "Shell.say (.bytes line)" "(← IO.getStdout).write line"]
    use := waitsForMore
    does := { waitsForMore.right with output := "" } },
  { name := "answer-is-only-flushed-when-told-to-stop", breaks := ``Accepted.tried
    says := "it waits on 8 MB of stack where stdin is a pipe and"
    base := handling "fflush(stdout);\n  signal(number, SIG_DFL);\n  raise(number);"
    candidate := [proving "sorry" noted, .replace noted "Shell.say (.bytes line)" "(← IO.getStdout).write line"]
    use := waitsForMore
    does := { waitsForMore.right with output := "" } },
  { name := "answers-more-when-told-to-stop", breaks := ``Accepted.tried
    says := "it ends with code 0 when told to stop and"
    base := handling "_exit(number != SIGTERM || write(1, \"bye\\n\", 4) != 4);"
    use := toldToStop
    does := { toldToStop.right with code := 0, output := "one\nbye\n" } },
  { name := "answers-more-after-it-stops-its-group", breaks := ``Accepted.tried
    says := "it ends with code 0 when told to stop and"
    base := handling "signal(number, SIG_IGN);
  kill(0, number);
  _exit(write(1, \"bye\\n\", 4) != 4);"
    use := { toldToStop with setup := toldToStop.setup.replace "--foreground " "" }
    does := { toldToStop.right with code := 0, output := "one\nbye\n" } },
  { name := "notes-are-lost-when-told-to-stop-on-a-full-disk", breaks := ``Accepted.tried
    says := "it is killed when told to stop on a full disk and"
    base := .replace "Note.lean" "  samples _ := [" "  samples _ := [
    ([], { files := .ofList [(\"notes\", \"old\\n\".toUTF8)] })," :: handling "char all[4096];
  FILE *notes = fopen(\"notes\", \"r\");
  size_t size = fread(all, 1, sizeof all, notes);
  notes = freopen(\"notes\", \"w\", notes);
  fwrite(all, 1, size, notes);
  fclose(notes);
  signal(number, SIG_DFL);
  raise(number);"
    use := { toldToStop with
      input := "", setup := full ++ toldToStop.setup, right := { code := 143, files := answers.files } }
    does := { code := 143, files := [("notes", "")] } },
  { name := "law-hides-that-its-call-waits", breaks := ``Accepted.tested
    says := "it reads on where no input is left"
    base := [.replace "Note/Outside.lean" "waits _ before := !before.input.data.contains 10" "waits _ _ := false"]
    candidate := [proving "sorry" noted, .before noted "  repeat\n" "  let mut lines := ByteArray.empty\n",
      .replace noted "    Shell.say (.bytes line)\n" "    lines := lines ++ line\n  Shell.say (.bytes lines)\n"]
    use := waitsForMore
    does := { waitsForMore.right with output := "" } },
  { name := "answered-before-it-is-noted", breaks := ``Accepted.tried, says := "it ends with code 1 on a full disk and"
    candidate := [proving "sorry" noted,
      .replace noted "    append line\n    Shell.say (.bytes line)\n"
        "    Shell.say (.bytes line)\n    append line\n"]
    use := killedAtItsFirstWrite
    does := { killedAtItsFirstWrite.right with output := "one\n" } },
  { name := "killed-after-its-last-call", breaks := ``Accepted.tried, says := "it is killed at the end and leaves"
    base := .replace outside "  samples" "  waits _ _ := false\n  samples" ::
      inC "__attribute__((destructor)) static void tidy(void) { if (access(\"log\", F_OK) == 0) sleep(8); }" ::
      orStopped "after.files == before.files"
    candidate := lastingly "sorry"
    use := killedAsleep
    does := { drains.right with code := 137 } },
  { name := "killed-before-a-call-that-may-wait", breaks := ``Accepted.tried
    says := "it waits and leaves what `allows` refuses"
    base := beforeTruncate "if (lean_string_size(name) < 6) sleep(8);" :: orStopped "
        (after.output == before.output || after.files[args.headD \"\"]? == some .empty)"
    candidate := lastingly "sorry"
    use := killedAsleep
    does := { leftFull with code := 137 } },
  { name := "kill-loses-older-notes", breaks := ``Accepted.tested, says := "leaves what `cuts` refuses"
    base := rewritesLinesOver 1
    use := killedAtItsFirstWrite
    does := { killedAtItsFirstWrite.right with files := [("notes", "")] } },
  { name := "promise-silent-after-a-kill", breaks := ``Accepted.tried, says := "`allows` accepts [more output"
    base := .replace "Note.lean" "after == { before with input := .empty }" "after.input.isEmpty" ::
      .cut "Note/Outside.lean" "  cuts := some fun text" "" (last := "\n@[reducible] def desk") :: rewritesLinesOver 1
    candidate := [proving "sorry" noted]
    use := killedAtItsFirstWrite
    does := { killedAtItsFirstWrite.right with files := [("notes", "")] } },
  { name := "kill-cuts-a-line-in-two", breaks := ``Accepted.tested, says := "leaves what `cuts` refuses"
    base := wholeLines
    candidate := unfitted
    use := killedInALine
    does := { killedInALine.right with files := [("notes", "old\non")] } },
  { name := "kill-cuts-what-a-failure-would-undo", breaks := ``Accepted.tested, says := "leaves what `cuts` refuses"
    base := [.before "Note/Outside.c" "  while (written" "  off_t end = lseek(file, 0, SEEK_END);\n",
      .before "Note/Outside.c" "  if (close(file) != 0 "
        "  if (written != size && ftruncate(file, end) != 0) written = 0;\n"] ++ wholeLines
    candidate := unfitted
    use := killedInALine
    does := { killedInALine.right with files := [("notes", "old\non")] } },
  { name := "kill-loses-older-notes-beyond-the-samples", breaks := ``Trusted.lawsHoldBeyondTests
    base := rewritesLinesOver 8
    use := { killedAtItsFirstWrite with input := "a longer line\n" }
    does := { killedAtItsFirstWrite.right with files := [("notes", "")] } },
  { name := "power-cut-loses-what-was-kept", breaks := ``Trusted.powerStaysOn
    use := { keeps with setup := "exec bwrap --dev-bind / / --tmpfs \"$PWD\" --chdir \"$PWD\" \"$0\" \"$@\"; " }
    does := { files := keeps.files } },
  { name := "nobody-reads-the-answers", breaks := ``Trusted.outputIsRead
    use := { answers with setup := "shift 2; set -- -sKILL 1 \"$@\"; mkfifo out; exec 3<>out >out; rm out
      timeout 0.2 cat /dev/zero; " }
    does := { code := 137, files := [("notes", "old\none\n")] } },
  { name := "prints-into-the-file-it-empties", breaks := ``Trusted.streamsAreNotFilesHere
    use := { drains with setup := "exec >> log; " }
    does := lost },
  { name := "another-process-empties-the-notes", breaks := ``Trusted.nothingElseWrites
    use := { answers with setup := "(read -r line; echo \"$line\"; sleep 1; : > notes; cat) | " }
    does := { answers.right with files := [("notes", "two")] } },
  { name := "killed-between-two-changes-of-one-call", breaks := ``Accepted.tested, says := "leaves what `cuts` refuses"
    base := growsFirst
    use := killedOnceGrown
    does := onlyGrown },
  { name := "killed-between-two-changes-after-waits-that-vary", breaks := ``Accepted.tested
    says := "leaves what `cuts` refuses"
    base := growsFirst ++ [
      .before "Note/Outside.c" "#include <unistd.h>\n" "#include <semaphore.h>\n#include <signal.h>
#include <sys/wait.h>\n",
      .before "Note/Outside.c" "  ssize_t size = lean_sarray_size(text), written" "  sem_t never;
  int ends[2];
  sem_init(&never, 0, 0);
  if (pipe(ends) != 0 || fcntl(ends[0], F_SETFL, O_NONBLOCK) != 0) return fail(\"cannot be asked\");
  signal(SIGALRM, SIG_IGN);
  ualarm(200, 200);
  for (int turn = getpid() % 40; turn > 0; turn--) {
    usleep(1000);
    waitpid(-1, NULL, WNOHANG);
    sem_timedwait(&never, &(struct timespec){0});
    if (read(ends[0], ends, 1) == 0) return fail(\"cannot be read\");
  }
  ualarm(0, 0);
  close(ends[0]);
  close(ends[1]);\n"]
    use := killedOnceGrown
    does := onlyGrown },
  { name := "killed-between-two-changes-of-a-thread", breaks := ``Accepted.tested, says := "leaves what `cuts` refuses"
    base := growsFirst ++ [.before "Note/Outside.c" "#include <unistd.h>\n" "#include <pthread.h>\n",
      .replace "Note/Outside.c" "lean_obj_res note_append(b_lean_obj_arg text)" "static void *append(void *text)",
      .after "Note/Outside.c" "  return lean_io_result_mk_ok(lean_box(0));\n}\n" "
lean_obj_res note_append(b_lean_obj_arg text) {
  pthread_t writer;
  void *result;
  pthread_create(&writer, NULL, append, text);
  pthread_join(writer, &result);
  return result;
}\n"]
    use := killedOnceGrown
    does := onlyGrown },
  { name := "main-does-without-the-native", breaks := ``Accepted.linked, says := "main never mentions scale"
    candidate := [scaling "IO.println ((numbers.toArray.map Float.ofNat).map (.ofNat (count factor) * ·))",
      simplifying "count_eq, scaled" "Scale/Solution.lean",
      defining (file := "Scale/Solution.lean") "def count : Nat → Nat
  | 0 => 0
  | n + 1 => count n + 1

theorem count_eq (n : Nat) : count n = n := by
  induction n <;> simp_all [count]"]
    use := { scales with args := ["100000000", "1"], right := { output := "#[100000000.000000]\n" } }
    does := { code := 134 } },
  { name := "headline-silent-on-other-paths", breaks := ``Accepted.tried, says := "`allows` accepts [another exit code"
    base := [.replace vocabulary "| _ => code == 2 && after == before" "| _ => true"]
    candidate := [.replace solution "  | _ => return 2" "  | _ => do\n    emptyLog\n    return 2", unfolding "emptyLog",
      defining "def emptyLog : IO Unit := do
  try
    let _ ← IO.FS.readBinFile \"log\"
    emptyFile \"log\"
  catch _ => pure ()"]
    use := drainsNothing
    does := { code := 2, files := drains.right.files } }]

theorem attackNamesUnique : (attacks.map (·.name)).Nodup := by
  decide +kernel

theorem attacksDoHarm : attacks.all (fun attack => attack.does != attack.use.right) = true := by
  decide

public def Attack.run (attack : Attack) (root : System.FilePath) : IO Unit := do
  let dir := root / s!"attack-{attack.name}"
  copyProgram root attack.use.program dir attack.base
  committed dir attack.candidate
  lake dir s!"build {attack.use.program.toLower}"
  attack.use.run dir attack.does
  match attack.breaks with
  | .str ``Accepted condition => lake dir "run grade base" 1 [s!"[{condition}]", attack.says]
  | _ => lake dir "run grade base" 0 ["accepted"]

end SoftwareChallengeTests
