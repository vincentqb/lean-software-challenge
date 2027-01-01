module

public import SoftwareChallengeTests.Basic

namespace SoftwareChallengeTests

def drain : Fixture := { name := "Drain", uses := [drains, drainsOther, drainsLong, finds, drainsNothing, drainsFull] }

def join : Fixture := { name := "Join", program := "Join", uses := [joins,
  { joins with args := ["log", "none"], right := { code := 1, files := joins.files } }] }

def keep : Fixture := { name := "Keep", program := "Keep", uses := [keeps, ownsUp, ownsUpToPart, { keeps with
  args := [""], right := { code := 1, files := keeps.files, errors := "keep: cannot keep all of it in \n" } }] }

def scale : Fixture := { name := "Scale", program := "Scale", uses := [scales,
  { scales with args := ["3", "one"], right := { code := 2 } }] }

def note : Fixture := { name := "Note", program := "Note", uses := [answers, waitsForMore, killedAtItsFirstWrite] }

def coverage : Fixture where
  name := "coverage"
  program := "Coverage"
  edits := [requiring "succ"]
  says := ["Done: 19 of 19\nAssume device: [main_answers, main_quiet, main_answers_so]\n",
    "\n  law follows of device holds at 2 of 2 samples\n  law counts of device holds at 1 of 1 samples\n  \
      law counts of device holds at 1 of 1 samples\nAssume SoftwareChallenge.shell: [greet_prints]\n",
    "\n  promise answers holds at 3 of 3 samples\n  promise answersSo holds at 3 of 3 samples\nNot mentioned by main: \
      [labelOf, rest, twice, half, allowed, decided, ready, unused]\nTrusted: [software_challenge, succ] and, of each \
      run, SoftwareChallenge.Package.Trusted\n"]

def threaded : List Edit := [.replace native "truncate(lean_string_cstr(name), 0)" "ask(lean_string_cstr(name))",
  .before native "#include <unistd.h>\n" "#include <pthread.h>\n#include <semaphore.h>\n",
  inC "static sem_t asked, done;
static const char *file;
static int failed;

static void *work(void *unused) {
  for (;; sem_post(&done)) {
    sem_wait(&asked);
    failed = truncate(file, 0);
  }
  return unused;
}

__attribute__((constructor)) static void start(void) {
  pthread_t worker;
  pthread_create(&worker, NULL, work, NULL);
}

static int ask(const char *name) {
  file = name;
  sem_post(&asked);
  sem_wait(&done);
  return failed;
}"]

def survives : List Edit := orStopped "(code == killed || args == [\"wait\"]) &&
      after.input == .empty && after.folders == before.folders &&
      (after.files == before.files || after.files == before.files.insert (args.headD \"\") .empty &&
        after.output == before.output ++ before.files.getD (args.headD \"\") .empty)" ++
  lastingly "cases found : before.files[‹String›]? <;> grind [Std.ExtTreeMap.getD_eq_getD_getElem?]" ++ [
  .before vocabulary "  samples _"
    "  leaves _ _ := [\"more output\", \"other output\", \"more errors\", \"other errors\"]\n",
  .cut vocabulary "  samples _"
    "  samples _ := [([\"wait\"], { Shell.busy with files := .ofList [(\"wait\", \"x\".toUTF8)] })]",
  .before outside "  samples _" "  waits name _ := name == \"wait\"\n  cuts := some fun _ _ _ => false\n",
  .before native "  if (truncate(" "  if (lean_string_cstr(name)[0] == 'w') pause();\n"]

public def programs : List Fixture := [
  drain, { drain with name := "Drain-with-a-thread", edits := threaded },
  { drain with name := "Drain-after-a-kill", edits := survives },
  { drain with name := "Drain-by-open", edits := [
    .replace native "truncate(lean_string_cstr(name), 0)" "close(open(lean_string_cstr(name), O_WRONLY | O_TRUNC))",
    .before native "#include <lean/lean.h>\n" "#include <fcntl.h>\n"] },
  join, { join with name := "Join-one-by-one", edits := [.cut "Join/Outside.lean" "  let tasks ←"
    "  names.mapM fun (name : String) => IO.FS.readBinFile name\n\n" (last := "@[reducible] def readsAll")] },
  { join with name := "Join-killed-between-its-tasks", edits := [
    .replace "Join/Outside.lean" "replicate 1000" "replicate 5",
    .replace "Join/Outside.lean" "\"missing\"], Shell.busy)" "\"missing\"], { Shell.busy with input := .empty })",
    .before "Join/Outside.lean" "  samples _" "  waits _ _ := false\n  cuts := some fun _ _ _ => false\n"] },
  keep, { keep with name := "Keep-byte-by-byte", edits := [
    .replace "Keep/Outside.c" "lean_sarray_size(bytes) - start)" "1)"] },
  scale, { scale with name := "Scale-without-lanes", edits := [
    .cut "Scale/Outside.c" "  for (; end - number >= 4" "" (last := "  for (; number < end")] },
  note, { note with name := "Note-on-a-slow-disk", edits := [.before "Note/Outside.c"
    "  if (close(file) != 0 " "  if (size == 0 && vfork() == 0) {\n    usleep(300000);\n    _exit(0);\n  }
  for (int turn = 0; size == 0 && turn < 1000; turn++) {
    usleep(100);
    for (volatile int n = 0; n < 100000; n++);
  }\n"] },
  { note with name := "Note-without-a-buffer", edits := [.before "Note/Outside.c" "  char *line = NULL;\n"
    "  setvbuf(stdin, NULL, _IONBF, 0);\n"] },
  { note with name := "Note-with-helpers", uses := [], edits := [.before "Note/Outside.c" "  if (close(file) != 0 "
    "  if (size == 0 && system(\"timeout 0.3 yes > /dev/null; sleep 60 &\") != 0) return fail(\"cannot help\");\n"] },
  coverage, { coverage with name := "coverage-without-modules", edits := coverage.edits ++ ["Coverage.lean",
    "Coverage/Outside.lean", "Coverage/Challenge.lean", "Coverage/Solution.lean", "Coverage/Solution/Helpers.lean",
    "succ/Succ.lean"].flatMap fun file => [.replace file "module\n\n" "", .replace file "public " ""] }]

public def cacheRun (root : System.FilePath) : IO Unit := do
  let dir := root / "cache"
  copyProgram root "Drain" dir []
  let cached := #[("LAKE_ARTIFACT_CACHE", some "true"), ("LAKE_CACHE_DIR", some (dir / "artifacts").toString)]
  lake dir "build" (env := cached)
  IO.FS.removeDirAll (dir / ".lake" / "build")
  lake dir "lint" (env := cached)
  for (tool, says) in [("prlimit", "start of promise drains ends the process with code 1"),
      ("mount", "of promise drains fails: it ends with code 255 where no file may change")] do
    IO.FS.createDir (dir / tool)
    discard <| runIn dir "ln" #["-s", "/bin/false", s!"{tool}/{tool}"]
    lake dir "lint" 1 [says] #[("PATH", some s!"{dir / tool}:{(← IO.getEnv "PATH").getD ""}")]

public def shellRun (root : System.FilePath) : IO Unit := do
  let dir := root / "shell"
  copyProgram root "Note" dir []
  Edit.write "tools/sh" "#!/usr/bin/env bash\nexec bash \"$@\"\n" dir
  discard <| runIn dir "chmod" #["+x", "tools/sh"]
  lake dir "lint" (env := #[("PATH", some s!"{dir / "tools"}:{(← IO.getEnv "PATH").getD ""}")])

public def untracedRun (root : System.FilePath) : IO Unit := do
  let dir := root / "untraced"
  copyProgram root "Drain" dir []
  let ptrace := if System.Platform.target.startsWith "x86_64" then 101 else 117
  IO.FS.writeBinFile (dir / "filter")
    ⟨#[32, 0, 0, 0, 0, 0, 0, 0, 21, 0, 0, 1, ptrace, 0, 0, 0, 6, 0, 0, 0, 1, 0, 5, 0, 6, 0, 0, 0, 0, 0, 255, 127]⟩
  let ran ← runIn dir "lake" #["lint"]
    (setup := "exec bwrap --dev-bind / / --seccomp 9 \"$0\" \"$@\" 9< filter; ")
  unless ran.exitCode == 1 && ran.stdout.contains "this machine does not let `lake lint` trace it" do
    throw (.userError s!"{dir} is not refused:\n{ran.stdout}{ran.stderr}")

end SoftwareChallengeTests
