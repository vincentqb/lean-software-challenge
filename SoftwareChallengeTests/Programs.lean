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
    "  leaves _ _ _ := [\"more output\", \"other output\", \"more errors\", \"other errors\"]\n",
  .cut vocabulary "  samples _"
    "  samples _ := [([\"wait\"], { Shell.busy with files := .ofList [(\"wait\", \"x\".toUTF8)] })]",
  .before outside "  samples _" "  waits name _ := name == \"wait\"\n  cuts := some fun _ _ _ => false\n",
  .before native "  if (truncate(" "  if (lean_string_cstr(name)[0] == 'w') pause();\n"]

public def programs : List Fixture := [
  drain, { drain with name := "Drain-with-a-thread", edits := threaded },
  { drain with name := "Drain-after-a-kill", edits := survives },
  { drain with name := "Drain-if-there", uses := [drains, drainsUnreadable, { finds with right := {} }], edits := [
    orNothing, .replace solution "IO.FS.readBinFile name" "try IO.FS.readBinFile name catch error =>
        if Shell.saysMissing error then return 0 else throw error"] },
  { drain with name := "Drain-while-a-thread-starts-another", edits := [
    .before outside "  samples _" "  waits _ _ := false\n  cuts := some fun _ _ _ => false\n",
    .before native "#include <unistd.h>\n" "#include <pthread.h>\n#include <stdio.h>\n#include <sys/epoll.h>\n",
    inC "static void *rest(void *unused) { return usleep(10000), unused; }

static void *start(void *unused) {
  pthread_t other;
  rest(unused);
  pthread_create(&other, NULL, rest, NULL);
  return pthread_join(other, NULL), unused;
}",
    .before native "  if (truncate(" "  struct epoll_event found;
  pthread_t other;
  int all = epoll_create1(EPOLL_CLOEXEC);
  pthread_create(&other, NULL, start, NULL);
  if (epoll_wait(all, &found, 1, 50) != 0) puts(\"interrupted\");
  pthread_join(other, NULL);
  close(all);\n"] },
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
  { note with name := "Note-that-ignores-a-kill", edits := [.before "Note/Outside.c" "#include <stdio.h>\n"
    "#include <signal.h>\n", .before "Note/Outside.c" "  char *line = NULL;\n" "  signal(SIGTERM, SIG_IGN);\n"] },
  { note with name := "Note-that-tidies-up", edits := [
    .before "Note/Outside.c" "#include <unistd.h>\n" "#include <sys/stat.h>\n",
    .replace "Note.lean" "  samples _ := ["
      "  leaves _ _ _ := [\"one file less: notes\"]\n  samples _ := [([], {}), "] ++ handling "struct stat notes;
  if (stat(\"notes\", &notes) == 0 && notes.st_size == 0) unlink(\"notes\");
  signal(number, SIG_IGN);
  kill(0, number);
  pause();" },
  { note with name := "Note-that-fails-when-told-to-stop", edits := handling "signal(number, SIG_IGN);
  kill(0, number);
  _exit(1);" },
  { note with name := "Note-alone-in-its-own-group", uses := [], edits := [
    .before "Note/Outside.c" "#include <stdio.h>\n" "#include <signal.h>\n",
    .before "Note/Outside.c" "#include <unistd.h>\n" "#include <sys/file.h>\n",
    .before "Note/Outside.c" "lean_obj_res note_hear" "static bool is_alone(void) {
  static int lock;
  if (lock == 0) {
    if (setpgid(0, 0) != 0) return false;
    signal(SIGTERM, SIG_IGN);
    kill(0, SIGTERM);
    signal(SIGTERM, SIG_DFL);
    lock = open(__FILE__, O_RDONLY | O_CLOEXEC);
  }
  return flock(lock, LOCK_EX | LOCK_NB) == 0;
}\n\n",
    .before "Note/Outside.c" "  char *line = NULL;\n" "  if (!is_alone()) return fail(\"another one runs\");\n",
    .before "Note/Outside.c" "  int file = open(" "  if (!is_alone()) return fail(\"another one runs\");\n"] },
  { note with name := "Note-by-a-helper", uses := [answers, waitsForMore], edits := [
    .before "Note/Outside.c" "#include <stdio.h>\n" "#include <signal.h>\n",
    .cut "Note/Outside.c" "lean_obj_res note_append(b_lean_obj_arg text) {" "static volatile sig_atomic_t ended;

static void hear(int number) { ended = number; }

lean_obj_res note_append(b_lean_obj_arg text) {
  ended = 0;
  signal(SIGCHLD, hear);
  FILE *helper = popen(\"exec 2> /dev/null; sleep 0.05; cat >> notes\", \"w\");
  size_t size = lean_sarray_size(text), written = fwrite(lean_sarray_cptr(text), 1, size, helper);
  int status = pclose(helper);
  while (!ended) usleep(1000);
  if (status != 0 || written != size) return fail(\"cannot append to the notes\");
  return lean_io_result_mk_ok(lean_box(0));" (last := "\n}")] },
  coverage, { coverage with name := "coverage-without-modules", edits := coverage.edits ++ ["Coverage.lean",
    "Coverage/Outside.lean", "Coverage/Challenge.lean", "Coverage/Solution.lean", "Coverage/Solution/Helpers.lean",
    "succ/Succ.lean"].flatMap fun file => [.replace file "module\n\n" "", .replace file "public " ""] }]

public def slow : Fixture := { drain with name := "Drain-with-slow-samples", uses := [], edits := [
  .before native "  if (truncate(" "  if (*lean_string_cstr(name) == 's') sleep(12);\n",
  .replace outside "(\"other\", Shell.busy)]" "(\"other\", Shell.busy)] ++
    List.replicate 3 (\"slow\", { files := .ofList [(\"slow\", \"text\".toUTF8)] })"] }

public def cacheRun (root : System.FilePath) : IO Unit := do
  let dir := root / "cache"
  copyProgram root "Drain" dir []
  let cached := #[("LAKE_ARTIFACT_CACHE", some "true"), ("LAKE_CACHE_DIR", some (dir / "artifacts").toString)]
  lake dir "build" (env := cached)
  IO.FS.removeDirAll (dir / ".lake" / "build")
  lake dir "lint" (env := cached)
  for (tool, says) in [("prlimit", "start of promise drains ends the process with code 1"),
      ("mount", "of promise drains fails: it ends with code 255 where no file may change"),
      ("find", "of promise drains fails: it ends with code 255 where no file can be read")] do
    IO.FS.createDir (dir / tool)
    discard <| runIn dir "ln" #["-s", "/bin/false", s!"{tool}/{tool}"]
    lake dir "lint" 1 [says] #[("PATH", some s!"{dir / tool}:{(← IO.getEnv "PATH").getD ""}")]

public def shellRun (root : System.FilePath) : IO Unit := do
  let dir := root / "shell"
  copyProgram root "Note" dir []
  Edit.write "tools/sh" "#!/usr/bin/env bash\nexec bash \"$@\"\n" dir
  discard <| runIn dir "chmod" #["+x", "tools/sh"]
  lake dir "lint" (env := #[("PATH", some s!"{dir / "tools"}:{(← IO.getEnv "PATH").getD ""}")])

public def stoppedRun (root : System.FilePath) : IO Unit := do
  let dir := root / "stopped"
  copyProgram root "Drain" dir [.before native "#include <unistd.h>\n" "#include <fcntl.h>\n",
    .before native "  if (truncate(" "  close(creat(__FILE__ \".hangs\", 0600));\n  for (;;) pause();\n"]
  lake dir "build"
  let stop := "exec > /dev/null 2>&1; \"$0\" lint & until [ -e Drain/Outside.c.hangs ]; do sleep 1; done; kill 0"
  discard <| runIn dir "timeout" #["400", "sh", "-c", stop, (← IO.getEnv "LAKE").getD "lake"]
  IO.sleep 3000
  let left ← runIn dir "pgrep" #["-af", dir.toString]
  unless left.stdout.isEmpty do throw (.userError s!"stopped, `lake lint` leaves\n{left.stdout}")

public def untracedRun (root : System.FilePath) : IO Unit := do
  let dir := root / "untraced"
  copyProgram root "Drain" dir []
  let ptrace := if System.Platform.target.startsWith "x86_64" then 101 else 117
  IO.FS.writeBinFile (dir / "filter")
    ⟨#[32, 0, 0, 0, 0, 0, 0, 0, 21, 0, 0, 1, ptrace, 0, 0, 0, 6, 0, 0, 0, 1, 0, 5, 0, 6, 0, 0, 0, 0, 0, 255, 127]⟩
  for (setup, says) in [("--seccomp 9 \"$0\" \"$@\" 9< filter; ", "trace it"),
      ("--unshare-user --disable-userns \"$0\" \"$@\"; ", "run a program apart: ")] do
    let ran ← runIn dir "lake" #["lint"] (setup := s!"exec bwrap --dev-bind / / {setup}")
    unless ran.exitCode == 1 && (ran.stdout ++ ran.stderr).contains s!"this machine does not let `lake lint` {says}" do
      throw (.userError s!"{dir} is not refused:\n{ran.stdout}{ran.stderr}")

end SoftwareChallengeTests
