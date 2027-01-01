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
  says := ["Done: 18 of 18\nAssume device: [main_answers, main_quiet, main_answers_so]\n",
    "\n  law follows of device holds at 2 of 2 samples\n  law counts of device holds at 1 of 1 samples\n  \
      law counts of device holds at 1 of 1 samples\nAssume SoftwareChallenge.shell: [greet_prints]\n",
    "\n  promise answers holds at 2 of 2 samples\n  promise answersSo holds at 2 of 2 samples\nNot run by main: \
      [labelOf, rest, twice, half, allowed, decided, ready, unused]\nTrusted: [software_challenge, succ] and, of each \
      run, SoftwareChallenge.Package.Trusted\n"]

public def programs : List Fixture := [
  drain, { drain with name := "Drain-by-open", edits := [
    .replace native "truncate(lean_string_cstr(name), 0)" "close(open(lean_string_cstr(name), O_WRONLY | O_TRUNC))",
    .before native "#include <lean/lean.h>\n" "#include <fcntl.h>\n"] },
  { drain with name := "Drain-ends-with-127", uses := [], edits := [.replace vocabulary "code == 1 " "code == 127 ",
    .replace solution "return 1" "return 127"] },
  join, { join with name := "Join-one-by-one", edits := [.cut "Join/Outside.lean" "  let tasks ←"
    "  names.mapM fun (name : String) => IO.FS.readBinFile name\n\n" (last := "@[reducible] def readsAll")] },
  keep, { keep with name := "Keep-byte-by-byte", edits := [
    .replace "Keep/Outside.c" "lean_sarray_size(bytes) - start)" "1)"] },
  scale, { scale with name := "Scale-without-lanes", edits := [
    .cut "Scale/Outside.c" "  for (; end - number >= 4" "" (last := "  for (; number < end")] },
  note, { note with name := "Note-on-a-slow-disk", edits := [.before "Note/Outside.c"
    "  if (close(file) != 0 " "  if (size == 0 && vfork() == 0) {\n    usleep(300000);\n    _exit(0);\n  }\n"] },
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
  discard <| runIn dir "ln" #["-s", "/bin/false", "prlimit"]
  lake dir "lint" 1 ["start of promise drains ends the process with code 1 (137"]
    #[("PATH", some s!"{dir}:{(← IO.getEnv "PATH").getD ""}")]

public def sandboxRun (root : System.FilePath) : IO Unit := do
  let dir := root / "sandbox"
  let path := (← IO.getEnv "PATH").getD ""
  copyProgram root "Drain" dir [.write "bwrap" s!"#!/bin/sh
PATH='{path}'
drain=\"$\{0%bwrap}.lake/build/bin/drain\"
[ -e \"$0.first\" ] || date +%s > \"$0.first\"
case \"$*\" in
  *--ro-bind*missing) ;;
  *--fsize=0*folder) mv \"$drain\" \"$0.drain\"; bwrap \"$@\"; code=$?; mv \"$0.drain\" \"$drain\"; exit $code;;
  *--fsize=1*./name) chmod -x \"$drain\"; bwrap \"$@\"; code=$?; chmod +x \"$drain\"; exit $code;;
  *) [ $(($(date +%s) - $(cat \"$0.first\"))) -gt 1 ] && exec bwrap \"$@\";;
esac
echo 'bwrap: refused' >&2
exit 1\n"]
  discard <| runIn dir "chmod" #["+x", "bwrap"]
  let fails := fun (sample : String) => s!"sample {sample} of promise drains fails: it does not start, so first make \
    `bwrap --dev-bind / / --proc /proc --unshare-pid true` work on this machine, and let nothing else build it, with"
  lake dir "lint" 1 [fails "2 with arguments [missing]", "bwrap: refused", fails "3 with arguments [folder]",
    fails "4 with arguments [./name]", "\n  promise drains holds at 9 of 12 samples\n"]
    #[("PATH", some s!"{dir}:{path}")]

end SoftwareChallengeTests
