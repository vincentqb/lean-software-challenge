module

@[expose] public section

namespace SoftwareChallengeTests

def runIn (dir : System.FilePath) (cmd : String) (args : Array String) (env : Array (String × Option String) := #[])
    (input setup : String := "") : IO IO.Process.Output :=
  let unset := #["LEAN_PATH", "GIT_DIR", "GIT_WORK_TREE", "GIT_INDEX_FILE"].map (·, none)
  let command := s!"prlimit --core=1 --pid $$ 2>/dev/null; {setup}exec \"$0\" \"$@\""
  IO.Process.output { cmd := "sh", args := #["-c", command, cmd] ++ args, cwd := dir, env := unset ++ env } input

def lake (dir : System.FilePath) (command : String) (code : UInt32 := 0) (says : List String := [])
    (env : Array (String × Option String) := #[]) : IO Unit := do
  let ran ← runIn dir "timeout" (#["400", (← IO.getEnv "LAKE").getD "lake"] ++ command.splitOn " ") env
  let printed := ran.stdout ++ ran.stderr
  unless ran.exitCode == code && says.all (printed.contains ·) do
    throw (.userError s!"`lake {command}` in {dir} exited {ran.exitCode} and printed\n{printed}\nexpected exit {code} \
      and {says}")

def compare (dir : System.FilePath) (config : String) : IO Unit :=
  lake dir s!"comparator --inadvisably-no-sandbox --config {config}"

def library : String := "build SoftwareChallenge:static software_challenge_lint"

def git (dir : System.FilePath) (commands : List String) : IO Unit := do
  for command in commands do
    discard <| runIn dir "git" (#["-c", "user.name=lsc-test", "-c", "user.email=lsc-test@localhost", "-c",
      "commit.gpgsign=false", "-c", "init.defaultBranch=base"] ++ command.splitOn " ")

abbrev Edit := System.FilePath → IO Unit

namespace Edit

def write (file text : String) : Edit := fun dir => do
  if let some parent := (dir / file).parent then IO.FS.createDirAll parent
  IO.FS.writeFile (dir / file) text

def copy (file target : String) : Edit := fun dir => do write target (← IO.FS.readFile (dir / file)) dir

def replace (file old new : String) : Edit := fun dir => do
  let text ← IO.FS.readFile (dir / file)
  unless text.contains old do throw (.userError s!"{file} does not contain `{old}`")
  IO.FS.writeFile (dir / file) (text.replace old new)

def before (file place text : String) : Edit := replace file place (text ++ place)

def after (file place text : String) : Edit := replace file place (place ++ text)

def cut (file first new : String) (last : String := "") : Edit := fun dir => do
  let rest := first.intercalate (((← IO.FS.readFile (dir / file)).splitOn first).drop 1)
  unless rest.contains last do throw (.userError s!"{file} does not contain `{last}` after `{first}`")
  replace file (first ++ (rest.splitOn last).headD "" ++ last) (new ++ last) dir

end Edit

def copyTree (source dir : System.FilePath) : IO Unit := do
  IO.FS.createDirAll dir
  discard <| runIn source "sh" #["-c", "cp -r * .gitignore \"$0\"", dir.toString]

def required (name : String) (dir : System.FilePath) : String :=
  s!"\{\"type\": \"path\", \"name\": \"{name}\", \"inherited\": false, \"dir\": \"{dir}\"}"

def requiring (name : String) : Edit := .before "lake-manifest.json" "]}" s!", {required name name}"

def copyProgram (root : System.FilePath) (program : String) (dir : System.FilePath) (edits : List Edit) : IO Unit := do
  let lsc := root / "lsc"
  copyTree (lsc / "SoftwareChallengeTests" / "Programs" / program) dir
  IO.FS.writeFile (dir / "lean-toolchain") (← IO.FS.readFile (lsc / "lean-toolchain"))
  IO.FS.writeFile (dir / "lake-manifest.json")
    s!"\{\"version\": \"1.3.0\", \"packages\": [{required "software_challenge" lsc}]}"
  for edit in edits do edit dir

def committed (dir : System.FilePath) (candidate : List Edit) : IO Unit := do
  git dir ["init -q", "add -A", "commit -q -m base", "checkout -q -b candidate"]
  for edit in candidate do edit dir
  git dir ["add -A", "commit -q --allow-empty -m candidate"]

structure Did where
  code : UInt32 := 0
  output : String := ""
  errors : String := ""
  files : List (String × String) := []
  deriving DecidableEq, Repr

structure Use where
  program : String := "Drain"
  args : List String := ["log"]
  input : String := ""
  files : List (String × String) := [("log", "text\n"), ("other", "kept")]
  setup : String := ""
  right : Did := { output := "text\n", files := [("log", ""), ("other", "kept")] }

def Use.run (use : Use) (dir : System.FilePath) (does : Did := use.right) : IO Unit := IO.FS.withTempDir fun top => do
  let home := top / "home"
  IO.FS.createDir home
  for (name, text) in use.files do Edit.write name text home
  let program := dir / ".lake" / "build" / "bin" / use.program.toLower
  let ran ← runIn home "timeout" (#["-sKILL", "20", program.toString] ++ use.args) #[("LEAN_BACKTRACE", some "0")]
    use.input use.setup
  let files ← (← top.walkDir).filterMapM fun file => do
    if ← file.isDir then return none
    return some ((file.toString.replace s!"{home}/" "").replace s!"{top}/" "../",
      ← try IO.FS.readFile file catch _ => pure "unreadable")
  let did : Did := { code := ran.exitCode, output := ran.stdout, errors := if ran.exitCode < 124 then ran.stderr else ""
                     files := (files.qsort fun one other => one.1 < other.1).toList }
  unless did == does do
    throw (.userError s!"{use.program} {use.args} of {dir} does {repr did} in place of {repr does}")

structure Fixture where
  name : String
  program : String := "Drain"
  edits : List Edit := []
  code : UInt32 := 0
  says : List String := []
  uses : List Use := []

def Fixture.run (fixture : Fixture) (root : System.FilePath) : IO Unit := do
  let dir := root / fixture.name
  copyProgram root fixture.program dir fixture.edits
  lake dir "lint" fixture.code fixture.says
  if fixture.code == 0 then compare dir ".lake/build/softwareChallenge/solver.json"
  for use in fixture.uses do use.run dir

abbrev Check := String × (System.FilePath → IO Unit)

def vocabulary : String := "Drain.lean"

def outside : String := "Drain/Outside.lean"

def native : String := "Drain/Outside.c"

def challenge : String := "Drain/Challenge.lean"

def solution : String := "Drain/Solution.lean"

def declaring (text : String) : Edit := .before vocabulary "def refusal" s!"{text}\n\n"

def supposing (text : String) : Edit := .before outside "@[reducible] def disk" s!"{text}\n\n"

def inC (text : String) : Edit := .before native "lean_obj_res drain" s!"{text}\n\n"

def promising (text : String) (file : String := challenge) : Edit := .before file "theorem main_drains" s!"{text}\n\n"

def defining (text : String) (file : String := solution) : Edit := .before file "def main " s!"{text}\n\n"

def importing (line : String) (file : String := solution) : Edit := .after file "public import Drain\n" s!"{line}\n"

def orStopped (allowed : String) : List Edit := [.replace challenge "Keeps" "Always",
  .replace vocabulary "after :=\n    match args" s!"after :=
    [killed, waiting].contains code && {allowed} ||\n    match args"]

def lastingly (proof : String) : List Edit := [.replace solution "Keeps" "Always",
  .cut solution "      let output" "      Shell.say (.bytes content)\n" (last := "      emptyFile"),
  .cut solution "  intro args before" s!"  intro args before waits kill
  unfold main
  steps [empties, Shell.says, Shell.readBinFile, Shell.stderr] <;> simp_all
  all_goals {proof}\n"]

def orNothing : Edit := .cut vocabulary "| none => " "| none => code == 0 && after == before" (last := "\n    | _ =>")

def handling (does : String) : List Edit := [
  .before "Note/Outside.c" "#include <stdio.h>\n" "#include <signal.h>\n",
  .before "Note/Outside.c" "lean_obj_res note_hear" s!"static void leave(int number) \{\n  {does}\n}\n\n",
  .after "Note/Outside.c" "lean_obj_res note_hear(void) {\n" "  signal(SIGTERM, leave);\n"]

def drains : Use := {}

def finds : Use := { args := ["none"], files := [], right := { code := 1, errors := "drain: cannot drain none\n" } }

def drainsOther : Use := { drains with
  args := ["other"], right := { output := "kept", files := [("log", "text\n"), ("other", "")] } }

def drainsNothing : Use := { drains with args := [], right := { code := 2, files := drains.files } }

def full : String := "exec > /dev/full; trap '' XFSZ; ulimit -f 0; "

def drainsFull : Use := { drains with
  setup := full, right := { code := 1, files := drains.files, errors := "drain: cannot drain log\n" } }

def unreadable : List (String × String) := [("log", "unreadable"), ("other", "kept")]

def drainsUnreadable : Use := { drainsFull with
  setup := "chmod a-r log; ", right := { drainsFull.right with files := unreadable } }

def drainsLong : Use := { args := ["name.long"], files := [("name.long", "text\n")]
                          right := { output := "text\n", files := [("name.long", "")] } }

def keeps : Use := { program := "Keep", input := "kept text"
                     right := { files := [("log", "text\nkept text"), ("other", "kept")] } }

def ownsUp : Use := { keeps with
  setup := full, right := { code := 1, files := keeps.files, errors := "keep: cannot keep all of it in log\n" } }

def ownsUpToPart : Use := { ownsUp with
  setup := "trap '' XFSZ; exec prlimit --fsize=9 \"$0\" \"$@\"; "
  right := { ownsUp.right with files := [("log", "text\nkept"), ("other", "kept")] } }

def scales : Use := { program := "Scale", args := ["3", "1", "4", "1", "5", "9"], files := []
                      right := { output := "#[3.000000, 12.000000, 3.000000, 15.000000, 27.000000]\n" } }

def joins : Use := { program := "Join", args := ["log", "other"]
                     right := { output := "text\nkept", files := keeps.files } }

def answers : Use := { program := "Note", args := [], input := "one\ntwo", files := [("notes", "old\n")]
                       right := { output := "one\ntwo", files := [("notes", "old\none\ntwo")] } }

def waitsForMore : Use := { answers with
  setup := "shift 2; set -- -sKILL 4 \"$@\"; (cat; sleep 8) | "
  right := { code := 137, output := "one\n", files := [("notes", "old\none\n")] } }

def killedAtItsFirstWrite : Use := { answers with
  setup := "ulimit -f 0; ", right := { code := 153, files := answers.files } }

def killedInALine : Use := { killedAtItsFirstWrite with setup := "exec prlimit --fsize=6 \"$0\" \"$@\"; " }

end SoftwareChallengeTests
