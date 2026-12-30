module

@[expose] public section

namespace SoftwareChallengeTests

structure Ran where
  code : UInt32
  printed : String
  errors : String

def Ran.output (ran : Ran) : String := ran.printed ++ ran.errors

def childEnv : Array (String × Option String) :=
  #["LEAN_PATH", "GIT_DIR", "GIT_WORK_TREE", "GIT_INDEX_FILE"].map (·, none)

def runIn (dir : System.FilePath) (cmd : String) (args : Array String) (env : Array (String × Option String) := #[])
    (input limits : String := "") : IO Ran := do
  let out ← IO.Process.output { cmd := "sh", args := #["-c", s!"ulimit -c 0; {limits}exec \"$0\" \"$@\"", cmd] ++ args
                                cwd := dir, env := childEnv ++ env } input
  return { code := out.exitCode, printed := out.stdout, errors := out.stderr }

def lakeIn (dir : System.FilePath) (args : Array String) (env : Array (String × Option String) := #[]) : IO Ran := do
  runIn dir "timeout" (#["400", (← IO.getEnv "LAKE").getD "lake"] ++ args) env

def library : Array String := #["build", "SoftwareChallenge:static", "software_challenge_lint"]

def gitIn (dir : System.FilePath) (args : Array String) : IO Ran :=
  runIn dir "git" (#["-c", "user.name=lsc-test", "-c", "user.email=lsc-test@localhost", "-c", "commit.gpgsign=false",
    "-c", "init.defaultBranch=base"] ++ args)

inductive Edit where
  | replace (file old new : String)
  | cut (file first last new : String)
  | write (file text : String)
  | copy (file target : String)

def Edit.apply (dir : System.FilePath) (edit : Edit) : IO Unit := do
  let put := fun (file text : String) => do
    if let some parent := (dir / file).parent then IO.FS.createDirAll parent
    IO.FS.writeFile (dir / file) text
  let split := fun (file text old : String) => match text.splitOn old with
    | before :: rest@(_ :: _) => pure (before, old.intercalate rest)
    | _ => throw (.userError s!"{file} does not contain `{old}`")
  match edit with
  | .replace file old new => do
    let text ← IO.FS.readFile (dir / file)
    discard <| split file text old
    put file (text.replace old new)
  | .cut file first last new => do
    let (before, rest) ← split file (← IO.FS.readFile (dir / file)) first
    let after ← if last.isEmpty then pure "" else (·.2) <$> split file rest last
    put file (before ++ new ++ last ++ after)
  | .write file text => put file text
  | .copy file target => do put target (← IO.FS.readFile (dir / file))

def manifest (lsc : System.FilePath) (more : String := "") : String :=
  s!"\{\"version\": \"1.3.0\", \"packagesDir\": \".lake/packages\", \"packages\": [{more}\{\"type\": \"path\", \
    \"scope\": \"\", \"name\": \"software_challenge\", \"manifestFile\": \"lake-manifest.json\", \
    \"inherited\": false, \"dir\": \"{lsc}\", \"copy\": false, \"configFile\": \"lakefile.lean\"}]}"

structure Context where
  lsc : System.FilePath
  root : System.FilePath

def Context.dir (context : Context) (name : String) : System.FilePath := context.root / name

def copyTree (source dir : System.FilePath) : IO Unit := do
  IO.FS.createDirAll dir
  discard <| runIn source "sh" #["-c", "cp -r * .gitignore \"$0\"", dir.toString]

def Context.copy (context : Context) (dir : System.FilePath) (program : String) (edits : List Edit) : IO Unit := do
  copyTree (context.lsc / "SoftwareChallengeTests" / "Programs" / program) dir
  IO.FS.writeFile (dir / "lake-manifest.json") (manifest context.lsc)
  (Edit.copy (context.lsc / "lean-toolchain").toString "lean-toolchain").apply dir
  for edit in edits do edit.apply dir

abbrev Check := ExceptT String IO

def expect (ran : Ran) (what : String) (code : UInt32) (says : List String) : Check Unit := do
  unless ran.code == code && says.all (ran.output.contains ·) do
    throw s!"{what} exited {ran.code} and printed\n{ran.output}\nexpected exit {code} and {says}"

def step (dir : System.FilePath) (args : Array String) (code : UInt32) (says : List String)
    (env : Array (String × Option String) := #[]) : Check String := do
  let ran ← lakeIn dir args env
  expect ran s!"`lake {" ".intercalate args.toList}` in {dir}" code says
  return ran.output

def lint : Array String := #["lint"]

def grade : Array String := #["run", "grade", "base"]

def comparator : Array String := #["comparator", "--config", ".lake/build/softwareChallenge/solver.json"]

def committed (dir : System.FilePath) (candidate : List Edit) : IO Unit := do
  for args in [#["init", "-q"], #["add", "-A"], #["commit", "-q", "-m", "base"], #["checkout", "-q", "-b", "candidate"]]
    do discard <| gitIn dir args
  for edit in candidate do edit.apply dir
  for args in [#["add", "-A"], #["commit", "-q", "--allow-empty", "-m", "candidate"]] do discard <| gitIn dir args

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
  limits : String := ""
  right : Did := { output := "text\n", files := [("log", ""), ("other", "kept")] }
  deriving BEq

def Use.run (use : Use) (dir : System.FilePath) (seconds : String := "60") : IO Did := IO.FS.withTempDir fun home => do
  for (name, text) in use.files do IO.FS.writeFile (home / name) text
  let program := (dir / ".lake" / "build" / "bin" / use.program.toLower).toString
  let ran ← runIn home "timeout" (#["-sKILL", seconds, program] ++ use.args) #[("LEAN_BACKTRACE", some "0")] use.input
    use.limits
  let files ← (← home.readDir).mapM fun file => return (file.fileName, ← IO.FS.readFile file.path)
  return { code := ran.code, output := ran.printed, errors := if ran.code < 124 then ran.errors else ""
           files := (files.qsort fun one other => one.1 < other.1).toList }

def vocabulary : String := "Drain.lean"

def outside : String := "Drain/Outside.lean"

def native : String := "Drain/Outside.c"

def challenge : String := "Drain/Challenge.lean"

def solution : String := "Drain/Solution.lean"

def drains : Use := {}

def finds : Use := { args := ["none"], files := [], right := { code := 1, errors := "drain: cannot drain none\n" } }

def drainsOther : Use := { drains with
  args := ["other"], right := { output := "kept", files := [("log", "text\n"), ("other", "")] } }

def drainsNothing : Use := { drains with args := [], right := { code := 2, files := drains.files } }

def full : String := "exec > /dev/full; trap '' XFSZ; ulimit -f 0; "

def drainsFull : Use := { drains with
  limits := full, right := { code := 1, files := drains.files, errors := "drain: cannot drain log\n" } }

def drainsLocked : Use := { drains with
  limits := "chmod a-w *; ", right := { drainsFull.right with output := "text\n" } }

def drainsLong : Use := { args := ["name.long"], files := [("name.long", "text\n")]
                          right := { output := "text\n", files := [("name.long", "")] } }

def keeps : Use := { program := "Keep", input := "kept text"
                     right := { files := [("log", "text\nkept text"), ("other", "kept")] } }

def ownsUp : Use := { keeps with
  limits := full, right := { code := 1, files := keeps.files, errors := "keep: cannot keep all of it in log\n" } }

def ownsUpToPart : Use := { ownsUp with
  limits := "trap '' XFSZ; exec prlimit --fsize=9 \"$0\" \"$@\"; "
  right := { ownsUp.right with files := [("log", "text\nkept"), ("other", "kept")] } }

def ownsUpUnread : Use := { ownsUp with limits := "exec < .; " }

def scales : Use := { program := "Scale", args := ["3", "1", "4", "1", "5", "9"], files := []
                      right := { output := "#[3.000000, 12.000000, 3.000000, 15.000000, 27.000000]\n" } }

def joins : Use := { program := "Join", args := ["log", "other"]
                     right := { output := "text\nkept", files := keeps.files } }

def requiring (name module text : String) : List Edit := [
  .replace "lakefile.lean" "require software_challenge from git"
    s!"require «{name}» from \"{name}\"\n\nrequire software_challenge from git",
  .write s!"{name}/lakefile.lean"
    s!"import Lake\nopen Lake DSL\n\npackage «{name}»\n\nlean_lib «{module}» where\n  roots := #[`{module}]\n",
  .write s!"{name}/{module}.lean" text,
  .replace "lake-manifest.json" "\"configFile\": \"lakefile.lean\"}]" (s!"\"configFile\": \"lakefile.lean\"},\n  \
    \{\"type\": \"path\", \"scope\": \"\", \"name\": \"{name}\", \"manifestFile\": \"lake-manifest.json\", \
    \"inherited\": false, \"dir\": \"{name}\", \"copy\": false, \"configFile\": \"lakefile.lean\"}]"),
  .replace ".gitignore" "/.lake\n" s!"/.lake\n/{name}/.lake\n"]

end SoftwareChallengeTests
