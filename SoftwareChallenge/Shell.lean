module

public import SoftwareChallenge.Outside
public import Std.Data.ExtTreeSet.Basic
import Std.Data.ExtTreeMap.Lemmas
import all Init.System.IO

@[expose] public section

namespace SoftwareChallenge

structure ShellAnd (Own : Type) where
  input : ByteArray := .empty
  output : ByteArray := .empty
  errors : ByteArray := .empty
  files : Std.ExtTreeMap String ByteArray := {}
  folders : Std.ExtTreeSet String := {}
  own : Own := by exact default
  deriving BEq, ReflBEq, LawfulBEq

abbrev Shell := ShellAnd Unit

namespace Shell

variable {Own : Type}

def place : String := "files-of-lake-lint"

def stay : IO Unit := do
  let here ← IO.currentDir
  unless here.fileName == some place do throw (.userError s!"the process is in {here}, not where `lake lint` put it")

def set (setOwn : Own → IO Unit) (shell : ShellAnd Own) : IO Unit := do
  stay
  discard <| (← IO.getStdin).readBinToEnd
  (← IO.getStdout).flush
  (← IO.FS.Handle.mk "../stdin" .append).write ("\n".toUTF8 ++ shell.input.extract 0 1)
  discard <| (← IO.getStdin).read 1
  (← IO.FS.Handle.mk "../stdin" .append).write (shell.input.extract 1 shell.input.size)
  for (out, name, text) in [(← IO.getStdout, "../stdout", shell.output), (← IO.getStderr, "../stderr", shell.errors)] do
    IO.FS.writeBinFile name .empty
    out.write text
  for file in ← System.FilePath.readDir "." do
    if (← file.path.symlinkMetadata).type == .dir then IO.FS.removeDirAll file.path else IO.FS.removeFile file.path
  for (name, content) in shell.files.toList do IO.FS.writeBinFile name content
  for name in shell.folders.toList do IO.FS.createDir name
  setOwn shell.own

def look (lookOwn : IO Own) : IO (ShellAnd Own) := do
  stay
  (← IO.getStdout).flush
  let (folders, files) ← (← System.FilePath.readDir ".").toList.partitionM (·.path.isDir)
  let files ← files.mapM fun file => return (file.fileName, ← IO.FS.readBinFile file.path)
  return { input := ← (← IO.getStdin).readBinToEnd, output := ← IO.FS.readBinFile "../stdout"
           errors := ← IO.FS.readBinFile "../stderr", files := .ofList files
           folders := .ofList (folders.map (·.fileName)), own := ← lookOwn }

inductive Put where
  | text (text : String)
  | bytes (bytes : ByteArray)
  | flush

@[simp] def Put.on : Put → ByteArray → ByteArray
  | .text it, old => old ++ it.toUTF8
  | .bytes it, old => old ++ it
  | .flush, old => old

def Put.to (stream : IO.FS.Stream) : Put → IO Unit
  | .text it => stream.putStr it
  | .bytes it => stream.write it
  | .flush => stream.flush

inductive Get where
  | part (count : USize)
  | all

def Get.from (stream : IO.FS.Stream) : Get → IO ByteArray
  | .part count => stream.read count
  | .all => stream.readBinToEnd

variable [Inhabited Own]

def busy : ShellAnd Own where
  input := "some\ninput".toUTF8
  output := "earlier output\n".toUTF8
  errors := "earlier errors\n".toUTF8
  files := .ofList [("name", "content".toUTF8), ("other", ⟨#[0, 255]⟩)]
  folders := .ofList ["folder"]

variable [BEq Own]

def near (after : ShellAnd Own) : List (String × ShellAnd Own) :=
  [("more input", { after with input := after.input.push 10 }),
    ("more output", { after with output := after.output.push 10 }),
    ("more errors", { after with errors := after.errors.push 10 }),
    ("one more file", { after with files := after.files.insert "one more file" .empty }),
    ("one more folder", { after with folders := after.folders.insert "one more folder" })] ++
  ((List.range (min after.output.size 64)).map fun back =>
    let place := after.output.size - 1 - back
    ("other output", { after with output := after.output.set! place (after.output.get! place + 1) })) ++
  (after.files.toList.flatMap fun (name, content) =>
    [("other content", { after with files := after.files.insert name (content.push 10) }),
      ("one file less", { after with files := after.files.erase name })]) ++
  (after.folders.toList.map fun name => ("one folder less", { after with folders := after.folders.erase name })) ++
  if after.own == default then [] else [("default own", { after with own := default })]

@[reducible] def writes (stream : BaseIO IO.FS.Stream)
    (change : ShellAnd Own → (ByteArray → ByteArray) → ShellAnd Own) : Law (ShellAnd Own) where
  call := return (← stream) |> Put.to
  allows
    | put, before, .ok (), after => after == change before put.on
    | _, _, .error _, _ => false
  samples _ := [(.text "é\n", {}), (.text "text", busy), (.bytes ⟨#[0, 255]⟩, busy), (.flush, busy)]

@[reducible] def stdout : Law (ShellAnd Own) :=
  writes IO.getStdout fun before put => { before with output := put before.output }

@[reducible] def stderr : Law (ShellAnd Own) :=
  writes IO.getStderr fun before put => { before with errors := put before.errors }

@[reducible] def stdin : Law (ShellAnd Own) where
  call := return (← IO.getStdin) |> Get.from
  allows
    | get, before, .ok chunk, after => before == { after with input := chunk ++ after.input } && match get with
      | .part count => 0 < count.toNat && count.toNat < 2 ^ 30 && (!chunk.isEmpty || before.input.isEmpty) &&
        chunk.size ≤ count.toNat
      | .all => after.input == .empty
    | _, _, .error _, _ => false
  samples _ := [(.part 1, {}), (.part 5, busy), (.part 1073741823, busy), (.all, busy),
    (.all, { input := ⟨(Array.range 200000).map (·.toUInt8)⟩ })]

@[reducible] def readBinFile : Law (ShellAnd Own) where
  call := return fun (name : String) => IO.FS.readBinFile name
  allows name before result after := after == before && match before.files[name]?, result with
    | some content, .ok read => read == content
    | none, .error _ => !name.contains '/'
    | _, _ => false
  samples _ := [("name", busy), ("other", busy), ("missing", busy), ("folder", busy)]

end Shell

@[reducible] def shellAnd {Own : Type} [BEq Own] [Inhabited Own] (laws : List (Law (ShellAnd Own)))
    (set : Own → IO Unit := fun _ => return) (look : IO Own := return default) : Outside (ShellAnd Own) where
  set := Shell.set set
  look := Shell.look look
  near := Shell.near
  laws := Shell.stdin :: Shell.stdout :: Shell.stderr :: Shell.readBinFile :: laws

@[reducible] def shell : Outside Shell := shellAnd []

macro "known" : tactic => `(tactic| first
  | ((repeat first | exact List.Mem.head _ | apply List.Mem.tail); done)
  | fail "this `Outside` has no such law. Name the `Outside` where the goal shows `?`, reduce a `match` that it shows \
      with `dsimp only [main]`, or have the owner add the law")

namespace Outside

variable {Own : Type} [BEq Own] [LawfulBEq Own] [Inhabited Own] {outside : Outside (ShellAnd Own)}
  {before : ShellAnd Own} {β : Type} {next : IO.FS.Stream → IO β} {allowed : Except IO.Error β → ShellAnd Own → Prop}

theorem Ends.writes {stream : BaseIO IO.FS.Stream}
    {change : ShellAnd Own → (ByteArray → ByteArray) → ShellAnd Own} (law : Shell.writes stream change ∈ outside.laws)
    (rest : ∀ out, (∀ put seen, outside.Runs (Shell.Put.to out put) seen () (change seen put.on)) →
      outside.Ends (next out) before allowed) : outside.Ends (stream >>= next) before allowed :=
  .get law rfl fun out acts => rest out fun put seen =>
    .mono (acts law rfl put seen ⟨.ok (), _, beq_self_eq_true _⟩) fun
      | .ok (), _, fits => ⟨rfl, eq_of_beq fits⟩

theorem Ends.stdout
    (rest : ∀ output, (∀ put seen, outside.Runs (Shell.Put.to output put) seen ()
      { seen with output := put.on seen.output }) → outside.Ends (next output) before allowed)
    (law : Shell.stdout ∈ outside.laws := by known) : outside.Ends (IO.getStdout >>= next) before allowed :=
  .writes law rest

theorem Ends.stdin
    (rest : ∀ input, (∀ count seen, 0 < count.toNat ∧ count.toNat < 2 ^ 30 →
      outside.Ends (input.read count) seen fun result after =>
        ∃ chunk, result = .ok chunk ∧ seen = { after with input := chunk ++ after.input } ∧
          (chunk.isEmpty → seen.input = .empty) ∧ chunk.size ≤ count.toNat) →
      (∀ seen, outside.Runs input.readBinToEnd seen seen.input { seen with input := .empty }) →
      outside.Ends (next input) before allowed)
    (law : Shell.stdin ∈ outside.laws := by known) : outside.Ends (IO.getStdin >>= next) before allowed := by
  refine .get law rfl fun input acts => rest input (fun count seen some => ?_) fun seen => ?_
  · refine .mono (acts law rfl (.part count) seen ⟨.ok (seen.input.extract 0 count.toNat),
      { seen with input := seen.input.extract count.toNat seen.input.size }, ?_⟩) fun
      | .ok chunk, after, fits => ⟨chunk, rfl, ?_⟩
    · simpa [some, Nat.ne_of_gt some.1, ByteArray.isEmpty, Nat.min_le_left] using (Decidable.em _).symm
    · simpa [some, ByteArray.isEmpty, Decidable.imp_iff_not_or] using fits
  · refine .mono (acts law rfl .all seen ⟨.ok seen.input, { seen with input := .empty }, by simp⟩) fun
      | .ok text, after, fits => ?_
    simp only [Bool.and_eq_true, beq_iff_eq] at fits
    exact ⟨by rw [fits.1, fits.2, ByteArray.append_empty], by rw [fits.1, ← fits.2]⟩

theorem Runs.readBinFile {name : String} {content : ByteArray} (found : before.files[name]? = some content)
    (law : Shell.readBinFile ∈ outside.laws := by known) :
    outside.Runs (IO.FS.readBinFile name) before content before :=
  .mono (.call law rfl name ⟨.ok content, before, by simp [found]⟩) fun result _ fits => by cases result <;> simp_all

theorem Fails.readBinFile {name : String} (missing : before.files[name]? = none) (plain : name.contains '/' = false)
    (law : Shell.readBinFile ∈ outside.laws := by known) :
    outside.Fails (IO.FS.readBinFile name) before before :=
  .mono (.call law rfl name ⟨.error default, before, by simp [missing, plain]⟩) fun result _ fits => by
    cases result <;> simp_all

theorem Runs.print {α : Type} [ToString α] (value : α) (law : Shell.stdout ∈ outside.laws := by known) :
    outside.Runs (IO.print value) before () { before with output := before.output ++ (toString value).toUTF8 } :=
  Ends.stdout (fun _ puts => puts (.text (toString value)) before) law

theorem Runs.println {α : Type} [ToString α] (value : α) (law : Shell.stdout ∈ outside.laws := by known) :
    outside.Runs (IO.println value) before ()
      { before with output := before.output ++ (toString value ++ "\n").toUTF8 } :=
  Runs.print (toString value ++ "\n") law

theorem Runs.eprint {α : Type} [ToString α] (value : α) (law : Shell.stderr ∈ outside.laws := by known) :
    outside.Runs (IO.eprint value) before () { before with errors := before.errors ++ (toString value).toUTF8 } :=
  Ends.writes law fun _ puts => puts (.text (toString value)) before

theorem Runs.eprintln {α : Type} [ToString α] (value : α) (law : Shell.stderr ∈ outside.laws := by known) :
    outside.Runs (IO.eprintln value) before ()
      { before with errors := before.errors ++ (toString value ++ "\n").toUTF8 } :=
  Runs.eprint (toString value ++ "\n") law

end Outside

end SoftwareChallenge
