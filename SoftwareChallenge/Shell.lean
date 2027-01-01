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

private def stay : IO Unit := do
  let here ← IO.currentDir
  unless here.fileName == some place do throw (.userError s!"the process went to {here}")

@[no_expose] def set (setOwn : Own → IO Unit) (shell : ShellAnd Own) : IO Unit := do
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
  for name in shell.folders.toList do IO.FS.createDir name
  for (name, content) in shell.files.toList do IO.FS.writeBinFile name content
  setOwn shell.own

@[no_expose] def look (lookOwn : IO Own) : IO (ShellAnd Own) := do
  stay
  (← IO.getStdout).flush
  let all ← System.FilePath.walkDir "." fun folder => return (← folder.symlinkMetadata).type == .dir
  let (folders, files) ← all.toList.partitionM (·.isDir)
  let name := fun (path : System.FilePath) => (path.toString.drop 2).toString
  let files ← files.mapM fun file => return (name file, ← IO.FS.readBinFile file)
  return { input := ← (← IO.getStdin).readBinToEnd, output := ← IO.FS.readBinFile "../stdout"
           errors := ← IO.FS.readBinFile "../stderr", files := .ofList files
           folders := .ofList (folders.map name), own := ← lookOwn }

inductive Put where
  | text (text : String)
  | bytes (bytes : ByteArray)
  | flush

@[simp] def Put.on : Put → ByteArray → ByteArray
  | .text it, old => old ++ it.toUTF8
  | .bytes it, old => old ++ it
  | .flush, old => old

@[no_expose] def anySplit (text : ByteArray) (fits : ByteArray → ByteArray → Bool) : Bool :=
  (List.range (text.size + 1)).any fun place => fits (text.extract 0 place) (text.extract place text.size)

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
  input := "so\x00me\ninput".toUTF8
  output := "earlier output\n".toUTF8
  errors := "earlier errors\n".toUTF8
  files := .ofList [("name", "content".toUTF8), ("other", ⟨#[0, 255]⟩), ("folder/name", "inside".toUTF8)]
  folders := .ofList ["folder"]

variable [BEq Own]

def near (after : ShellAnd Own) : List (String × ShellAnd Own) :=
  let others := fun (bytes : ByteArray) => (bytes.size - 64...bytes.size).toList.map fun place =>
    bytes.set! place (bytes.get! place + 1)
  [("more input", { after with input := after.input.push 10 }),
    ("more output", { after with output := after.output.push 10 }),
    ("more errors", { after with errors := after.errors.push 10 }),
    ("one more file", { after with files := after.files.insert "one more file" .empty }),
    ("one more folder", { after with folders := after.folders.insert "one more folder" })] ++
  (others after.output).map (fun output => ("other output", { after with output })) ++
  (others after.errors).map (fun errors => ("other errors", { after with errors })) ++
  (after.files.toList.flatMap fun (name, content) =>
    (s!"one file less: {name}", { after with files := after.files.erase name }) ::
      (content.push 10 :: others content).map fun content =>
        (s!"other content: {name}", { after with files := after.files.insert name content })) ++
  (after.folders.toList.map fun name =>
    (s!"one folder less: {name}", { after with folders := after.folders.erase name })) ++
  if after.own == default then [] else [("default own", { after with own := default })]

@[reducible] def writes (stream : BaseIO IO.FS.Stream) (buffers : Bool)
    (change : ShellAnd Own → Put → ShellAnd Own) : Law (ShellAnd Own) where
  call := return (← stream) |> Put.to
  allows
    | put, before, .ok (), after => after == change before put
    | _, _, .error _, _ => false
  samples _ := [(.text "é\n", {}), (.text "text", busy), (.bytes ⟨#[0, 255]⟩, busy), (.flush, busy)]
  waits _ _ := false
  cuts := if buffers then none else some fun put before after =>
    anySplit (put.on .empty) fun start _ => after == change before (.bytes start)

@[reducible] def stdout (buffers : Bool := true) : Law (ShellAnd Own) :=
  writes IO.getStdout buffers fun before put => { before with output := put.on before.output }

def say (put : Put) : IO Unit := do
  put.to (← IO.getStdout)
  (← IO.getStdout).flush

@[reducible] def says : Law (ShellAnd Own) := { stdout false with call := return say }

@[reducible] def stderr : Law (ShellAnd Own) :=
  writes IO.getStderr false fun before put => { before with errors := put.on before.errors }

@[reducible] def stdin : Law (ShellAnd Own) where
  call := return (← IO.getStdin) |> Get.from
  allows
    | .part count, before, .ok chunk, after => before == { after with input := chunk ++ after.input } &&
      (!chunk.isEmpty || before.input.isEmpty || count == 0) && chunk.size ≤ count.toNat
    | .all, before, .ok chunk, after => chunk == before.input && after == { before with input := .empty }
    | _, _, .error _, _ => false
  samples _ := [(.part 1, {}), (.part 5, busy), (.part 0, busy), (.all, busy),
    (.all, { input := ⟨(Array.range 200000).map (·.toUInt8)⟩ })]
  waits
    | .part count, before => before.input.size < count.toNat
    | .all, _ => true
  cuts := some fun _ _ _ => false

def saysMissing (error : IO.Error) : Bool :=
  error matches .noFileOrDirectory .. | .inappropriateType .. | .invalidArgument ..

@[simp] theorem some_says_missing : ∃ error, saysMissing error := ⟨.noFileOrDirectory "" 0 "", rfl⟩

@[reducible] def readBinFile : Law (ShellAnd Own) where
  call := return fun (name : String) => IO.FS.readBinFile name
  allows
    | name, before, .ok content, after => before.files[name]? == some content && after == before
    | name, before, .error error, after => before.files[name]? == none && !name.contains '/' && after == before &&
      saysMissing error
  samples _ := [("name", busy), ("other", busy), ("missing", busy), ("folder", busy)]
  waits _ _ := false
  cuts := some fun _ _ _ => false

end Shell

@[reducible] def shellAnd {Own : Type} [BEq Own] [Inhabited Own] (laws : List (Law (ShellAnd Own)))
    (set : Own → IO Unit := fun _ => return) (look : IO Own := return default) : Outside (ShellAnd Own) where
  set := Shell.set set
  look := Shell.look look
  near := Shell.near
  laws := Shell.stdin :: Shell.stdout :: Shell.says :: Shell.stderr :: Shell.readBinFile :: laws
  remains shell := { shell with input := .empty }

@[reducible] def shell : Outside Shell := shellAnd []

@[simp] theorem toString_string (text : String) : toString text = text := rfl

@[simp] theorem Shell.anySplit_iff {text : ByteArray} {fits : ByteArray → ByteArray → Bool} :
    anySplit text fits ↔ ∃ start rest, start ++ rest = text ∧ fits start rest := by
  simp only [anySplit, List.any_eq_true, List.mem_range]
  refine ⟨fun ⟨_, _, fit⟩ => ⟨_, _, by simp, fit⟩, ?_⟩
  rintro ⟨start, rest, rfl, fit⟩
  exact ⟨start.size, by simp; omega, by
    rwa [ByteArray.extract_append_eq_left rfl, ByteArray.extract_append_eq_right rfl (by simp)]⟩

theorem prints {α : Type} [ToString α] (value : α) :
    IO.print value = (do (← IO.getStdout).putStr (toString value)) ∧
      IO.println value = IO.print (toString value ++ "\n") ∧
      IO.eprint value = (do (← IO.getStderr).putStr (toString value)) ∧
      IO.eprintln value = IO.eprint (toString value ++ "\n") := ⟨rfl, rfl, rfl, rfl⟩

namespace Outside

variable {Own : Type} [BEq Own] [LawfulBEq Own] [Inhabited Own] {outside : Outside (ShellAnd Own)}
  {before : ShellAnd Own}

theorem Ends.put {stream : IO.FS.Stream} {get : BaseIO IO.FS.Stream} (gave : Gave get stream)
    {buffers : Bool} {change : ShellAnd Own → Shell.Put → ShellAnd Own}
    (law : Shell.writes get buffers change ∈ outside.laws) (put : Shell.Put)
    {allowed : Except IO.Error Unit → ShellAnd Own → Prop}
    (rest : allowed (.ok ()) (change before put)) : outside.Ends (Shell.Put.to stream put) before allowed :=
  .call (Shell.writes get buffers change) put (absurd ⟨(), _, beq_self_eq_true _⟩) fun _ _ fits => eq_of_beq fits ▸ rest

theorem Ends.print {get : BaseIO IO.FS.Stream} {buffers : Bool} {change : ShellAnd Own → Shell.Put → ShellAnd Own}
    {text : String} {allowed : Except IO.Error Unit → ShellAnd Own → Prop}
    (law : Shell.writes get buffers change ∈ outside.laws) (rest : allowed (.ok ()) (change before (.text text))) :
    outside.Ends (do (← get).putStr text) before allowed :=
  .bind (.get (Shell.writes get buffers change) fun _ gave => .put gave law (.text text) rest)

variable {allowed : Except IO.Error ByteArray → ShellAnd Own → Prop}

theorem Ends.read {input : IO.FS.Stream} {count : USize} (gave : Gave IO.getStdin input) (some : 0 < count.toNat)
    (rest : ∀ chunk left, before.input = chunk ++ left → (chunk.isEmpty → before.input = .empty) →
      chunk.size ≤ count.toNat → allowed (.ok chunk) { before with input := left })
    (law : Shell.stdin ∈ outside.laws := by known) : outside.Ends (input.read count) before allowed := by
  have some : count ≠ 0 := by grind
  refine .call Shell.stdin (.part count) (absurd ⟨before.input.extract 0 count.toNat,
      { before with input := before.input.extract count.toNat before.input.size }, ?_⟩) fun chunk after fits => ?_
  · simpa [some, ByteArray.isEmpty, Nat.min_le_left] using by grind
  · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at fits
    obtain ⟨⟨rfl, ended⟩, small⟩ := fits
    exact rest chunk after.input rfl (fun none => by simp_all [ByteArray.isEmpty]) small

theorem Ends.readBinToEnd {input : IO.FS.Stream} (gave : Gave IO.getStdin input)
    (rest : allowed (.ok before.input) { before with input := .empty })
    (law : Shell.stdin ∈ outside.laws := by known) : outside.Ends input.readBinToEnd before allowed := by
  refine .call Shell.stdin .all (absurd ⟨before.input, { before with input := .empty }, by simp⟩) fun _ _ fits => ?_
  simp_all

theorem Ends.readBinFile {name : String} (plain : name.contains '/' = false)
    (reads : ∀ content, before.files[name]? = some content → allowed (.ok content) before)
    (fails : ∀ error, before.files[name]? = none → Shell.saysMissing error → allowed (.error error) before)
    (law : Shell.readBinFile ∈ outside.laws := by known) : outside.Ends (IO.FS.readBinFile name) before allowed := by
  refine .call Shell.readBinFile name ?_ (fun content after fits => ?_) fun error after fits => ?_ <;>
    cases found : before.files[name]? <;> simp_all

syntax "steps" (" [" term,* "]")? : tactic

macro_rules | `(tactic| steps $[[$facts,*]]?) => do
  let mut inputs := #[← `(.all), ← `(.part _), ← `(.text _), ← `(()), ← `(_)]
  for _ in [0:6] do inputs := inputs.push (← `((_, $(inputs.back!))))
  let calls ← (facts.elim #[] (·.getElems)).flatMapM fun fact => return #[← `(tacticSeq| apply $fact),
    ← `(tacticSeq| (apply Runs.ends; apply $fact)), ← `(tacticSeq| refine Ends.get $fact ?_),
    ← `(tacticSeq| refine Ends.get (Law.stoppable $fact) ?_)] ++ (← inputs.mapM fun input => `(tacticSeq| first
      | refine Ends.call $fact $input ?_ ?_ ?_
      | refine Ends.lasts $fact $input ?_ ?_ ?_ ?_ ?_ (cut := ?_) (pauses := ?_)))
  `(tactic| (
    repeat' first
    | with_reducible contradiction
    | with_reducible cases ‹Stop.after .. = Stop.after ..›
    | with_reducible intro _
    | with_reducible apply Ends.ite
    | refine Ends.pure ?_
    | refine Ends.throw ?_
    | (refine .keeping fun _ same => ?_; simp only [prints, toString_string]; subst same)
    | refine Ends.print (by known) ?_
    | with_reducible refine Ends.bind ?_
    | with_reducible refine Ends.tryCatch ?_
    $[| $calls]*
    | refine Ends.get Shell.stdin fun _ _ => ?_
    | refine Ends.get Shell.stdout fun _ _ => ?_
    | refine Ends.get Shell.stderr fun _ _ => ?_
    | refine Ends.put (by assumption) (by known) (.text _) ?_
    | refine Ends.put (by assumption) (by known) (.bytes _) ?_
    | refine Ends.put (by assumption) (by known) .flush ?_
    | refine Ends.read (by assumption) ?_ fun _ _ _ _ _ => ?_
    | refine Ends.readBinToEnd (by assumption) ?_
    | refine Ends.readBinFile ?_ (fun _ _ => ?_) fun _ _ _ => ?_
    | (refine .keeping fun _ same => ?_; split <;> subst same)
    | (refine .keeping fun _ same => ?_; simp only [discard, map_const, Function.comp, map_eq_pure_bind]; subst same)
    all_goals try dsimp only [Shell.Put.on, Bool.toNat_false, Nat.add_zero]))

end Outside

end SoftwareChallenge
