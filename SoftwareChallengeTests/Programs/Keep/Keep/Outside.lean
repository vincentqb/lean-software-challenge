module

public import Keep
public import SoftwareChallenge.Shell

@[expose] public section

open SoftwareChallenge

@[extern "keep_open"] opaque openFile (name : @& String) : IO (Except UInt32 UInt32)

@[extern "keep_write"] opaque writeFrom (descriptor : UInt32) (bytes : @& ByteArray) (start : USize) :
  IO (Except UInt32 USize)

@[extern "keep_close"] opaque close (descriptor : UInt32) : IO Unit

abbrev Desk := ShellAnd (Std.ExtTreeMap UInt32 String)

namespace Desk

def add (desk : Desk) (name : String) (bytes : ByteArray) : Desk :=
  { desk with files := desk.files.insert name (desk.files.getD name .empty ++ bytes) }

def leaving (desk : Desk) (input : ByteArray) : Desk := { desk with input }

def saying (desk : Desk) (text : String) : Desk := { desk with errors := desk.errors ++ text.toUTF8 }

partial def openAs (wanted : UInt32) (name : String) : IO Unit := do
  let .ok descriptor ← openFile name | throw (.userError s!"cannot open {name}")
  unless descriptor == wanted do
    openAs wanted name
    close descriptor

def opened : IO (Std.ExtTreeMap UInt32 String) := do
  let here ← IO.currentDir
  let links ← System.FilePath.readDir "/proc/self/fd"
  let found ← links.filterMapM fun link => do
    let .ok file ← (IO.FS.realPath link.path).toBaseIO | return none
    let name := if file.parent == some here then file.fileName else [file.toString].find? (· == "/dev/full")
    return return ((← link.fileName.toNat?).toUInt32, ← name)
  return .ofList found.toList

def setOpened (own : Std.ExtTreeMap UInt32 String) : IO Unit := do
  for (descriptor, name) in own.toList do
    close descriptor
    openAs descriptor name

def holding (name : String) : Desk := { (Shell.busy : Shell) with own := .insert {} 99 name }

@[reducible] def opens (fails : Bool) : Law Desk where
  call := return fun (name : String) => openFile name
  allows
    | name, before, .ok (.ok descriptor), after => isPlain name && name != "" && !before.own.contains descriptor &&
      after == { before.add name .empty with own := before.own.insert descriptor name }
    | name, before, .ok (.error _), after => isPlain name && (fails || name == "") && after == before
    | _, _, .error _, _ => false
  samples := [("name", Shell.busy), ("new", holding "name"), ("", Shell.busy)]

@[reducible] def writes (fails : Bool) : Law Desk where
  call := return fun (descriptor, bytes, start) => writeFrom descriptor bytes start
  allows
    | (descriptor, bytes, start), before, .ok (.ok count), after => match before.own[descriptor]? with
      | some name => isPlain name && count != 0 && start.toNat + count.toNat ≤ bytes.size &&
        after == before.add name (bytes.extract start.toNat (start.toNat + count.toNat))
      | none => false
    | (descriptor, _), before, .ok (.error _), after => fails && before.own.contains descriptor && after == before
    | _, _, .error _, _ => false
  samples := [((99, "kept".toUTF8, 0), holding "name"), ((99, "kept".toUTF8, 3), holding "other")] ++
    if fails then [((99, "kept".toUTF8, 0), holding "/dev/full")] else []

@[reducible] def closes : Law Desk where
  call := return fun descriptor => close descriptor
  allows
    | descriptor, before, .ok (), after =>
      before.own.contains descriptor && after == { before with own := before.own.erase descriptor }
    | _, _, .error _, _ => false
  samples := [(99, holding "name"), (99, holding "/dev/full")]

@[reducible] def desk (fails : Bool) : Outside Desk :=
  shellAnd [opens fails, writes fails, closes] setOpened opened

end Desk

@[reducible] def healthy : Outside Desk := Desk.desk false

@[reducible] def faulty : Outside Desk := Desk.desk true
