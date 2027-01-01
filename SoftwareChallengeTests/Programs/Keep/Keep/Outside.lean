module

public import Keep

@[expose] public section

open SoftwareChallenge

@[extern "keep_open"] opaque openFile (name : @& String) : IO (Except UInt32 UInt32)

@[extern "keep_write"] opaque writeFrom (descriptor : UInt32) (bytes : @& ByteArray) (start : USize) :
  IO (Except UInt32 USize)

@[extern "keep_close"] opaque close (descriptor : UInt32) : IO Unit

namespace Desk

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
    let some descriptor := link.fileName.toNat? | return none
    let name := if file.parent == some here then file.fileName else .guard (· == "/dev/full") file.toString
    return name.map (descriptor.toUInt32, ·)
  return .ofList found.toList

def setOpened (own : Std.ExtTreeMap UInt32 String) : IO Unit := do
  for (descriptor, name) in own.toList do
    close descriptor
    openAs descriptor name

def holding (name : String) : Desk := { (Shell.busy : Shell) with own := .insert {} 99 name }

@[reducible] def opens (fails : Bool) : Law Desk where
  call := return fun (name : String) => openFile name
  allows
    | name, before, .ok (.ok descriptor), after =>
      isPlain name && !before.refuses name && !before.own.contains descriptor &&
        after == { before.add name .empty with own := before.own.insert descriptor name }
    | name, before, .ok (.error _), after => isPlain name &&
      (fails || before.refuses name || before.own != {}) && after == before
    | _, _, .error _, _ => false
  samples _ := [("name", Shell.busy), ("new", holding "name"), ("", Shell.busy), ("folder", Shell.busy)]

@[reducible] def writes (fails : Bool) : Law Desk where
  call := return fun (descriptor, bytes, start) => writeFrom descriptor bytes start
  allows
    | (descriptor, bytes, start), before, .ok (.ok count), after => match before.own[descriptor]? with
      | some name => isPlain name && count != 0 && start.toNat + count.toNat ≤ bytes.size &&
        after == before.add name (bytes.extract start.toNat (start.toNat + count.toNat))
      | none => false
    | (descriptor, bytes, start), before, .ok (.error _), after =>
      fails && start.toNat < bytes.size && before.own.contains descriptor && after == before
    | _, _, .error _, _ => false
  samples _ := [((99, "kept".toUTF8, 0), holding "name"), ((99, "kept".toUTF8, 3), holding "other")] ++
    if fails then [((99, "kept".toUTF8, 0), holding "/dev/full")] else []

@[reducible] def closes : Law Desk where
  call := return fun descriptor => close descriptor
  allows
    | descriptor, before, .ok (), after =>
      before.own.contains descriptor && after == { before with own := before.own.erase descriptor }
    | _, _, .error _, _ => false
  samples _ := [(99, holding "name"), (99, holding "/dev/full")]

@[reducible] def desk (fails : Bool) : Outside Desk :=
  shellAnd [opens fails, writes fails, closes] setOpened opened

end Desk

@[reducible] def healthy : Outside Desk := Desk.desk false

@[reducible] def faulty : Outside Desk := Desk.desk true
