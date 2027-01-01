module

public import SoftwareChallenge.Shell

@[expose] public section

open SoftwareChallenge

abbrev Desk := ShellAnd (Std.ExtTreeMap UInt32 String)

namespace Desk

def add (desk : Desk) (name : String) (bytes : ByteArray) : Desk :=
  { desk with files := desk.files.insert name (desk.files.getD name .empty ++ bytes) }

def leaving (desk : Desk) (input : ByteArray) : Desk := { desk with input }

def refuses (desk : Desk) (name : String) : Bool := name == "" || desk.folders.contains name

def saying (desk : Desk) (text : String) : Desk := { desk with errors := desk.errors ++ text.toUTF8 }

end Desk

def refusal (name : String) : String := "keep: cannot keep all of it in " ++ name ++ "\n"

def isPlain (name : String) : Bool :=
  ![".", ".."].contains name && !name.contains '/' && !name.contains '\x00' && name.utf8ByteSize < 256

@[reducible] def keeps : Promise Desk where
  allows args before code after := before.own != {} || match args with
    | [name] =>
      if !isPlain name then code == 2 && after == before
      else if before.refuses name then code == 1 && after == before.saying (refusal name)
      else code == 0 && after == (before.leaving .empty).add name before.input
    | _ => code == 2 && after == before
  fails _ _ code _ := code == 1
  samples _ := [(["name"], Shell.busy), (["new"], Shell.busy), (["folder"], Shell.busy), ([""], Shell.busy),
    (["."], Shell.busy)]

@[reducible] def ownsUp : Promise Desk where
  allows args before code after := keeps.allows args before code after || match args with
    | [name] => isPlain name && code == 1 && (after == before.saying (refusal name) ||
      (List.range (before.input.size + 1)).any fun read => (List.range (read + 1)).any fun kept =>
        after == ((before.leaving (before.input.extract read before.input.size)).add name
          (before.input.extract 0 kept)).saying (refusal name))
    | _ => false
  fails _ _ _ _ := false
  samples := keeps.samples
  leaves _ _ _ := ["one file less: new"]
