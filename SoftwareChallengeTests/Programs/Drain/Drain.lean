module

public import SoftwareChallenge.Shell

@[expose] public section

open SoftwareChallenge

def refusal (name : String) : String := "drain: cannot drain " ++ name

@[reducible] def drains : Promise Shell where
  allows args before code after :=
    match args with
    | [name] =>
      if name.contains '/' then code == 2 && after == before
      else match before.files[name]? with
        | some content => code == 0 &&
          after == { before with output := before.output ++ content, files := before.files.insert name .empty }
        | none => code == 1 && after == { before with errors := before.errors ++ (refusal name ++ "\n").toUTF8 }
    | _ => code == 2 && after == before
  fails _ before code after := code == 1 && after.files == before.files
  samples _ := [(["name"], Shell.busy), (["missing"], Shell.busy), (["folder"], Shell.busy), (["./name"], Shell.busy)]
