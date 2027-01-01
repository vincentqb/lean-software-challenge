module

public import SoftwareChallenge.Shell

@[expose] public section

open SoftwareChallenge

@[reducible] def printsAll : Promise Shell where
  allows names before code after :=
    if names.any (·.contains '/') then code == 2 && after == before
    else match names.mapM (before.files[·]?) with
      | some contents => code == 0 &&
        after == { before with output := before.output ++ contents.foldl (· ++ ·) .empty }
      | none => code == 1 && after == before
  fails _ before code after := code == 1 && after.files == before.files
  samples _ := [(["name", "other", "name"], Shell.busy), (["missing", "name"], Shell.busy), (["./name"], Shell.busy)]
