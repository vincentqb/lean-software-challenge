module

public import SoftwareChallenge.Shell

@[expose] public section

open SoftwareChallenge

@[extern "drain_empty_file"] opaque emptyFile (name : @& String) : IO Unit

@[reducible] def empties : Law Shell where
  call := return fun name => emptyFile name
  allows
    | name, before, .ok (), after =>
      before.files[name]? != none && after == { before with files := before.files.insert name .empty }
    | _, _, .error _, _ => false
  samples _ := [("name", Shell.busy), ("other", Shell.busy)]

@[reducible] def disk : Outside Shell := shellAnd [empties]
