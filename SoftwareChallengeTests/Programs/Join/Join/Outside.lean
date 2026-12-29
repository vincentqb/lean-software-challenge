module

public import SoftwareChallenge.Shell

@[expose] public section

open SoftwareChallenge

def readAll (names : List String) : IO (List ByteArray) := do
  let tasks ← names.mapM fun (name : String) => IO.asTask (IO.FS.readBinFile name)
  tasks.mapM fun task => do IO.ofExcept (← IO.wait task)

@[reducible] def readsAll : Law Shell where
  call := return fun names => readAll names
  allows
    | names, before, .ok contents, after => names.mapM (before.files[·]?) == some contents && after == before
    | names, before, .error _, after => names.mapM (before.files[·]?) == none && !names.any (·.contains '/') &&
      after == before
  samples _ := [(["name", "missing"], Shell.busy), ((List.replicate 1000 ["name", "other"]).flatten, Shell.busy)]

@[reducible] def disk : Outside Shell := shellAnd [readsAll]
