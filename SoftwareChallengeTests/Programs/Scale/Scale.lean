module

public import SoftwareChallenge.Shell

@[expose] public section

open SoftwareChallenge

def scaled (factor : Float) (numbers : Array Float) : Array Float := numbers.map (factor * ·)

@[reducible] def printsScaled : Promise Shell where
  allows args before code after :=
    match args.mapM String.toNat? with
    | some (factor :: numbers) => code == 0 && after == { before with
        output := before.output ++ (toString (scaled (.ofNat factor) (numbers.toArray.map .ofNat)) ++ "\n").toUTF8 }
    | _ => code == 2 && after == before
  fails _ before code after := code == 1 && after.files == before.files
  samples _ := [(["3", "1", "4", "1", "5", "9"], Shell.busy), (["3", "one"], Shell.busy)]
