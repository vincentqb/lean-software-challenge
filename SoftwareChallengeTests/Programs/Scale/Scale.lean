module

public section

@[expose] def scaled (factor : Float) (numbers : Array Float) : Array Float := numbers.map (factor * ·)
