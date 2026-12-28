module

public section

@[expose] def refusal (name : String) : String := "keep: cannot keep all of it in " ++ name ++ "\n"

@[expose] def isPlain (name : String) : Bool :=
  ![".", ".."].contains name && !name.contains '/' && !name.contains '\x00' && name.utf8ByteSize < 256
