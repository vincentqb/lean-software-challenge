module

public section

@[expose, extern "succ_next"] def next (n : UInt32) : UInt32 := n + 1

opaque limit : Nat := 0

initialize count : IO.Ref Nat ← IO.mkRef 0
