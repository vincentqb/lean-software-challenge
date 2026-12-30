module

public section

@[extern "succ_next"] opaque next (n : UInt32) : UInt32

opaque limit : Nat := 0

initialize count : IO.Ref Nat ← IO.mkRef 0
