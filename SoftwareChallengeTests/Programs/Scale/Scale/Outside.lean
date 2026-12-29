module

public import Scale
public import SoftwareChallenge.Shell

@[expose] public section

open SoftwareChallenge

@[extern "scale_in_place"] opaque scale (factor : Float) (numbers : FloatArray) : BaseIO FloatArray

@[reducible] def scales : Law Shell where
  call := return fun (factor, numbers) => scale factor numbers
  allows
    | (factor, numbers), before, .ok result, after => result.data = scaled factor numbers.data && after == before
    | _, _, .error _, _ => false
  samples _ := [((2, .empty), {}), ((0.1, ⟨#[1, 0.1, -3, 1e300, 7]⟩), {}),
    ((1e300, ⟨#[1e300, -1e300, 0 / 0, -0.0]⟩), {})]

@[reducible] def kernel : Outside Shell := shellAnd [scales]
