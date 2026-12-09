module

import ConstantFolding.Native
import SoftwareChallenge.Tests
meta import SoftwareChallenge

public section

namespace ConstantFolding

@[tests] def addAgrees_beyond_64_bits : IO Unit :=
  SoftwareChallenge.holds (addAgrees (2 ^ 70) (2 ^ 70)) "addAgrees (2 ^ 70) (2 ^ 70)"

@[tests] def addAgrees_grid : IO Unit := do
  for a in [0, 1, 2 ^ 64, 2 ^ 70] do
    for b in [7, 2 ^ 63] do
      SoftwareChallenge.holds (addAgrees a b) s!"addAgrees {a} {b}"

@[tests] def addAgrees_carry : IO Unit := do
  for a in [2 ^ 63 - 1, 2 ^ 64 - 1] do
    SoftwareChallenge.holds (addAgrees a 1) s!"addAgrees {a} 1"

end ConstantFolding
