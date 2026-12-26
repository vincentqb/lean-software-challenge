module

import ConstantFolding
import ConstantFolding.Solution

public def main : IO Unit := IO.println (ConstantFolding.output (.add (.lit 2) (.lit 3)))
