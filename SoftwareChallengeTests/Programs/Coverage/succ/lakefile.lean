import Lake
open Lake DSL

package «succ»

target nextO pkg : System.FilePath := do
  buildLeanO (pkg.buildDir / "next.o") (← inputTextFile (pkg.dir / "next.c"))

target nextLib pkg : Dynlib := do
  buildLeanSharedLib "next" (pkg.sharedLibDir / nameToSharedLib "next") #[← nextO.fetch] #[]

lean_lib «Succ» where
  precompileModules := true
  moreLinkLibs := #[nextLib]
