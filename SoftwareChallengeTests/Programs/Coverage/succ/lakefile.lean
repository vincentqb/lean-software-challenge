import Lake
open Lake DSL

package «succ»

target nextO pkg : System.FilePath := do
  buildLeanO (pkg.buildDir / "next.o") (← inputTextFile (pkg.dir / "next.c"))

lean_lib «Succ» where
  moreLinkObjs := #[nextO]
