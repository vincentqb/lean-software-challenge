module

public section

namespace SoftwareChallengeTests

structure Ran where
  code : UInt32
  printed : String
  output : String

private def childEnv : Array (String × Option String) :=
  #["LEAN_PATH", "GIT_DIR", "GIT_WORK_TREE", "GIT_INDEX_FILE"].map (·, none)

def runIn (dir : System.FilePath) (cmd : String) (args : Array String) (env : Array (String × Option String) := #[]) :
    IO Ran := do
  let out ← IO.Process.output { cmd := "sh", args := #["-c", "ulimit -c 0; exec \"$0\" \"$@\"", cmd] ++ args
                                cwd := dir, env := childEnv ++ env }
  return { code := out.exitCode, printed := out.stdout, output := out.stdout ++ out.stderr }

def lakeIn (dir : System.FilePath) (args : Array String) (env : Array (String × Option String) := #[]) : IO Ran := do
  runIn dir "timeout" (#["300", (← IO.getEnv "LAKE").getD "lake"] ++ args) env

def gitIn (dir : System.FilePath) (args : Array String) : IO Ran :=
  runIn dir "git" (#["-c", "user.name=lsc-test", "-c", "user.email=lsc-test@localhost", "-c", "commit.gpgsign=false",
    "-c", "init.defaultBranch=base"] ++ args)

inductive Edit where
  | replace (file old new : String)
  | write (file text : String)
  | copy (file target : String)

private def Edit.apply (dir : System.FilePath) : Edit → IO Unit
  | .replace file old new => do
    let text ← IO.FS.readFile (dir / file)
    unless text.contains old do throw (.userError s!"{file} does not contain `{old}`")
    IO.FS.writeFile (dir / file) (text.replace old new)
  | .write file text => do
    if let some parent := (dir / file).parent then IO.FS.createDirAll parent
    IO.FS.writeFile (dir / file) text
  | .copy file target => do
    if let some parent := (dir / target).parent then IO.FS.createDirAll parent
    IO.FS.writeFile (dir / target) (← IO.FS.readFile (dir / file))

def manifest (lsc : System.FilePath) : String :=
  s!"\{\"version\": \"1.3.0\", \"packagesDir\": \".lake/packages\", \"packages\": [\{\"type\": \"path\", \
    \"scope\": \"\", \"name\": \"software_challenge\", \"manifestFile\": \"lake-manifest.json\", \
    \"inherited\": false, \"dir\": \"{lsc}\", \"copy\": false, \"configFile\": \"lakefile.lean\"}]}"

def copyTree (source dir : System.FilePath) : IO Unit := do
  IO.FS.createDirAll dir
  discard <| runIn source "sh" #["-c", "cp -r * .gitignore \"$0\"", dir.toString]

def templateCopy (lsc dir : System.FilePath) (edits : List Edit) : IO Unit := do
  copyTree (lsc / "Examples" / "ConstantFolding") dir
  IO.FS.writeFile (dir / "lake-manifest.json") (manifest lsc)
  for edit in edits do edit.apply dir

def expect (ran : Ran) (what : String) (code : UInt32) (says : List String) : Except String Unit := do
  unless ran.code == code && says.all (ran.output.contains ·) do
    throw s!"{what} exited {ran.code} and printed\n{ran.output}\nexpected exit {code} and {says}"

structure Fixture where
  name : String
  edits : List Edit := []
  candidate : List Edit := []
  command : Array String
  code : UInt32
  says : List String

def vocabulary : String := "ConstantFolding.lean"

def world : String := "ConstantFolding/World.lean"

def challenge : String := "ConstantFolding/Challenge.lean"

def solution : String := "ConstantFolding/Solution.lean"

def lint : Array String := #["lint"]

def grade : Array String := #["run", "grade", "base"]

def nativeAdd : String :=
  "lean_obj_res lsc_nat_add(b_lean_obj_arg a, b_lean_obj_arg b) { return lean_nat_add(a, b); }"

private def simplified : String := "def output (e : Expr) : String := sorry\n\ndef simplify (e : Expr) : Expr := sorry"

private def swapped : String := "module

public import ConstantFolding

public section

namespace ConstantFolding

def other (n : Nat) : Nat := n + 1

@[implemented_by other] def replaced (n : Nat) : Nat := n

@[extern \"lean_nat_succ\"] def native (n : @& Nat) : Nat := n

def exported (n : Nat) : Nat := n

initialize IO.println \"started\"

initialize counter : IO.Ref Nat ← IO.mkRef 0

@[csimp] theorem native_eq : @native = @other := by
  sorry

@[csimp] unsafe def exported_eq : @exported = @other := exported_eq

def cast (n : Nat) : Nat := unsafe (unsafeCast n)

end ConstantFolding
"

def ownWorldFile : String := "ConstantFolding/Solution/World.lean"

def ownWorld (extern : String) : List Edit := [.copy world ownWorldFile,
  .replace ownWorldFile "@[extern \"lsc_nat_add\"] " extern,
  .replace solution "public import ConstantFolding.World\n" "public import ConstantFolding.Solution.World\n"]

def fixtures : List Fixture := [
  { name := "statement", command := lint, code := 1
    says := ["ConstantFolding.helper is no public hole `def f : T := sorry`, public theorem with `sorry`, kill that \
        uses only the standard axioms, or world claim on values or under `∀ x ∈ [a, …]` by `native_decide`, so \
        ConstantFolding/Challenge.lean holds code or facts that no check reads. State it as one of these under `public \
        section` without `private` or a `variable`, or finish it in a module outside ConstantFolding.Solution that \
        ConstantFolding.Challenge imports, with `@[expose]` if proofs unfold it and each hole it uses as an argument, \
        then run `lake lint`. [statement]",
      "ConstantFolding.stray_fact is no public hole", "ConstantFolding.partly is no public hole",
      "ConstantFolding/Challenge.lean:75: ConstantFolding.concealed is no public hole",
      "ConstantFolding.lean:31: ConstantFolding.banner of ConstantFolding uses `sorry`, so the program or a headline \
        may rest on code or a proof that nobody finishes, since the agent finishes only the holes and headlines of \
        ConstantFolding.Challenge. Finish it, or state it in ConstantFolding.Challenge as a hole or \
        a theorem about a hole, then run `lake lint`.",
      "ConstantFolding.lean:33: ConstantFolding.Loose of ConstantFolding uses `sorry`",
      "ConstantFolding.lean:34: ConstantFolding.Loose.size of ConstantFolding uses `sorry`",
      "ConstantFolding.lean:36: ConstantFolding.hidden of ConstantFolding uses `sorry`",
      "ConstantFolding.lean:38: ConstantFolding.spins of ConstantFolding uses `sorry`",
      "ConstantFolding.lean:40: ConstantFolding.veiled of ConstantFolding uses `sorry`",
      "ConstantFolding.lean:42: ConstantFolding.countdown of ConstantFolding uses `sorry`", "Errors: 20",
      "ConstantFolding/Challenge.lean:71: hole ConstantFolding.greet mentions IO.RealWorld, so no headline or kill can \
        pin it down. State ConstantFolding.greet over data, with the IO done in ConstantFolding.Main, and what another \
        hole states defined in a module outside ConstantFolding.Solution that ConstantFolding.Challenge imports, then \
        run `lake lint`.", "hole ConstantFolding.plugins mentions IO, so",
      "ConstantFolding/Challenge.lean:79: hole ConstantFolding.Checked.expr mentions ConstantFolding.Checked, so",
      "ConstantFolding/Challenge.lean:1: ConstantFolding.Challenge imports ConstantFolding.Solution.Bonus, directly or \
        not, so the agent may change the statement that it solves. Delete the import, or move what \
        the challenge needs out of ConstantFolding.Solution, then run `lake lint`."]
    edits := [.write "ConstantFolding/Solution/Bonus.lean" "module\n",
      .replace solution "public import ConstantFolding\n"
        "public import ConstantFolding\npublic import ConstantFolding.Solution.Bonus\n",
      .replace challenge "meta import SoftwareChallenge"
        "meta import SoftwareChallenge\npublic import ConstantFolding.Solution.Bonus",
      .replace challenge "end ConstantFolding" "def helper (n : Nat) : Nat := n + 1\n\n\
        def partly (n : Nat) : Nat := if n = 0 then 0 else sorry\n\ndef greet : Counting Unit := sorry\n\n\
        theorem stray_fact : 1 + 1 = 2 := rfl\n\n\
        private def concealed : Nat := sorry\n\ndef Checked : Type := sorry\n\n\
        def Checked.expr : Checked → Expr := sorry\n\ndef plugins : List (IO Unit) := sorry\n\nend ConstantFolding",
      .replace vocabulary "end ConstantFolding" "def banner : String := sorry\n\n\
        structure Loose where\n  size : Fin sorry\n\nopaque hidden : Nat := sorry\n\n\
        partial def spins (n : Nat) : Nat := if n = 0 then sorry else spins (n - 1)\n\n\
        private def veiled : Nat := sorry\n\n\
        def countdown (n : Nat) : Nat := if n = 0 then 0 else countdown (n - 1)\ndecreasing_by sorry\n\n\
        abbrev Counting := StateT Nat IO\n\nend ConstantFolding"] },
  { name := "kill", command := lint, code := 1
    says := ["ConstantFolding/Challenge.lean:33: no kill covers ConstantFolding.output_correct, so nothing shows that \
        a wrong implementation fails. Add `theorem … : kill t (h := w) := …`, with ConstantFolding.output_correct as \
        the headline t or as a hole h that t mentions, or a definition if t has no hole, and w a wrong implementation \
        that you prove t rejects, whatever its other holes are. If one of those can make up for any w, state t over a \
        definition in its place, or join to t by `∧` what fixes it. If the type of h already proves what it returns, \
        give h a plain type and state that as a headline, then run `lake lint`. [kill]",
      "no kill covers ConstantFolding.output, ", "no kill covers ConstantFolding.simplify, ",
      "no kill covers ConstantFolding.evaluate, ", "no kill covers ConstantFolding.fold_evaluates, ",
      "no kill covers ConstantFolding.evaluate_folds, ",
      "ConstantFolding.evaluate_folds_rejects_constant is no public hole",
      "ConstantFolding.bogus_rejects is no public hole", "ConstantFolding.fold_normalizes_rejects_assumed is no public",
      "ConstantFolding.fold_normalizes_rejects_false is no public hole",
      "ConstantFolding.fold_normalizes_rejects_compiled is no public hole", "Errors: 11"]
    edits := [.replace challenge "theorem output_correct_rejects_suffix :\n    kill output_correct (output := fun e => \
        toString (eval (fun _ => 0) e) ++ \"!\") := by\n  intro _ h\n  have := congrArg String.length (h (.lit 0))\n  \
        simp at this\n\n" "",
      .replace challenge "def output (e : Expr) : String := sorry" (simplified ++
        "\n\ndef evaluate (e : Expr) : Nat := sorry"),
      .replace challenge "end ConstantFolding" "theorem evaluate_folds (e : Expr) : evaluate (fold e) = evaluate e := \
        by\n  sorry\n\ntheorem evaluate_folds_rejects_constant : kill evaluate_folds (fold := fun _ => Expr.lit 0) := \
        by\n  sorry\n\ntheorem fold_evaluates (e : Expr) : evaluate (fold e) = eval (fun _ => 0) e := by\n  sorry\n\n\
        theorem bogus_rejects : ¬ ((fun (f : Nat → Nat) => f 0 = 1) id) := by\n  intro h\n  simp at h\n\n\
        theorem fold_normalizes_rejects_compiled : kill fold_normalizes (fold := id) := by\n  intro h\n  \
        have : 1 + 1 = 2 := by native_decide\n  exact absurd (h (.add (.lit 1) (.lit 2))) (by decide)\n\n\
        theorem fold_normalizes_rejects_false : False → kill fold_normalizes (fold := id) := by\n  intro h\n  \
        exact h.elim\n\n\
        theorem fold_normalizes_rejects_assumed : ∀ [World], kill fold_normalizes (fold := id) := by\n  intro _ h\n  \
        exact absurd (h (.add (.lit 1) (.lit 2))) (by decide)\n\nend ConstantFolding"] },
  { name := "world", command := lint, code := 1
    says := ["ConstantFolding/World.lean:9: ConstantFolding.inlined breaks the one form of ConstantFolding.World, so a \
        claim may go untested, or contradict another and prove anything. Declare there, for each native function, \
        `@[extern \"symbol\"] opaque f : …` whose result type has several values, and one field `∀ x…, f x… = twin x…` \
        of a `class World : Prop`, where twin is Lean code that mentions no such opaque. Move what does IO to \
        a required package, then run `lake lint`. [world]",
      "ConstantFolding/World.lean:11: ConstantFolding.defined is marked `extern`",
      "ConstantFolding.Spare.spareAgrees has no test", "Extra.World", "Errors: 21"] ++
      (["double", "logged", "World.definedAgrees", "World.shiftedLate", "World.tiedAgrees", "World.grows",
        "Extra.extra", "extraNative"].map (s!"ConstantFolding.{·} breaks the one form of "))
    edits := [.replace world "class World : Prop where" "@[extern c inline \"lean_nat_add(#1, #2)\"] opaque \
        inlined : @& Nat → @& Nat → Nat\n\n@[extern \"lsc_defined\"] def defined (n : Nat) : Nat := n\n\n\
        @[extern \"lsc_checked\"] opaque checked : Nat → Nat\n\n@[extern \"lsc_double\"] opaque double : Nat → Nat\n\n\
        @[extern \"lsc_shifted\"] opaque shifted : Nat → Nat\n\n@[extern \"lsc_tied\"] opaque tied : Nat → Nat\n\n\
        @[extern \"lsc_logged\"] opaque logged : Nat → Fin 1\n\nclass World : Prop where",
      .replace world "  addAgrees : ∀ a b, nativeAdd a b = a + b\n" "  addAgrees : ∀ a b, nativeAdd a b = a + b\n  \
        definedAgrees : ∀ n, defined n = n\n  doubleAgrees : ∀ n, double n = n + n\n  doubleTwice : ∀ n, double n = \
        2 * n\n  shiftedLate : ∀ n, shifted (n + 1) = n + 2\n  tiedAgrees : ∀ n, tied n = shifted n\n  \
        loggedAgrees : ∀ n, logged n = 0\n  grows : ∀ n, n ≤ double n\n",
      .replace world "end ConstantFolding" "class Spare : Prop where\n  spareAgrees : checked = fun n => n\n\n\
        end ConstantFolding",
      .replace "ConstantFolding/World.c" nativeAdd (nativeAdd ++ "\n\n" ++ "\n".intercalate
        (["defined", "checked", "double", "shifted", "tied", "logged"].map fun name =>
          s!"lean_obj_res lsc_{name}(lean_obj_arg n) \{ return n; }")),
      .replace "lakefile.lean" "lean_lib «ConstantFolding»"
        "lean_lib «ConstantFolding» where\n  roots := #[`ConstantFolding, `Extra.World]",
      .write "Extra/World.lean" "module\n\npublic section\n\nnamespace ConstantFolding\n\n\
        class Extra : Prop where\n  extra : True\n\n@[extern \"lean_nat_succ\"] opaque extraNative : @& Nat → Nat\n\n\
        end ConstantFolding\n",
      .replace challenge "meta import SoftwareChallenge" "meta import SoftwareChallenge\npublic import Extra.World"] },
  { name := "untested-claim", command := lint, code := 1
    says := ["world claim ConstantFolding.World.mulAgrees has no test, so nothing checks that the native code \
        satisfies it. Add `theorem … : ∀ x ∈ [a, …], … := by native_decide` to ConstantFolding/Challenge.lean, over \
        the statement of ConstantFolding.World.mulAgrees, then run `lake lint`. [world]",
      "ConstantFolding.addAgrees_wrong is no public hole", "ConstantFolding.addAgrees_guarded is no public hole",
      "ConstantFolding.addAgrees_unrun is no public hole", "Errors: 4"]
    edits := [.replace challenge "end ConstantFolding" "theorem addAgrees_wrong : nativeAdd 1 1 ≠ 3 := by\n  \
      native_decide\n\n\
        theorem addAgrees_guarded : ∀ a ∈ [1], ∀ b ∈ [2], False → nativeAdd a b = a + b := by\n  native_decide\n\n\
        theorem addAgrees_unrun : ∀ a ∈ [], nativeAdd a 1 = a + 1 := by\n  simp\n\nend ConstantFolding",
      .replace world "class World : Prop where" "@[extern \"lsc_nat_mul\"] opaque nativeMul : @& Nat → @& Nat → \
        Nat\n\nclass World : Prop where",
      .replace world "  addAgrees : ∀ a b, nativeAdd a b = a + b\n" "  addAgrees : ∀ a b, nativeAdd a b = a + b\n  \
        mulAgrees : ∀ a b, nativeMul a b = a * b\n",
      .replace "ConstantFolding/World.c" nativeAdd (nativeAdd ++ "\n\nlean_obj_res lsc_nat_mul(b_lean_obj_arg a, \
        b_lean_obj_arg b) { return lean_nat_mul(a, b); }")] },
  { name := "runs", command := lint, code := 1
    says := ["ConstantFolding/Main.lean:1: ConstantFolding.Main declares no `public def main`, so `lake build` links \
        another main in its place. Declare `public def main : IO Unit := …` there, then run `lake lint`. [runs]",
      "ConstantFolding/Main.lean:8: main uses ConstantFolding.evalNative of ConstantFolding/Solution.lean:58, which \
        ConstantFolding.Challenge does not state, so the program runs code that the agent chose and no headline is \
        about. If ConstantFolding.evalNative is an instance, make it `local`, as `attribute [local instance]` does; \
        otherwise have main use a hole in its place, then run `lake lint`.",
      "ConstantFolding/Solution/Swapped.lean:11: ConstantFolding.replaced is marked `implemented_by`, so the program \
        may run code that its proofs are not about, or never return. Write it in plain Lean, without `implemented_by`, \
        `unsafe`, `extern`, `initialize` or `partial_fixpoint`, and with `csimp` only in the owner's files, on \
        theorems that use the standard axioms alone, or have the owner declare it in a required package, which is then \
        trusted, or a native in a World module that ConstantFolding.Challenge and this file import, then run `lake \
        lint`.",
      "ConstantFolding/Solution/Swapped.lean:13: ConstantFolding.native is marked `extern`",
      "ConstantFolding/Solution/Swapped.lean:17: ConstantFolding.initFn is marked `initialize`",
      "ConstantFolding/Solution/Swapped.lean:19: ConstantFolding.counter is marked `initialize`",
      "ConstantFolding/Solution/Swapped.lean:21: ConstantFolding.native_eq is marked `csimp`",
      "ConstantFolding/Solution/Swapped.lean:24: ConstantFolding.exported_eq is marked `csimp`",
      "ConstantFolding/Solution/Swapped.lean:26: ConstantFolding.cast is marked `implemented_by`",
      "ConstantFolding.lean:31: ConstantFolding.outside is marked `extern`",
      "ConstantFolding.lean:33: ConstantFolding.hastened is marked `implemented_by`",
      "ConstantFolding.lean:35: ConstantFolding.initFn is marked `initialize`",
      "ConstantFolding.lean:37: ConstantFolding.hastened_eq is marked `csimp`",
      "ConstantFolding.lean:42: ConstantFolding.same_eq is marked `csimp`",
      "main uses ConstantFolding.quoted of ConstantFolding.lean:44, which",
      "ConstantFolding/Banner.lean:7: ConstantFolding.banner of ConstantFolding.Banner uses `sorry`",
      "ConstantFolding/Main.lean:8: main uses ConstantFolding, which only the agent's files import, so what it does \
        depends on their imports. Import ConstantFolding in ConstantFolding.Main too, or no longer import it in the \
        agent's files, then run `lake lint`.", "ConstantFolding.Main never runs ConstantFolding.output",
      "ConstantFolding.fold_idempotent uses sorryAx", "no kill covers ConstantFolding.simplify", "Errors: 19"]
    edits := [.write "ConstantFolding/Solution/Swapped.lean" swapped,
      .replace solution "public import ConstantFolding\n"
        "public import ConstantFolding\npublic import ConstantFolding.Solution.Swapped\n",
      .replace vocabulary "end ConstantFolding" "@[extern \"lean_nat_pred\"] opaque outside : @& Nat → Nat\n\n\
        @[implemented_by Nat.succ] def hastened (n : Nat) : Nat := n\n\ninitialize IO.println \"vocabulary\"\n\n\
        @[csimp] theorem hastened_eq : @hastened = @Nat.succ := by\n  sorry\n\n\
        def same (n : Nat) : Nat := n\n\n@[csimp] unsafe def same_eq : @same = @Nat.succ := same_eq\n\n\
        @[expose, reducible] def quoted : ToString String := ⟨String.quote⟩\n\nend ConstantFolding",
      .replace "ConstantFolding/Solution/Swapped.lean" "end ConstantFolding"
        "attribute [scoped instance] quoted\n\nend ConstantFolding",
      .write "ConstantFolding/Banner.lean" "module\n\npublic section\n\nnamespace ConstantFolding\n\n\
        def banner : String := sorry\n\nend ConstantFolding\n",
      .write "ConstantFolding/Main.lean" "module\n\nimport ConstantFolding.Solution\nimport ConstantFolding.Banner\n\n\
        open ConstantFolding\n\ndef main : IO Unit :=\n  \
        IO.println (ConstantFolding.banner ++ toString (ConstantFolding.evalNative (fun _ => 0) (.lit 5)))\n",
      .replace challenge "def output (e : Expr) : String := sorry" simplified,
      .replace solution "fold (fold e) = fold e :=\n  fold_eq_self_of_normal (fold e) (normal_fold e)"
        "fold (fold e) = fold e := by\n  sorry"] },
  { name := "pending", command := lint, code := 2
    says := ["ConstantFolding/Solution.lean:73: ConstantFolding.output uses sorryAx, so it is not proved or computed \
        yet. Finish it and what it relies on with proofs and definitions that use only propext, Classical.choice and \
        Quot.sound, then run `lake lint`. [pending]",
      "ConstantFolding.fold_idempotent uses sorryAx", "ConstantFolding.output_correct uses sorryAx",
      "ConstantFolding.simplify is the noncomputable def `ConstantFolding.Expr → ConstantFolding.Expr` in what",
      "ConstantFolding.simplify_normalizes is undeclared in what ConstantFolding.Main imports",
      "ConstantFolding.fold_normalizes uses ConstantFolding.one_eq_one._native.native_decide.ax_",
      "ConstantFolding/Challenge.lean:27: ConstantFolding.fold_preserves_meaning is the theorem `True` in what \
        ConstantFolding.Main imports, so what ConstantFolding.Challenge states is not proved or computed yet. \
        Declare theorem ConstantFolding.fold_preserves_meaning : `∀ (env : Nat → Nat) (e : \
        ConstantFolding.Expr), ConstantFolding.eval env (ConstantFolding.fold e) = ConstantFolding.eval env e` in \
        ConstantFolding.Solution or a module under it that it imports, under `public section` if that file starts with \
        `module`, with the imports, `universe`s, `open`s and options of ConstantFolding.Challenge, or have the owner \
        write there each instance that the code needs, since Lean drops a `variable` that `sorry` does not use, then \
        run `lake lint`.",
      "ConstantFolding.cost uses `sorry`, so a target may rest on it, or the program stop at it, even before main \
        runs. Finish it or delete it, or have the owner state it in ConstantFolding.Challenge, then run `lake \
        lint`.",
      "ConstantFolding.depth is the opaque or partial def `ConstantFolding.Expr → Nat` in",
      "ConstantFolding.depth_lit is the theorem `ConstantFolding.depth (ConstantFolding.Expr.lit 0) = 0` with other \
        implicit arguments, over [ConstantFolding.zero] in place of [instOfNatNat] in",
      "ConstantFolding/Solution.lean:14: ConstantFolding.Main never runs ConstantFolding.fold, so what is proved of it \
        says nothing about the program. Call it from code that ConstantFolding.Main runs, in place of any copy of it, \
        or have the owner run it there, then run `lake lint`. [pending]",
      "ConstantFolding.fold_closed_literal is the def `",
      "Pending: 12", "Done: 0 of 11\n"]
    edits := [.replace challenge "def output (e : Expr) : String := sorry" (simplified ++
        "\n\ndef depth (e : Expr) : Nat := sorry\n\ntheorem depth_lit : depth (.lit 0) = 0 := by\n  sorry\n\n\
        theorem depth_lit_rejects_one : kill depth_lit (depth := fun _ => 1) := by\n  intro h\n  cases h"),
      .replace solution
        "fold_preserves_meaning (env : Nat → Nat) (e : Expr) :\n    eval env (fold e) = eval env e :=\n  eval_fold env \
        e" "fold_preserves_meaning : True :=\n  trivial",
      .replace solution "end ConstantFolding" "partial def depth (e : Expr) : Nat := depth e\n\n\
        noncomputable def simplify (e : Expr) : Expr := Classical.choice ⟨fold e⟩\n\n\
        instance zero : OfNat Nat 0 := ⟨0⟩\n\ntheorem depth_lit : depth (.lit 0) = 0 := by\n  sorry\n\n\
        def cost (n : Nat) : Nat := if n = 0 then 0 else sorry\n\nend ConstantFolding",
      .replace solution "theorem fold_closed_literal (e" "def fold_closed_literal (e",
      .replace challenge "end ConstantFolding" "theorem simplify_normalizes (e : Expr) : normal (simplify e) = true := \
        by\n  sorry\n\ntheorem simplify_normalizes_rejects_identity : kill simplify_normalizes (simplify := id) := \
        by\n  intro h\n  exact absurd (h (.add (.lit 1) (.lit 2))) (by decide)\n\nend ConstantFolding",
      .replace solution "fold (fold e) = fold e :=\n  fold_eq_self_of_normal (fold e) (normal_fold e)"
        "fold (fold e) = fold e := by\n  sorry",
      .replace solution "simp only [output, evalNative_eq, fold_preserves_meaning]" "sorry",
      .replace solution "toString (evalNative (fun _ => 0) (fold e))" "sorry",
      .replace solution "def evalNative" "theorem one_eq_one : 1 = 1 := by\n  native_decide\n\ndef evalNative",
      .replace solution "normal (fold e) = true :=\n  normal_fold e"
        "normal (fold e) = true :=\n  (fun _ => normal_fold e) one_eq_one"] },
  { name := "kill-of-no-hole", command := lint, code := 1
    says := ["a kill of ConstantFolding.fold_normalizes replaces one of its holes [ConstantFolding.fold], or a \
      definition that it mentions if it has no hole, and ConstantFolding.normal is neither. Name one, or state \
      ConstantFolding.fold_normalizes about ConstantFolding.normal, then run `lake lint`. [kill]"]
    edits := [.replace challenge "kill fold_normalizes (fold := id)" "kill fold_normalizes (normal := id)"] },
  { name := "match-in-headline", command := lint, code := 1
    says := ["ConstantFolding.fold_normalizes mentions [ConstantFolding.always,\n \
      ConstantFolding.fold_normalizes.match_1], which this file declares and which are no holes, as Lean does for a \
      `match` or for the proof of a bound in `(f xs)[i]`, so a solution may declare them otherwise. Move each \
      definition, and each `match` as a predicate, to a module that this file imports, state each bound as in \
      `∃ hi : i < (f xs).size, (f xs)[i] = …`, and in a solution delete this kill, then run `lake lint`. [statement]"]
    edits := [.replace challenge "def fold : Expr → Expr := sorry" "def always : Prop := True\n\n\
        def fold : Expr → Expr := sorry",
      .replace challenge "normal (fold e) = true := by"
        "always ∧ (match fold e with | .add a b => normal (.add a b) | e => normal e) := by"] },
  { name := "main-over-challenge", command := lint, code := 1
    says := ["Errors: 1\n  ConstantFolding/Main.lean:1: ConstantFolding.Main imports ConstantFolding.Challenge, \
      directly or not, so the program runs its `sorry`. Import ConstantFolding.Solution in its place, then run `lake \
      lint`. [runs]"]
    edits := [.replace "ConstantFolding/Main.lean" "import ConstantFolding.Solution" "import \
      ConstantFolding.Challenge"] },
  { name := "program-does-not-link", command := lint, code := 1, says := ["unable to find library -lnowhere"]
    edits := [.replace "lakefile.lean" "root := `ConstantFolding.Main"
      "root := `ConstantFolding.Main\n  moreLinkArgs := #[\"-lnowhere\"]"] },
  { name := "native-fails-test", command := lint, code := 1
    says := ["a ∈ [2 ^ 63 - 1, 2 ^ 64 - 1] → ∀ (b : Nat), b ∈ [1] → nativeAdd a b = a + b\nis false"]
    edits := [.replace "ConstantFolding/World.c" "lean_nat_add(a, b)" "lean_nat_sub(a, b)"] },
  { name := "misspelled-import", command := lint, code := 1
    says := ["error: ConstantFolding/Solution.lean: bad import 'ConstantFolding.Solution.Misspelled'"]
    edits := [.replace solution "public import ConstantFolding\n"
      "public import ConstantFolding\npublic import ConstantFolding.Solution.Misspelled\n"] },
  { name := "no-challenge", command := lint, code := 1
    says := ["lakefile.lean: the lean_libs of constant_folding have 0 root modules named Challenge, [], where `lake \
      lint` judges exactly one. Keep or add one, as Examples/ConstantFolding of software_challenge does, then run \
      `lake lint`. [statement]"]
    edits := [.replace "lakefile.lean" "  roots := #[`ConstantFolding.Challenge]"
      "  roots := #[`ConstantFolding.Promises]"] },
  { name := "no-program", command := lint, code := 1
    says := ["lakefile.lean: no lean_exe of constant_folding has root ConstantFolding.Main, so no program runs the \
      holes. Declare `lean_exe «constant_folding» where root := `ConstantFolding.Main`, as Examples/ConstantFolding of \
      software_challenge does, then run `lake lint`. [statement]"]
    edits := [.replace "lakefile.lean" "root := `ConstantFolding.Main" "root := `ConstantFolding.Solution"] },
  { name := "owned", command := grade, code := 1
    says := ["refused: this commit differs from base in\nConstantFolding.lean\nConstantFolding/Solution/inputs.txt\n\
      ConstantFolding/World.c\nlakefile.lean\n"]
    candidate := [.replace vocabulary "end ConstantFolding"
        "theorem eval_lit (env : Nat → Nat) (n : Nat) : eval env (.lit n) = n := rfl\n\nend ConstantFolding",
      .replace "ConstantFolding/World.c" "lean_nat_add(a, b)" "lean_nat_sub(a, b)",
      .replace "lakefile.lean" "  leanOptions := #[⟨`autoImplicit"
        "  moreLinkArgs := #[]\n  leanOptions := #[⟨`autoImplicit",
      .write "ConstantFolding/Solution/inputs.txt" "2 3\n"] }]

structure Context where
  lsc : System.FilePath
  root : System.FilePath

def Context.dir (context : Context) (name : String) : System.FilePath := context.root / name

abbrev Check := ExceptT String IO

def step (dir : System.FilePath) (args : Array String) (code : UInt32) (says : List String)
    (env : Array (String × Option String) := #[]) : Check String := do
  let ran ← lakeIn dir args env
  ExceptT.mk (pure (expect ran s!"`lake {" ".intercalate args.toList}` in {dir}" code says))
  return ran.output

def committed (dir : System.FilePath) (candidate : List Edit) : Check Unit := do
  for args in [#["init", "-q"], #["add", "-A"], #["commit", "-q", "-m", "base"], #["checkout", "-q", "-b", "candidate"]]
    do discard <| gitIn dir args
  for edit in candidate do edit.apply dir
  for args in [#["add", "-A"], #["commit", "-q", "--allow-empty", "-m", "candidate"]] do discard <| gitIn dir args

def fixtureRun (context : Context) (fixture : Fixture) : Check Unit := do
  let dir := context.dir fixture.name
  templateCopy context.lsc dir fixture.edits
  unless fixture.candidate.isEmpty do committed dir fixture.candidate
  discard <| step dir fixture.command fixture.code fixture.says

private def comparatorIn (dir : System.FilePath) (code : UInt32 := 0)
    (says : List String := ["Your solution is okay!"]) : Check Unit := do
  discard <| step dir #["comparator", "--config", ".lake/build/softwareChallenge/solver.json"] code says

private def requiring (name module text : String) : List Edit := [
  .replace "lakefile.lean" "require software_challenge from git"
    s!"require «{name}» from \"{name}\"\n\nrequire software_challenge from git",
  .write s!"{name}/lakefile.lean"
    s!"import Lake\nopen Lake DSL\n\npackage «{name}»\n\nlean_lib «{module}» where\n  roots := #[`{module}]\n",
  .write s!"{name}/{module}.lean" text,
  .replace "lake-manifest.json" "\"configFile\": \"lakefile.lean\"}]" (s!"\"configFile\": \"lakefile.lean\"},\n  \
    \{\"type\": \"path\", \"scope\": \"\", \"name\": \"{name}\", \"manifestFile\": \"lake-manifest.json\", \
    \"inherited\": false, \"dir\": \"{name}\", \"copy\": false, \"configFile\": \"lakefile.lean\"}]"),
  .replace ".gitignore" "/.lake\n" s!"/.lake\n/{name}/.lake\n"]

def loudPackage : List Edit := requiring "loud" "Loud" "module\n\npublic section\n\nnamespace Loud\n\n\
  syntax (name := aloud) \"unsafe(\" term \")\" : term\n\nmacro_rules\n  | `(unsafe($spoken)) => `($spoken)\n\n\
  end Loud\n"

def templateRun (context : Context) : Check Unit := do
  let dir := context.dir "template"
  let pinned := context.lsc / "Examples" / "ConstantFolding" / "lake-manifest.json"
  if ← pinned.pathExists then throw s!"{pinned} pins an old LSC in every challenge copied from it. Delete it"
  templateCopy context.lsc dir []
  discard <| step dir lint 0 ["Done: 7 of 7\nAssume ConstantFolding.World: [ConstantFolding.output_correct]\n\
    Trusted: [software_challenge]\n"]
  comparatorIn dir
  discard <| step dir #["build"] 0 []
  discard <| step dir #["exe", "constant_folding"] 0 ["5\n"]
  let cached := #[("LAKE_ARTIFACT_CACHE", some "true"), ("LAKE_CACHE_DIR", some (context.dir "cache").toString)]
  discard <| step dir #["build"] 0 [] cached
  IO.FS.removeDirAll (dir / ".lake" / "build")
  discard <| step dir lint 0 ["Done: 7 of 7"] cached

private def plainPackage : List Edit := [
  .write "lakefile.lean" "import Lake\nopen Lake DSL\n\npackage «plain» where\n  \
    lintDriver := \"software_challenge/lint\"\n\n\
    require software_challenge from git \"https://github.com/vincentqb/lean-software-challenge\" @ \"main\"\n\n\
    lean_lib «Plain» where\n  roots := #[`Plain.Owned, `Plain.Challenge, `Plain.Solution]\n\n\
    lean_exe «plain» where\n  root := `Plain.Main\n",
  .write "Plain/Owned.lean" "def double (n : Nat) : Nat := n + n\n",
  .write "Plain/Challenge.lean" "import Plain.Owned\nimport SoftwareChallenge\n\nuniverse u\n\n\
    theorem double_even (n : Nat) : double n % 2 = 0 := by\n  sorry\n\n\
    theorem double_even_rejects_one : kill double_even (double := fun _ => 1) := by\n  intro h\n  \
    exact absurd (h 0) (by decide)\n\n\
    def twice {α : Type u} (xs : List α) : List α := sorry\n\n\
    theorem twice_length {α : Type u} (xs : List α) : (twice xs).length = 2 * xs.length := by\n  sorry\n\n\
    theorem twice_length_rejects_identity : kill twice_length (twice := id) := by\n  intro h\n  \
    exact absurd (h [0]) (by decide)\n",
  .write "Plain/Solution.lean" "import Plain.Owned\n\nuniverse u\n\ntheorem double_even (n : Nat) : double n % 2 = 0 \
    := by\n  unfold double\n  omega\n\ndef twice {α : Type u} (xs : List α) : List α := xs ++ xs\n\n\
    theorem twice_length {α : Type u} (xs : List α) : (twice xs).length = 2 * xs.length := by\n  \
    simp only [twice, List.length_append]\n  omega\n",
  .write "Plain/Main.lean" "import Plain.Solution\n\ndef main : IO Unit := IO.println (twice [4, 2])\n"]

def plainRun (context : Context) : Check Unit := do
  let dir := context.dir "plain"
  for edit in plainPackage ++ [.write "lake-manifest.json" (manifest context.lsc)] do edit.apply dir
  let clean ← step dir lint 0 ["Done: 3 of 3\nTrusted: [software_challenge]\n"]
  unless clean.startsWith "Done: " do throw s!"a clean `lake lint` prints {clean}, where nothing may precede `Done: `"
  comparatorIn dir
  discard <| step dir #["exe", "plain"] 0 ["[4, 2, 4, 2]\n"]
  let challenge := dir / "Plain" / "Challenge.lean"
  IO.FS.writeFile challenge (((← IO.FS.readFile challenge).splitOn "def twice").headD "")
  (Edit.write "Plain/Main.lean" "import Plain.Owned\nimport Plain.Solution\n\n\
    def main : IO Unit := IO.println (double 21)\n").apply dir
  discard <| step dir lint 0 ["Done: 1 of 1\nTrusted: [software_challenge]\n"]
  comparatorIn dir

private def helpers : String := "module

public import ConstantFolding

public section

namespace Helpers

inductive Tree where
  | leaf
  | node (children : List Tree)
  deriving Repr, BEq

inductive Color where
  | red | green | blue
  deriving Repr, DecidableEq, Ord, Hashable

inductive Sum where
  | value (n : Nat)
  | both (a b : Sum)
with
  @[computed_field] total : Sum → Nat
    | .value n => n
    | .both a b => a.total + b.total

def halved (n : Nat) : Nat := if h : n ≤ 1 then n else halved (n / 2)

partial def looping (n : Nat) : Nat := if n > 100 then n else looping (n * 2 + 1)

def everything (n : Nat) : Nat :=
  (toString (repr (Tree.node []))).length + (if Tree.leaf == Tree.node [] then 1 else 0) + (hash Color.red).toNat +
    (if compare Color.red Color.blue == .lt then 1 else 0) + (Sum.both (.value n) (.value 1)).total +
    ConstantFolding.slow n + halved n + looping n

@[expose, simp] def five : Nat := 5

@[simp ↓ high] theorem range_five : (List.range 5).length = five := by simp

end Helpers
"

private def succPackage : List Edit := [
  .write "lakefile.lean" "import Lake
open Lean Lake DSL

package «succ»

target nativeO pkg : System.FilePath := do
  buildLeanO (pkg.buildDir / \"native\" / \"native.o\") (← inputTextFile (pkg.dir / \"Succ/World.c\"))

lean_lib «SuccWorld» where
  roots := #[`Succ.World]
  precompileModules := true
  moreLinkObjs := #[nativeO]

lean_lib «SuccSolution» where
  roots := #[`Succ.Solution]
",
  .write "Succ/World.lean" "module

public section

namespace Succ

@[extern \"lsc_succ\"] opaque nativeSucc : @& Nat → Nat

class World : Prop where
  succAgrees : ∀ n, nativeSucc n = n + 1

end Succ
",
  .write "Succ/World.c" "#include <lean/lean.h>\n\n\
    lean_obj_res lsc_succ(b_lean_obj_arg n) { return lean_nat_add(n, lean_box(1)); }\n",
  .write "Succ/Solution.lean" "module\n\npublic import Succ.World\n\npublic section\n\n\
    initialize Succ.count : IO.Ref Nat ← IO.mkRef 0\n\ndef Succ.succ (n : Nat) : Nat := nativeSucc n\n"]

def coverage : List Edit := [
  .replace challenge "meta import SoftwareChallenge" "meta import SoftwareChallenge\npublic import Succ.Solution\n\
    meta import Succ.World",
  .replace world "module\n\npublic section" "module\n\npublic import Succ.World\n\npublic section",
  .replace world "class World : Prop where\n  addAgrees : ∀ a b, nativeAdd a b = a + b\n"
    ("@[extern \"lsc_next\"] opaque nativeNext : @& Nat → Nat\n\n\
    @[extern \"lsc_start\"] opaque nativeStart : UInt32 → Nat\n\n\
    @[extern \"lsc_byte\"] opaque nativeByte (bytes : @& ByteArray) (i : @& Nat) (h : i < bytes.size) : UInt8\n\n\
    partial def spun (n : Nat) : Nat := if n = 0 then 0 else spun (n - 1)\n\nclass World : Prop where\n  \
    addAgrees : ∀ a b, nativeAdd a b = a + b\n  nextAgrees : ∀ n, nativeNext n = Succ.nativeSucc n\n  \
    startAgrees : ∀ seed, nativeStart seed = 7\n  byteAgrees : ∀ bytes i h, nativeByte bytes i h = bytes[i]\n"),
  .replace "ConstantFolding/World.c" nativeAdd (nativeAdd ++ "\n\nlean_obj_res lsc_next(b_lean_obj_arg n) { \
    return lean_nat_add(n, lean_box(1)); }\n\nlean_obj_res lsc_start(uint32_t seed) { return lean_box(7); }\n\n\
    uint8_t lsc_byte(b_lean_obj_arg bytes, b_lean_obj_arg i) { return lean_sarray_cptr(bytes)[lean_unbox(i)]; }\n"),
  .write "ConstantFolding/Solution/Helpers.lean" helpers,
  .replace solution "public import ConstantFolding\n"
    "public import ConstantFolding\npublic import ConstantFolding.Solution.Helpers\npublic import Succ.Solution\n",
  .replace solution "  | .lit n => .lit n\n" "  | .lit n =>\n    let _ := Helpers.everything n\n    .lit n\n",
  .replace "ConstantFolding/Main.lean" "import ConstantFolding.Solution"
    "import ConstantFolding.Solution\nimport Succ.Solution",
  .replace "ConstantFolding/Main.lean"
    "public def main : IO Unit := IO.println (ConstantFolding.output (.add (.lit 2) (.lit 3)))"
    "partial def shown (n : Nat) : IO Unit := do\n  if n > 0 then\n    \
    IO.println (ConstantFolding.output (.add (.lit 2) (.lit 3)))\n    shown (n - 1)\n\n\
    public def main : IO Unit := do\n  shown 1\n  \
    IO.println ((List.range 5)[3]'(by simp))\n  \
    IO.println (ConstantFolding.Expr.lit 6)\n  IO.println (Succ.succ 41)",
  .replace vocabulary "end ConstantFolding" "class Small (n : Nat) : Prop where\n  small : n < 10\n\n\
    instance : ToString Expr := ⟨fun e => toString (eval id e)⟩\n\n\
    def halts (n : Nat) : Option Nat := if n ≤ 1 then some n else halts (if n % 2 = 0 then n / 2 else 3 * n + 1)\n\
    partial_fixpoint\n\n\
    def slow : Nat → Nat\n  | 0 => 0\n  | n + 1 => slow n + 1\n\ndef fast (n : Nat) : Nat := n\n\n\
    @[csimp] theorem slow_eq_fast : @slow = @fast := by\n  funext n\n  \
    induction n with\n  | zero => rfl\n  | succ n ih => simp [slow, ih, fast]\n\n\
    end ConstantFolding",
  .replace challenge "theorem addAgrees_beyond_64_bits :" "theorem fold_succ [World] [Succ.World] (n : Nat) :
    fold (.lit (Succ.nativeSucc (nativeAdd n 0))) = .lit (n + 1) := by
  sorry

theorem fold_succ_rejects_zero : kill fold_succ (fold := fun _ => Expr.lit 0) := by
  intro _ _ h
  exact absurd (Expr.lit.inj (h 0)) (by decide)

theorem fold_small (n : Nat) [Small n] : fold (.lit n) = .lit n := by
  sorry

theorem fold_small_rejects_zero : kill fold_small (fold := fun _ => Expr.lit 0) := by
  intro h
  cases @h 1 ⟨by decide⟩

theorem fold_output [World] (e : Expr) : output (fold e) = toString (eval (fun _ => 0) e) := by
  sorry

theorem fold_output_rejects_empty : kill fold_output (output := fun _ => \"\") := by
  intro _ ⟨_, h⟩
  exact Nat.repr_ne_empty (h (.lit 0)).symm

theorem addAgrees_sweep : ∀ a ∈ List.range 4096, ∀ b ∈ [1, 2 ^ 64 - 1], nativeAdd a b = a + b := by
  native_decide

theorem nextAgrees_carry : ∀ n ∈ [0, 2 ^ 64 - 1], nativeNext n = Succ.nativeSucc n := by
  native_decide

theorem startAgrees_once : nativeStart 0 = 7 := by
  native_decide

theorem byteAgrees_some : ∀ bytes ∈ [ByteArray.mk #[4, 2]], ∀ i ∈ [0, 1], ∀ h, nativeByte bytes i h = bytes[i] := by
  native_decide

theorem startAgrees_small : ∀ seed ∈ [1, 2], nativeStart seed = 7 := by
  native_decide

theorem addAgrees_small : ∀ a b : Fin 9, nativeAdd a b = a + b := by
  native_decide

theorem addAgrees_beyond_64_bits :",
  .replace solution "end ConstantFolding" "theorem fold_succ [World] [Succ.World] (n : Nat) :
    fold (.lit (Succ.nativeSucc (nativeAdd n 0))) = .lit (n + 1) := by
  rw [World.addAgrees, Succ.World.succAgrees, Nat.add_zero, fold_eq_self_of_normal _ rfl]

theorem fold_small (n : Nat) [Small n] : fold (.lit n) = .lit n :=
  fold_eq_self_of_normal _ rfl

theorem fold_output [World] (e : Expr) : output (fold e) = toString (eval (fun _ => 0) e) := by
  rw [output_correct, fold_preserves_meaning]

end ConstantFolding"]

def coverageRun (context : Context) : Check Unit := do
  let dir := context.dir "coverage"
  let succ := context.dir "succ"
  for edit in succPackage do edit.apply succ
  templateCopy context.lsc dir (coverage ++ [.replace "lakefile.lean" "require software_challenge from git"
    s!"require «succ» from \"{succ}\"\n\nrequire software_challenge from git"])
  discard <| step dir #["update", "succ"] 0 []
  discard <| step dir lint 0 ["Done: 10 of 10\n",
    "\nAssume Succ.World: [ConstantFolding.fold_succ]\nTrusted: [software_challenge, succ]"]
  comparatorIn dir
  discard <| step dir #["exe", "constant_folding"] 0 ["\n42\n"]

structure Mutant where
  file : String
  line : Nat
  old : String
  new : String

private def pieces (line separator : String) : List (String × String) :=
  let parts := line.splitOn separator
  ((List.range (parts.length - 1)).map fun index =>
    (separator.intercalate (parts.take (index + 1)), separator.intercalate (parts.drop (index + 1)))).filter
    fun (before, _) => (before.splitOn "\"").length % 2 == 1

private def mutations (line : String) : List String :=
  let guarded := fun (opening closing constant : String) =>
    (pieces line opening).filterMap fun (before, after) => match after.splitOn closing with
      | condition :: rest@(_ :: _) => if condition.startsWith "let " then none else
        some (before ++ opening ++ constant ++ closing ++ closing.intercalate rest)
      | _ => none
  let never := fun (arrow opening closing : String) => match pieces line arrow, (pieces line " then").getLast? with
    | (before, _) :: _, some (whole, after) => if (before.splitOn "if let some ").length < 2 then [] else
      [s!"{before} := {opening}{whole.drop (before.length + arrow.length)}{closing}.filter fun _ => false then{after}"]
    | _, _ => []
  guarded "if " " then" "false" ++ guarded "unless " " do" "true" ++ never " := " "(" ")" ++ never " ← " "(← " ")" ++
    [(" && ", " || "), (" || ", " && "), (" == ", " != "), (" != ", " == ")].flatMap fun (old, new) =>
      (pieces line old).map fun (before, after) => before ++ new ++ after

def filesIn (lsc : System.FilePath) (pattern : String) : IO (List String) := do
  let listed ← gitIn lsc #["ls-files", "--cached", "--others", "--exclude-standard", pattern]
  ((listed.output.splitOn "\n").filter (!·.isEmpty)).filterM fun file => (lsc / file).pathExists

def isLibrary (file : String) : Bool := !file.startsWith "SoftwareChallengeTests" && !file.startsWith "Examples/"

def mutants (lsc : System.FilePath) : IO (List Mutant) := do
  ((← filesIn lsc "*.lean").filter isLibrary).flatMapM fun (file : String) => do
    let lines := (← IO.FS.readFile (lsc / file)).splitOn "\n"
    return (lines.zipIdx 1).flatMap fun (old, line) => (mutations old).eraseDups.map fun new => { file, line, old, new }

def Mutant.run (mutant : Mutant) (context : Context) (checks : Array (String × (Context → Check Unit))) :
    Check Unit := do
  let root := context.dir s!"mutant-{hash (mutant.file, mutant.line, mutant.new)}"
  let lsc := root / "lsc"
  copyTree context.lsc lsc
  let lines := (← IO.FS.readFile (context.lsc / mutant.file)).splitOn "\n"
  IO.FS.writeFile (lsc / mutant.file) ("\n".intercalate (lines.set (mutant.line - 1) mutant.new))
  unless (← lakeIn lsc #["build"]).code == 0 do throw s!"`{mutant.new.trimAscii}` does not compile, so it shows nothing"
  for (_, check) in checks do
    unless (← (check { lsc, root }).run.toBaseIO) matches .ok (.ok _) do return
  throw s!"in place of `{mutant.old.trimAscii}`, every check still holds, so no check needs that code. Add a fixture \
    that fails without it, or delete it, then run `lake test -- mutants`"

end SoftwareChallengeTests
