module

public import Init.System.IO
import Init.Internal.Order.While
import all Init.System.IO
import all Init.System.ST

@[expose] public section

namespace SoftwareChallenge

variable {Seen α β γ : Type}

abbrev World := ST.Internal.Void IO.RealWorld

noncomputable def run (action : IO α) (world : World) : Except IO.Error α × World :=
  match action world with
  | .ok value world => (.ok value, world)
  | .error error world => (.error error, world)

structure Law (Seen : Type) where
  {Input Output : Type}
  call : IO (Input → IO Output)
  allows : Input → Seen → Except IO.Error Output → Seen → Bool
  samples : Unit → List (Input × Seen)

structure Promise (Seen : Type) where
  allows : List String → Seen → UInt32 → Seen → Bool
  samples : Unit → List (List String × Seen)
  leaves : List String → Seen → List String := fun _ _ => []

def Leads (see : World → Option Seen) (action : IO α) (before : Seen) (allowed : Except IO.Error α → Seen → Prop) :
    Prop :=
  ∀ world, see world = some before →
    ∃ after, see (run action world).2 = some after ∧ allowed (run action world).1 after

def Law.Holds (law : Law Seen) (see : World → Option Seen) : Prop :=
  ∀ start, ∃ act world, run law.call start = (.ok act, world) ∧ see world = see start ∧
    ∀ input before, (∃ result after, law.allows input before result after) →
      Leads see (act input) before fun result after => law.allows input before result after

def isSame (one other : α) : Bool := unsafe
  let (one, other) := ShareCommon.shareCommon' (one, other)
  ptrEq one other

structure Outside (Seen : Type) where
  [same : BEq Seen]
  set : Seen → IO Unit
  look : IO Seen
  near : Seen → List (String × Seen)
  laws : List (Law Seen)

namespace Outside

def judge (outside : Outside Seen) (law : Law Seen) (sample : law.Input × Seen) (act : law.Input → IO law.Output)
    (input : law.Input) : IO Unit := do
  outside.set sample.2
  let _ ← law.call
  let result ← (act input).toBaseIO
  let after ← outside.look
  unless law.allows sample.1 sample.2 result after do
    let ended := match result with
      | .ok _ => "returns"
      | .error error => s!"throws `{error}`"
    throw (.userError s!"it {ended} and leaves what `allows` refuses")
  unless (outside.near after).any (!law.allows sample.1 sample.2 result ·.2) do
    throw (.userError "`allows` accepts anything after it")

def makes (outside : Outside Seen) (state : Seen) (opens : IO Unit) : IO Unit := do
  let _ := outside.same
  outside.set state
  opens
  unless (← outside.look) == state do
    throw (.userError "`look` does not see the state that `set` was given, or `call` changes it before its input")

def agrees (outside : Outside Seen) (law : Law Seen) (sample : law.Input × Seen) : IO Unit := do
  let act ← law.call
  outside.makes sample.2 do
    let _ ← law.call
  let (judge, new) := (outside.judge law sample act, Runtime.deepCopy sample.1)
  let (input, other, last) := (← new, ← new, ← new)
  judge sample.1
  judge (ShareCommon.shareCommon' sample.1)
  let now ← new
  judge input
  unless isSame (input, now) (other, other) == isSame (last, last) (other, other) do
    throw (.userError "it changes or frees an input that Lean still uses")
  judge last

def Holds (outside : Outside Seen) (see : World → Option Seen) : Prop := ∀ law ∈ outside.laws, law.Holds see

def Ends (outside : Outside Seen) (action : IO α) (before : Seen) (allowed : Except IO.Error α → Seen → Prop) : Prop :=
  ∀ see, outside.Holds see → Leads see action before allowed

def Keeps (outside : Outside Seen) (promise : Promise Seen) (main : List String → IO UInt32) : Prop :=
  ∀ args before, outside.Ends (main args) before fun
    | .ok code, after => promise.allows args before (code % 256) after
    | .error _, _ => False

def trial (outside : Outside Seen) (promise : Promise Seen) (program : String) (args : List String) (before : Seen)
    (asGiven : Bool) : IO Unit := do
  outside.makes before (return)
  let ends := fun (command : String) => do
    outside.set before
    (← IO.getStdin).flush
    (← IO.getStdout).flush
    let child ← IO.Process.spawn { cmd := "sh", args := #["-c", command, program] ++ args, stderr := .piped }
    (← IO.getStderr).write (← child.stderr.readBinToEnd)
    return (← child.wait, ← outside.look)
  let (code, after) ← ends "exec \"$0\" \"$@\""
  unless promise.allows args before code after do
    throw (.userError s!"it ends with code {code} and leaves what `allows` refuses")
  let near := ("another exit code", code + 1, after) :: (outside.near after).map fun (what, seen) => (what, code, seen)
  let left := (near.filter fun (_, code, seen) => promise.allows args before code seen).map (·.1)
  let left := left.eraseDups.filter (!(promise.leaves args before).contains ·)
  unless left.isEmpty do throw (.userError s!"`allows` accepts {left} too, which `leaves` does not name")
  if asGiven then
    for (command, lost) in [
        ("trap '' XFSZ; exec prlimit --fsize=1 \"$0\" \"$@\"",
          "a full disk loses what it writes, so it hides a failed or short write, or does not `flush` stdout"),
        ("exec bwrap --dev-bind / / --ro-bind \"$PWD\" \"$PWD\" \"$0\" \"$@\"",
          "no file may change, so it hides that a write failed"),
        ("exec \"$0\" \"$@\" < .", "stdin cannot be read, so it hides that a read failed")] do
      let (code, after) ← ends command
      unless code != 0 || promise.allows args before code after do
        throw (.userError s!"it ends with code 0 where {lost}")

def checks (outside : Outside Seen) : List (List (String × IO Unit)) :=
  outside.laws.map fun law => law.samples () |>.zipIdx 1 |>.map fun (sample, number) =>
    (s!"sample {number}", outside.agrees law sample)

def trials (outside : Outside Seen) (promise : Promise Seen) (program : String) : List (List (String × IO Unit)) :=
  [promise.samples () |>.zipIdx 1 |>.flatMap fun ((args, before), number) =>
    [args, args.drop 1, args ++ ["more"]].eraseDups.map fun varied =>
      (s!"sample {number} with arguments {varied}", outside.trial promise program varied before (varied == args))]

def Passes (checks : List (List (String × IO Unit))) : Prop :=
  ∀ check ∈ checks.flatten, ∃ world, (run check.2 world).1 = .ok ()

def Runs (outside : Outside Seen) (action : IO α) (before : Seen) (result : α) (after : Seen) : Prop :=
  outside.Ends action before fun ended seen => ended = .ok result ∧ seen = after

def Fails (outside : Outside Seen) (action : IO α) (before after : Seen) : Prop :=
  outside.Ends action before fun ended seen => (∃ error, ended = .error error) ∧ seen = after

end Outside

theorem run_pure (value : α) (world : World) : run (pure value) world = (.ok value, world) := by rfl

theorem run_throw (error : IO.Error) (world : World) :
    run (throw error : IO α) world = (.error error, world) := by rfl

theorem run_bind (action : IO α) (next : α → IO β) (world : World) :
    run (action >>= next) world = match run action world with
      | (.ok value, world) => run (next value) world
      | (.error error, world) => (.error error, world) := by
  show run (EST.bind action next) world = _
  simp only [run, EST.bind]
  cases action world <;> rfl

theorem run_tryCatch (action : IO α) (handle : IO.Error → IO α) (world : World) :
    run (tryCatch action handle) world = match run action world with
      | (.ok value, world) => (.ok value, world)
      | (.error error, world) => run (handle error) world := by
  show run (EST.tryCatch action handle) world = _
  simp only [run, EST.tryCatch]
  cases action world <;> rfl

instance : LawfulMonad IO := .mk' IO
  (id_map := fun action => funext fun world => by
    show EST.bind action (fun value => EST.pure (id value)) world = _
    unfold EST.bind
    cases action world <;> rfl)
  (pure_bind := fun _ _ => by rfl)
  (bind_assoc := fun action next last => funext fun world => by
    show EST.bind (EST.bind action next) last world = EST.bind action (fun value => EST.bind (next value) last) world
    unfold EST.bind
    cases action world <;> rfl)

namespace Outside

variable {outside : Outside Seen} {before between after : Seen} {allowed : Except IO.Error β → Seen → Prop}

theorem Ends.pure {value : β} (fits : allowed (.ok value) before := by first | exact ⟨rfl, rfl⟩ | simp) :
    outside.Ends (pure value) before allowed :=
  fun _ _ _ seen => ⟨before, seen, fits⟩

theorem Ends.throw {error : IO.Error} (fits : allowed (.error error) before) :
    outside.Ends (throw error) before allowed :=
  fun _ _ _ seen => ⟨before, seen, fits⟩

theorem Ends.mono {action : IO β} {part : Except IO.Error β → Seen → Prop} (ends : outside.Ends action before part)
    (fits : ∀ result after, part result after → allowed result after) : outside.Ends action before allowed :=
  fun see holds world seen => (ends see holds world seen).imp fun after => .imp_right (fits _ after)

theorem Ends.bind {action : IO α} {next : α → IO β} {middle : Except IO.Error α → Seen → Prop}
    (first : outside.Ends action before middle)
    (rest : ∀ value seen, middle (.ok value) seen → outside.Ends (next value) seen allowed)
    (fails : ∀ error seen, middle (.error error) seen → allowed (.error error) seen := by simp) :
    outside.Ends (action >>= next) before allowed := by
  intro see holds world seen
  obtain ⟨between, seen, got⟩ := first see holds world seen
  rw [run_bind]
  match e : run action world with
  | (.ok value, world) => rw [e] at got seen; exact rest value between got see holds world seen
  | (.error error, world) => rw [e] at got seen; exact ⟨between, seen, fails error between got⟩

theorem Ends.then {action : IO α} {next : α → IO β} {value : α}
    (first : outside.Ends action before fun ended seen => ended = .ok value ∧ seen = between)
    (rest : outside.Ends (next value) between allowed) : outside.Ends (action >>= next) before allowed :=
  Ends.bind first fun _ _ ⟨same, seen⟩ => by cases same; subst seen; exact rest

theorem Ends.tryCatch {action : IO β} {handle : IO.Error → IO β} {middle : Except IO.Error β → Seen → Prop}
    (first : outside.Ends action before middle)
    (fits : ∀ value seen, middle (.ok value) seen → allowed (.ok value) seen)
    (rest : ∀ error seen, middle (.error error) seen → outside.Ends (handle error) seen allowed) :
    outside.Ends (tryCatch action handle) before allowed := by
  intro see holds world seen
  obtain ⟨between, seen, got⟩ := first see holds world seen
  rw [run_tryCatch]
  match e : run action world with
  | (.ok value, world) => rw [e] at got seen; exact ⟨between, seen, fits value between got⟩
  | (.error error, world) => rw [e] at got seen; exact rest error between got see holds world seen

theorem Ends.loop {body : α → IO (ForInStep α)} {next : α → IO β} (invariant : α → Seen → Prop) (left : α → Seen → Nat)
    {state : α} (starts : invariant state before)
    (step : ∀ state seen, invariant state seen → outside.Ends (body state) seen fun result after => match result with
      | .ok (.yield other) => invariant other after ∧ left other after < left state seen
      | .ok (.done last) => outside.Ends (next last) after allowed
      | .error error => allowed (.error error) after) :
    outside.Ends (forIn Lean.Loop.mk state (fun _ => body) >>= next) before allowed := by
  induction size : left state before using Nat.strongRecOn generalizing state before with
  | ind size ih =>
    show outside.Ends (Lean.Loop.forIn _ _ _ >>= next) before allowed
    rw [Lean.Loop.forIn_eq_of_monadTail, bind_assoc]
    refine .bind (step state before starts) (fun value after got => ?_) (fun _ _ got => got)
    match value with
    | .done last => exact got
    | .yield other => exact ih _ (size ▸ got.2) got.1 rfl

theorem Ends.forIn {items : List γ} {body : γ → α → IO (ForInStep α)} {next : α → IO β}
    (invariant : List γ → α → Seen → Prop) {state : α} (starts : invariant items state before)
    (step : ∀ item rest state seen, invariant (item :: rest) state seen →
      outside.Ends (body item state) seen fun result after => match result with
        | .ok (.yield other) => invariant rest other after
        | .ok (.done last) => outside.Ends (next last) after allowed
        | .error error => allowed (.error error) after)
    (stops : ∀ state seen, invariant [] state seen → outside.Ends (next state) seen allowed) :
    outside.Ends (forIn items state body >>= next) before allowed := by
  induction items generalizing state before with
  | nil => exact stops state before starts
  | cons item rest ih =>
    rw [List.forIn_cons, bind_assoc]
    refine .bind (step item rest state before starts) (fun value after got => ?_) (fun _ _ got => got)
    match value with
    | .done last => exact got
    | .yield other => exact ih got

theorem Ends.get {law : Law Seen} (known : law ∈ outside.laws) {get : IO γ} {act : γ → law.Input → IO law.Output}
    (same : law.call = get >>= fun value => Pure.pure (act value)) {next : γ → IO β}
    (rest : ∀ value, (∀ {law : Law Seen} {act : γ → law.Input → IO law.Output}, law ∈ outside.laws →
      law.call = (get >>= fun value => Pure.pure (act value)) → ∀ input seen,
      (∃ result after, law.allows input seen result after) →
      outside.Ends (act value input) seen fun result after => law.allows input seen result after) →
      outside.Ends (next value) before allowed) : outside.Ends (get >>= next) before allowed := by
  have found : ∀ {law : Law Seen} {act : γ → law.Input → IO law.Output}, law ∈ outside.laws →
      law.call = (get >>= fun value => Pure.pure (act value)) → ∀ see, outside.Holds see → ∀ start,
      ∃ value world, run get start = (.ok value, world) ∧ see world = see start ∧
      ∀ input before, (∃ result after, law.allows input before result after) →
        Leads see (act value input) before fun result after => law.allows input before result after := by
    intro law act known same see holds start
    obtain ⟨found, world, got, seen, acts⟩ := holds law known start
    rw [same, run_bind] at got
    match e : run get start with
    | (.ok value, middle) =>
      rw [e] at got
      simp only [run_pure, Prod.mk.injEq, Except.ok.injEq] at got
      obtain ⟨rfl, rfl⟩ := got
      exact ⟨value, middle, rfl, seen, acts⟩
    | (.error error, middle) => rw [e] at got; simp at got
  intro see holds start seen
  obtain ⟨value, world, got, kept, _⟩ := found known same see holds start
  rw [run_bind, got]
  refine rest value (fun known same input now possible see holds => ?_) see holds world (kept.trans seen)
  obtain ⟨other, _, again, _, acts⟩ := found known same see holds start
  cases (Prod.mk.inj (got.symm.trans again)).1
  exact acts input now possible

theorem Ends.call {law : Law Seen} {act : law.Input → IO law.Output} (known : law ∈ outside.laws)
    (same : law.call = Pure.pure act) (input : law.Input)
    (possible : ∃ result after, law.allows input before result after) :
    outside.Ends (act input) before fun result after => law.allows input before result after :=
  Ends.get (get := Pure.pure ()) known (act := fun _ => act) same (next := fun _ => act input)
    fun _ acts => acts (act := fun _ => act) known same input before possible

theorem Runs.pure {value : α} : outside.Runs (pure value) before value before := Ends.pure ⟨rfl, rfl⟩

theorem Runs.catch {action : IO α} {handle : IO.Error → IO α} {value : α}
    (runs : outside.Runs action before value after) :
    outside.Runs (tryCatch action handle) before value after := Ends.tryCatch runs (fun _ _ fits => fits) (by simp)

theorem Fails.then {action : IO α} {next : α → IO β} (fails : outside.Fails action before after) :
    outside.Fails (action >>= next) before after := Ends.bind fails (by simp) (by simp)

theorem Fails.catch {action : IO β} {handle : IO.Error → IO β} (fails : outside.Fails action before between)
    (rest : ∀ error, outside.Ends (handle error) between allowed) :
    outside.Ends (tryCatch action handle) before allowed :=
  Ends.tryCatch fails (by simp) fun error _ ⟨_, same⟩ => same ▸ rest error

end Outside

end SoftwareChallenge
