module

public import Init.System.IO
import Init.Internal.Order.While
import all Init.System.IO
import all Init.System.ST

@[expose] public section

namespace SoftwareChallenge

variable {Seen α β : Type}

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
  waits : Input → Seen → Bool := fun _ _ => true
  cuts : Option (Input → Seen → Seen → Bool) := none

structure Promise (Seen : Type) where
  allows : List String → Seen → UInt32 → Seen → Bool
  fails : List String → Seen → UInt32 → Seen → Bool
  samples : Unit → List (List String × Seen)
  leaves : List String → Seen → UInt32 → List String := fun _ _ _ => []

def Leads (see : World → Option Seen) (action : IO α) (before : Seen) (allowed : Except IO.Error α → Seen → Prop) :
    Prop :=
  ∀ world, see world = some before →
    ∃ after, see (run action world).2 = some after ∧ allowed (run action world).1 after

opaque OfThisRun : World → Prop

def Law.Holds (law : Law Seen) (see : World → Option Seen) : Prop :=
  ∀ start, OfThisRun start → ∃ act world, run law.call start = (.ok act, world) ∧ see world = see start ∧
    ∀ input before, (∃ result after, law.allows input before result after) →
      Leads see (act input) before fun result after => law.allows input before result after

inductive Stop where
  | after (waits : Nat) (kill : Bool)
  | now (code : UInt32)

abbrev killed : UInt32 := 1000

abbrev waiting : UInt32 := 2000

def stopped : IO.Error := .userError "stopped"

@[reducible] noncomputable def Law.stoppable (law : Law Seen) : Law (Seen × Stop) where
  call := law.call
  allows := fun input (before, stop) result (after, now) => open Classical in decide <|
    let stops code part := result = .error stopped ∧ now = .now code ∧ (after = before ∨ part)
    match law.waits input before, stop with
    | false, .after left false | true, .after (left + 1) false =>
      law.allows input before result after ∧ ∃ kill, now = .after left kill
    | true, .after 0 false => stops waiting (law.cuts.all (· input before after))
    | _, .after _ true => stops killed (law.cuts.all (· input before after))
    | _, .now code => stops code False
  samples _ := []

structure Outside (Seen : Type) where
  [same : BEq Seen]
  set : Seen → IO Unit
  look : IO Seen
  near : Seen → List (String × Seen)
  laws : List (Law Seen)
  remains : Seen → Seen := id

namespace Outside

def Holds (outside : Outside Seen) (see : World → Option Seen) : Prop :=
  (∀ world before, see world = some before → OfThisRun world) ∧ ∀ law ∈ outside.laws, law.Holds see

def Ends (outside : Outside Seen) (action : IO α) (before : Seen) (allowed : Except IO.Error α → Seen → Prop) : Prop :=
  ∀ see, outside.Holds see → Leads see action before allowed

def Keeps (outside : Outside Seen) (promise : Promise Seen) (main : List String → IO UInt32) : Prop :=
  ∀ args before, outside.Ends (main args) before fun
    | .ok code, after => promise.allows args before (code % 256) after
    | .error _, _ => False

@[reducible] noncomputable def stoppable (outside : Outside Seen) : Outside (Seen × Stop) where
  same := ⟨fun _ _ => true⟩
  set before := outside.set before.1
  look := return (← outside.look, .after 0 false)
  near _ := []
  laws := outside.laws.map Law.stoppable

def Always (outside : Outside Seen) (promise : Promise Seen) (main : List String → IO UInt32) : Prop :=
  ∀ args before waits kill, outside.stoppable.Ends (main args) (before, .after waits kill) fun
    | _, (after, .now code) => promise.allows args before code (outside.remains after)
    | .ok code, (after, .after ..) =>
      promise.allows args before (code % 256) after ∧ promise.allows args before killed (outside.remains after)
    | .error _, (_, .after ..) => False

abbrev Runs (outside : Outside Seen) (action : IO α) (before : Seen) (result : α) (after : Seen) : Prop :=
  outside.Ends action before fun ended seen => ended = .ok result ∧ seen = after

private def isSame (one other : α) : Bool := unsafe
  let (one, other) := ShareCommon.shareCommon' (one, other)
  ptrEq one other

private def judge (outside : Outside Seen) (law : Law Seen) (sample : law.Input × Seen)
    (act : law.Input → IO law.Output) (input : law.Input) : IO (Except IO.Error law.Output × Seen) := do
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
  return (result, after)

private def makes (outside : Outside Seen) (state : Seen) (opens : IO Unit) : IO Unit := do
  outside.set state
  opens
  unless outside.same.beq (← outside.look) state do
    throw (.userError "`look` does not see what `set` was given, or `call` changes it before its input")

private def agrees (outside : Outside Seen) (law : Law Seen) (sample : law.Input × Seen) : IO Unit := do
  let act ← law.call
  outside.makes sample.2 (discard law.call)
  let judge := outside.judge law sample act
  let new := Runtime.deepCopy sample.1
  let (input, other, last) := (← new, ← new, ← new)
  let _ ← judge sample.1
  let _ ← judge (ShareCommon.shareCommon' sample.1)
  let now ← new
  let _ ← judge input
  unless isSame (input, now) (other, other) == isSame (last, last) (other, other) do
    throw (.userError "it changes or frees an input that Lean still uses")
  let (result, after) ← judge last
  for (input, before) in (law.samples ()).take 1 do
    outside.set before
    discard (act input).toBaseIO
  unless law.allows sample.1 sample.2 result after do
    throw (.userError "a later call changes what an earlier one returned")

@[extern "software_challenge_killed_at"] private opaque killedAt (place : UInt32) (act : @& IO Unit) : IO UInt32

private def stops (outside : Outside Seen) (law : Law Seen) (sample : law.Input × Seen) : IO Unit := do
  if law.waits sample.1 sample.2 && law.cuts.isNone then return
  let act ← law.call
  let isLike := fun one other => outside.same.beq (outside.remains one) (outside.remains other)
  let runTo := fun (place : UInt32) => show IO (UInt32 × Seen) from do
    outside.set sample.2
    (← IO.getStdout).flush
    return (← killedAt place (discard <| act sample.1), ← outside.look)
  unless (← runTo 1).1 == killed do throw (.userError "this machine does not let `lake lint` trace it")
  let (ended, whole) ← runTo 0
  if waiting ≤ ended && !law.waits sample.1 sample.2 then
    throw (.userError "it reads on where no input is left, and `waits` says that it does not wait")
  let some cuts := law.cuts | return
  if ended % 2 == 1 then throw (.userError "it prints without a flush, so a kill loses what it printed")
  let mut place := 1
  repeat
    let (ended, after) ← runTo place
    unless ended == killed do return
    unless isLike sample.2 after || isLike whole after || cuts sample.1 sample.2 after do
      throw (.userError "a kill inside the call leaves what `cuts` refuses")
    place := place + 1

private def untilItWaits : String := "({ trap '' TERM; read -r me _ </proc/self/stat; \
  while sleep 0.1; do now=; for it in /proc/[0-9]*/task/*/stat; do \
  case $it in /proc/$me/*) ;; *) read -r all <$it && now=\"$now ${all##*)}\";; esac; done; \
  case $now in *[DR]*) was=;; \"$was\") kill -${stop:-KILL} $$; sleep 1; kill -KILL $$; break;; *) was=$now;; esac; \
  done; } 2>/dev/null &); exec \"$0\" \"$@\""

private def withPipe (isOpen : Bool) (command : String) : String := "mkfifo ../pipe; exec 4<>../pipe 5<../pipe 6<&0; \
  { head -c 3; sleep 0.05; cat; } <&6 >&4 & " ++ (if isOpen then "" else "exec 4>&-; ") ++ "(" ++ command ++
  ") <&5 4>&-; code=$?; exec 4>&-; cat <&5 >../rest; cat ../rest >>../stdin; rm ../pipe ../rest; exit $code"

def alone (command : String) (args : List String) : Array String :=
  let quietly := "exec 3>&2 2>/dev/null; run() { \"$@\" 2>&3; }; "
  #["--pdeathsig", "KILL", "unshare", "--map-current-user", "--pid", "--kill-child", "--mount-proc", "sh", "-c",
    quietly ++ command, "sh", "setsid", "sh", "-c",
    quietly ++ "${stop:+trap : TERM}; run \"$@\"; exit", "sh"] ++ args

@[no_expose] def ends (outside : Outside Seen) (lasting : Bool) (program : String) (args : List String) (before : Seen)
    (command : String := "run \"$@\"") : IO (UInt32 × Seen) := do
  outside.set before
  (← IO.getStdin).flush
  let runs := (if lasting then ["sh", "-c", untilItWaits] else []) ++ program :: args
  let child ← IO.Process.spawn { cmd := "setpriv", args := alone command runs, stdout := .piped, stderr := .piped
                                 env := #[("LD_LIBRARY_PATH", none)] }
  let printed ← IO.asTask (child.stdout.read 1000000000)
  (← IO.getStderr).write (← child.stderr.read 1000000000)
  (← IO.getStdout).write (← IO.ofExcept printed.get)
  let code ← child.wait
  let after ← outside.look
  let stopped := if lasting then [(137, waiting), (143, killed)].lookup code else none
  return stopped.elim (code, after) ((·, outside.remains after))

private def trial (outside : Outside Seen) (promise : Promise Seen) (lasting : Bool) (program : String)
    (args : List String) (before : Seen) : IO Unit := do
  outside.makes before (return)
  let told := fun code => ([(waiting, "waits"), (killed, "is killed")].lookup code).getD s!"ends with code {code}"
  let attempt := fun (command, fails, place) => do
    let (code, after) ← outside.ends lasting program args before command
    let last := if lasting then [(killed, outside.remains after, " at the end")] else []
    unless fails && promise.fails args before code after do
      for (code, after, point) in (code, after, "") :: last do
        unless promise.allows args before code after do
          throw (.userError s!"it {told code}{point}{place} and leaves what `allows` refuses")
        let near := ("another exit code", code + 1, after) ::
          (outside.near after).map fun (it, seen) => (it, code, seen)
        let accepted := (near.filter fun (_, code, seen) => promise.allows args before code seen).map (·.1)
        let left := accepted.eraseDups.removeAll (promise.leaves args before code)
        unless left.isEmpty do throw (.userError s!"`allows` accepts {left} too, which `leaves` does not name")
  attempt ("run \"$@\"", false, "")
  attempt (withPipe lasting "run env LEAN_STACK_SIZE_KB=8192 \"$@\"", false, " on 8 MB of stack where stdin is a pipe")
  let failing := [("run \"$@\" >/dev/full", " where stdout is full (is it flushed?)"),
    ("trap '' XFSZ; run prlimit --fsize=1 \"$@\"", " on a full disk"),
    ("run unshare -rm sh -c 'mount -o bind,ro . . && cd \"$PWD\" && exec \"$@\"; exit 255' sh \"$@\"",
      " where no file may change"),
    ("run \"$@\" < .", " where stdin cannot be read"),
    ("find . -depth -exec chmod u-r {} \\; || exit 255; run \"$@\"; code=$?; chmod -R u+r .; exit $code",
      " where no file can be read")]
  for (command, place) in failing do attempt (command, true, place)
  if lasting then for (command, place) in ("run \"$@\"", "") :: failing.take 2 do
    attempt ("export stop=TERM; trap '[ $? = 137 ] && exit 143' EXIT; " ++ withPipe true command, true,
      " when told to stop" ++ place)

@[no_expose] def checks (outside : Outside Seen) : List (List (String × IO Unit)) :=
  outside.laws.map fun law => (law.samples ()).mapIdx fun index sample =>
    (s!"sample {index + 1}", do outside.agrees law sample; outside.stops law sample)

@[no_expose] def trials (outside : Outside Seen) (promise : Promise Seen) (lasting : Bool) (program : String) :
    List (List (String × IO Unit)) :=
  [(promise.samples () |>.zipIdx 1 |>.flatMap fun ((args, before), number) =>
    [args, args.drop 1, args ++ ["more"]].eraseDups.map fun varied =>
      (s!"sample {number} with arguments {varied}", outside.trial promise lasting program varied before)) ++
    ((promise.samples ()).take 1).map fun _ => ("every sample", do
      let works := fun (args, before) =>
        return [0, waiting].contains (← outside.ends lasting program args before).1
      unless ← (promise.samples ()).anyM works do throw (.userError "main succeeds at none"))]

def Passes (checks : List (List (String × IO Unit))) : Prop :=
  ∀ ofOne ∈ checks, ofOne ≠ [] ∧ ∀ check ∈ ofOne, ∃ world, (run check.2 world).1 = .ok ()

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
    show EST.bind action _ world = _
    unfold EST.bind
    cases action world <;> rfl)
  (pure_bind := fun _ _ => by rfl)
  (bind_assoc := fun action _ _ => funext fun world => by
    show EST.bind (EST.bind action _) _ world = EST.bind action _ world
    unfold EST.bind
    cases action world <;> rfl)

def Gave (get : IO α) (value : α) : Prop :=
  ∀ now, OfThisRun now → ∃ start, OfThisRun start ∧ (run get start).1 = .ok value

theorem Gave.pure {value : α} : Gave (Pure.pure value) value := fun now ours => ⟨now, ours, rfl⟩

theorem Gave.map {get : IO α} {value : α} (gave : Gave get value) (change : α → β) :
    Gave (get >>= fun value => Pure.pure (change value)) (change value) := by
  intro now ours
  obtain ⟨start, ours, gave⟩ := gave now ours
  refine ⟨start, ours, ?_⟩
  rw [run_bind]
  split <;> simp_all [run_pure]

macro "known" : tactic => `(tactic| first
  | with_reducible assumption
  | ((repeat first | exact List.Mem.head _ | apply List.Mem.tail); done)
  | fail "no such law in this `Outside`, or the goal hides it behind a `?` or a `match`")

namespace Outside

variable {outside : Outside Seen} {before after : Seen} {allowed : Except IO.Error β → Seen → Prop}

theorem Ends.pure {value : β} (fits : allowed (.ok value) before) : outside.Ends (pure value) before allowed :=
  fun _ _ _ seen => ⟨before, seen, fits⟩

theorem Ends.throw {error : IO.Error} (fits : allowed (.error error) before) :
    outside.Ends (throw error) before allowed :=
  fun _ _ _ seen => ⟨before, seen, fits⟩

theorem Ends.mono {action : IO β} {part : Except IO.Error β → Seen → Prop} (ends : outside.Ends action before part)
    (fits : ∀ result after, part result after → allowed result after) : outside.Ends action before allowed :=
  fun see holds world seen => (ends see holds world seen).imp fun after => .imp_right (fits _ after)

theorem Runs.ends {action : IO β} {value : β} (runs : outside.Runs action before value after)
    (fits : allowed (.ok value) after) : outside.Ends action before allowed :=
  Ends.mono runs fun _ _ ⟨same, seen⟩ => same ▸ seen ▸ fits

theorem Ends.keeping {action : IO β} (ends : ∀ kept, kept = allowed → outside.Ends action before kept) :
    outside.Ends action before allowed := ends _ rfl

theorem Ends.bind {action : IO α} {next : α → IO β} (ends : outside.Ends action before fun
      | .ok value, seen => outside.Ends (next value) seen allowed
      | .error error, seen => allowed (.error error) seen) : outside.Ends (action >>= next) before allowed := by
  intro see holds world seen
  rw [run_bind]
  match run action world, ends see holds world seen with
  | (.ok _, world), ⟨_, seen, got⟩ => exact got see holds world seen
  | (.error _, _), ended => exact ended

theorem Ends.tryCatch {action : IO β} {handle : IO.Error → IO β} (ends : outside.Ends action before fun
      | .ok value, seen => allowed (.ok value) seen
      | .error error, seen => outside.Ends (handle error) seen allowed) :
    outside.Ends (tryCatch action handle) before allowed := by
  intro see holds world seen
  rw [run_tryCatch]
  match run action world, ends see holds world seen with
  | (.ok _, _), ended => exact ended
  | (.error _, world), ⟨_, seen, got⟩ => exact got see holds world seen

theorem Ends.ite {condition : Prop} [Decidable condition] {one other : IO β}
    (isTrue : condition → outside.Ends one before allowed) (isFalse : ¬condition → outside.Ends other before allowed) :
    outside.Ends (if condition then one else other) before allowed := by
  split <;> simp_all

theorem Ends.loop {body : β → IO (ForInStep β)} (invariant : β → Seen → Prop) (left : β → Seen → Nat) {state : β}
    {before : Seen} (starts : invariant state before)
    (step : ∀ state seen, invariant state seen → outside.Ends (body state) seen fun
      | .ok (.yield other), after => invariant other after ∧ left other after < left state seen
      | .ok (.done last), after => allowed (.ok last) after
      | .error error, after => allowed (.error error) after) :
    outside.Ends (forIn Lean.Loop.mk state fun _ => body) before allowed := by
  show outside.Ends (Lean.Loop.forIn _ _ _) before allowed
  rw [Lean.Loop.forIn_eq_of_monadTail]
  exact .bind (.mono (step state before starts) fun
    | .ok (.done _), _, got => .pure got
    | .ok (.yield _), _, got => Ends.loop invariant left got.1 step
    | .error _, _, got => got)
termination_by left state before

theorem Ends.turns {allowed : Except IO.Error β → Seen × Stop → Prop} {body : β → IO (ForInStep β)}
    (invariant : β → Seen → Prop) (left : β → Seen → Nat) {state : β} {waits : Nat} {kill : Bool}
    (starts : invariant state before)
    (step : ∀ state seen waits kill, invariant state seen →
      outside.stoppable.Ends (body state) (seen, .after waits kill) fun
      | .ok (.yield other), (after, .after still _) =>
        invariant other after ∧ still + left other after < waits + left state seen
      | .ok (.yield _), (_, .now _) => False
      | .ok (.done last), now => allowed (.ok last) now
      | .error error, now => allowed (.error error) now) :
    outside.stoppable.Ends (forIn Lean.Loop.mk state fun _ => body) (before, .after waits kill) allowed :=
  .loop (fun | state, (seen, .after ..) => invariant state seen | _, _ => False)
    (fun | state, (seen, .after waits _) => waits + left state seen | _, _ => 0) starts
    fun | state, (seen, .after waits kill), holds => .mono (step state seen waits kill holds) (by grind)

theorem Ends.forIn {items : List α} {body : α → β → IO (ForInStep β)} (invariant : List α → β → Seen → Prop) {state : β}
    (starts : invariant items state before)
    (step : ∀ item rest state seen, invariant (item :: rest) state seen → outside.Ends (body item state) seen fun
      | .ok (.yield other), after => invariant rest other after
      | .ok (.done last), after => allowed (.ok last) after
      | .error error, after => allowed (.error error) after)
    (stops : ∀ state seen, invariant [] state seen → allowed (.ok state) seen) :
    outside.Ends (forIn items state body) before allowed := by
  induction items generalizing state before with
  | nil => exact .pure (stops state before starts)
  | cons item rest ih =>
    rw [List.forIn_cons]
    exact .bind (.mono (step item rest state before starts) fun
      | .ok (.done _), _, got => .pure got
      | .ok (.yield _), _, got => ih got
      | .error _, _, got => got)

theorem Ends.get (law : Law Seen) {get : IO β} (rest : ∀ value, Gave get value → allowed (.ok value) before)
    (known : law ∈ outside.laws := by known) {act : β → law.Input → IO law.Output}
    (same : law.call = get >>= fun value => Pure.pure (act value) := by rfl) : outside.Ends get before allowed := by
  intro see holds start seen
  have ours := holds.1 _ _ seen
  obtain ⟨_, _, opens, kept, _⟩ := holds.2 law known start ours
  rw [same, run_bind] at opens
  match gave : run get start, opens with
  | (.ok value, _), rfl => exact ⟨before, kept.trans seen, rest value fun _ _ => ⟨start, ours, by rw [gave]⟩⟩

theorem Ends.call (law : Law Seen) {allowed : Except IO.Error law.Output → Seen → Prop} {action : IO law.Output}
    (input : law.Input) (possible : (¬∃ value after, law.allows input before (.ok value) after) →
      ∃ error after, law.allows input before (.error error) after)
    (returns : ∀ value after, law.allows input before (.ok value) after → allowed (.ok value) after)
    (throws : ∀ error after, law.allows input before (.error error) after → allowed (.error error) after := by simp)
    (known : law ∈ outside.laws := by known) {act : law.Input → IO law.Output}
    (gave : Gave law.call act := by first | exact .pure | exact .map (by assumption) _)
    (same : act input = action := by rfl) : outside.Ends action before allowed := by
  subst same
  refine .mono (part := (law.allows input before · ·)) (fun see holds world seen => ?_) fun
    | .ok value => returns value
    | .error error => throws error
  obtain ⟨start, ours, gave⟩ := gave world (holds.1 _ _ seen)
  obtain ⟨_, _, opens, _, acts⟩ := holds.2 law known start ours
  rw [opens] at gave
  cases gave
  refine acts input before ?_ world seen
  exact Classical.byCases (·.imp' .ok fun _ => id) (possible · |>.imp' .error fun _ => id)

theorem Ends.lasts (law : Law Seen) (input : law.Input) {action : IO law.Output} {stop dead idle : Stop}
    {allowed : Except IO.Error law.Output → Seen × Stop → Prop} (dies : allowed (.error stopped) (before, dead))
    (rests : law.waits input before → allowed (.error stopped) (before, idle))
    (possible : (¬∃ value after, law.allows input before (.ok value) after) →
      ∃ error after, law.allows input before (.error error) after)
    (returns : ∀ value after left kill, stop = .after (left + (law.waits input before).toNat) false →
      law.allows input before (.ok value) after → allowed (.ok value) (after, .after left kill))
    (throws : ∀ error after left kill, stop = .after (left + (law.waits input before).toNat) false →
      law.allows input before (.error error) after → allowed (.error error) (after, .after left kill) := by simp)
    (known : law ∈ outside.laws := by known) {act : law.Input → IO law.Output}
    (gave : Gave law.call act := by first | exact .pure | exact .map (by assumption) _)
    (same : act input = action := by rfl)
    (sees : (match stop with | .after .. => (.now killed, .now waiting) | now => (now, now)) = (dead, idle) := by rfl)
    (cut : ∀ after left, stop = .after left true → law.cuts.all (· input before after) →
      allowed (.error stopped) (after, .now killed) := by simp)
    (pauses : ∀ after, stop = .after 0 false → law.waits input before → law.cuts.all (· input before after) →
      allowed (.error stopped) (after, .now waiting) := by simp) :
    outside.stoppable.Ends action (before, stop) allowed := by
  refine .call law.stoppable input ?_ ?_ ?_ (List.mem_map_of_mem known) gave same <;>
    cases waits : law.waits input before <;> rcases stop with ⟨_ | _, _ | _⟩ | _ <;> cases sees <;> simp_all <;> grind

end Outside

end SoftwareChallenge
