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
  samples : List (Input × Seen)

structure Law.Holds (law : Law Seen) (see : World → Seen) : Prop where
  starts : ∀ sample ∈ law.samples, ∃ world, see world = sample.2
  acts : ∀ start, ∃ act world, run law.call start = (.ok act, world) ∧ see world = see start ∧
    ∀ input world, (∃ result after, law.allows input (see world) result after) →
      law.allows input (see world) (run (act input) world).1 (see (run (act input) world).2)

def isSame (one other : α) : Bool := unsafe
  let (one, other) := ShareCommon.shareCommon' (one, other)
  ptrEq one other

structure Outside (Seen : Type) where
  [same : BEq Seen]
  set : Seen → IO Unit
  look : IO Seen
  laws : List (Law Seen)

namespace Outside

@[reducible] def starts (outside : Outside Seen) : List Seen := outside.laws.flatMap fun law => law.samples.map (·.2)

def judge (outside : Outside Seen) (law : Law Seen) (sample : law.Input × Seen) (act : law.Input → IO law.Output)
    (input : law.Input) : IO Unit := do
  outside.set sample.2
  let _ ← law.call
  let result ← (act input).toBaseIO
  let after ← outside.look
  unless law.allows sample.1 sample.2 result after do
    let _ ← MonadExcept.ofExcept result
    throw (.userError "it gives what the law does not allow")
  unless outside.starts.any (!law.allows sample.1 sample.2 result ·) do
    throw (.userError "the law allows after it every state in which a sample starts (`shellAnd` has many)")

def agrees (outside : Outside Seen) (law : Law Seen) (sample : law.Input × Seen) : IO Unit := do
  let _ := outside.same
  let act ← law.call
  outside.set sample.2
  let _ ← law.call
  unless (← outside.look) == sample.2 do
    throw (.userError "`look` does not see the state that `set` was given, or `call` changes it before its input")
  let (judge, new) := (outside.judge law sample act, Runtime.deepCopy sample.1)
  let (input, other, last) := (← new, ← new, ← new)
  judge sample.1
  judge (ShareCommon.shareCommon' sample.1)
  let now ← new
  judge input
  unless isSame (input, now) (other, other) == isSame (last, last) (other, other) do
    throw (.userError "it changes or frees an input that Lean still uses")
  judge last

def checks (outside : Outside Seen) : List (List (IO Unit)) :=
  outside.laws.map fun law => law.samples.map (outside.agrees law)

def Holds (outside : Outside Seen) (see : World → Seen) : Prop := ∀ law ∈ outside.laws, law.Holds see

def Possible (outside : Outside Seen) : Prop := ∃ see, outside.Holds see

def Ends (outside : Outside Seen) (action : IO α) (before : Seen) (allowed : Except IO.Error α → Seen → Prop) : Prop :=
  ∀ see, outside.Holds see → ∀ world, see world = before → allowed (run action world).1 (see (run action world).2)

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

theorem Ends.pure {value : β} (fits : allowed (.ok value) before) : outside.Ends (pure value) before allowed :=
  fun _ _ _ seen => by rw [run_pure]; exact seen ▸ fits

theorem Ends.throw {error : IO.Error} (fits : allowed (.error error) before) :
    outside.Ends (throw error) before allowed :=
  fun _ _ _ seen => by rw [run_throw]; exact seen ▸ fits

theorem Ends.mono {action : IO β} {part : Except IO.Error β → Seen → Prop} (ends : outside.Ends action before part)
    (fits : ∀ result after, part result after → allowed result after) : outside.Ends action before allowed :=
  fun see holds world seen => fits _ _ (ends see holds world seen)

theorem Ends.bind {action : IO α} {next : α → IO β} {middle : Except IO.Error α → Seen → Prop}
    (first : outside.Ends action before middle)
    (rest : ∀ value seen, middle (.ok value) seen → outside.Ends (next value) seen allowed)
    (fails : ∀ error seen, middle (.error error) seen → allowed (.error error) seen := by simp) :
    outside.Ends (action >>= next) before allowed := by
  intro see holds world seen
  have got := first see holds world seen
  rw [run_bind]
  match e : run action world with
  | (.ok value, world) => rw [e] at got; exact rest value _ got see holds world rfl
  | (.error error, world) => rw [e] at got; exact fails error _ got

theorem Ends.tryCatch {action : IO β} {handle : IO.Error → IO β} {middle : Except IO.Error β → Seen → Prop}
    (first : outside.Ends action before middle)
    (fits : ∀ value seen, middle (.ok value) seen → allowed (.ok value) seen)
    (rest : ∀ error seen, middle (.error error) seen → outside.Ends (handle error) seen allowed) :
    outside.Ends (tryCatch action handle) before allowed := by
  intro see holds world seen
  have got := first see holds world seen
  rw [run_tryCatch]
  match e : run action world with
  | (.ok value, world) => rw [e] at got; exact fits value _ got
  | (.error error, world) => rw [e] at got; exact rest error _ got see holds world rfl

theorem Ends.loop {body : β → IO (ForInStep β)} (invariant : β → Seen → Prop) (left : β → Seen → Nat) {state : β}
    (starts : invariant state before)
    (step : ∀ state seen, invariant state seen → outside.Ends (body state) seen fun result after => match result with
      | .ok (.yield next) => invariant next after ∧ left next after < left state seen
      | .ok (.done last) => allowed (.ok last) after
      | .error error => allowed (.error error) after) :
    outside.Ends (forIn Lean.Loop.mk state fun _ => body) before allowed := by
  induction size : left state before using Nat.strongRecOn generalizing state before with
  | ind size ih =>
    show outside.Ends (Lean.Loop.forIn _ _ _) before allowed
    rw [Lean.Loop.forIn_eq_of_monadTail]
    refine .bind (step state before starts) (fun value after got => ?_) (fun _ _ got => got)
    match value with
    | .done last => exact .pure got
    | .yield next => exact ih _ (size ▸ got.2) got.1 rfl

theorem Ends.get {law : Law Seen} (known : law ∈ outside.laws) {get : IO γ} {act : γ → law.Input → IO law.Output}
    (same : law.call = get >>= fun value => Pure.pure (act value)) {next : γ → IO β}
    (rest : ∀ value, (∀ {law : Law Seen} {act : γ → law.Input → IO law.Output}, law ∈ outside.laws →
      law.call = (get >>= fun value => Pure.pure (act value)) → ∀ input seen,
      (∃ result after, law.allows input seen result after) →
      outside.Ends (act value input) seen fun result after => law.allows input seen result after) →
      outside.Ends (next value) before allowed) : outside.Ends (get >>= next) before allowed := by
  have found : ∀ {law : Law Seen} {act : γ → law.Input → IO law.Output}, law ∈ outside.laws →
      law.call = (get >>= fun value => Pure.pure (act value)) → ∀ see, outside.Holds see → ∀ start,
      ∃ value world, run get start = (.ok value, world) ∧
      see world = see start ∧ ∀ input world, (∃ result after, law.allows input (see world) result after) →
        law.allows input (see world) (run (act value input) world).1 (see (run (act value input) world).2) := by
    intro law act known same see holds start
    obtain ⟨found, world, got, seen, acts⟩ := (holds law known).acts start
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
  refine rest value (fun known same input now possible see holds world seen => ?_) see holds world (kept.trans seen)
  obtain ⟨other, _, again, _, acts⟩ := found known same see holds start
  cases (Prod.mk.inj (got.symm.trans again)).1
  subst seen
  exact acts input world possible

theorem Ends.call {law : Law Seen} {act : law.Input → IO law.Output} (known : law ∈ outside.laws)
    (same : law.call = Pure.pure act) (input : law.Input)
    (possible : ∃ result after, law.allows input before result after) :
    outside.Ends (act input) before fun result after => law.allows input before result after :=
  Ends.get (get := Pure.pure ()) known (act := fun _ => act) same (next := fun _ => act input)
    fun _ acts => acts (act := fun _ => act) known same input before possible

theorem Runs.pure {value : α} : outside.Runs (pure value) before value before := Ends.pure ⟨rfl, rfl⟩

theorem Runs.then {action : IO α} {next : α → IO β} {value : α} (first : outside.Runs action before value between)
    (rest : outside.Ends (next value) between allowed) : outside.Ends (action >>= next) before allowed :=
  Ends.bind first fun _ _ ⟨same, seen⟩ => by cases same; subst seen; exact rest

theorem Runs.catch {action : IO α} {handle : IO.Error → IO α} {value : α}
    (runs : outside.Runs action before value after) :
    outside.Runs (tryCatch action handle) before value after := Ends.tryCatch runs (fun _ _ fits => fits) (by simp)

theorem Fails.then {action : IO α} {next : α → IO β} (fails : outside.Fails action before after) :
    outside.Fails (action >>= next) before after := Ends.bind fails (by simp) (by simp)

theorem Fails.catch {action : IO β} {handle : IO.Error → IO β} (fails : outside.Fails action before between)
    (rest : ∀ error, outside.Ends (handle error) between allowed) :
    outside.Ends (tryCatch action handle) before allowed :=
  Ends.tryCatch fails (by simp) fun error _ ⟨_, same⟩ => same ▸ rest error

theorem Runs.meets {action : IO β} {result : β} (runs : outside.Runs action before result after)
    (ends : outside.Ends action before allowed) (possible : outside.Possible)
    (start : before ∈ outside.starts) : allowed (.ok result) after := by
  obtain ⟨see, holds⟩ := possible
  obtain ⟨law, known, sampled⟩ := List.mem_flatMap.mp start
  obtain ⟨sample, member, same⟩ := List.mem_map.mp sampled
  obtain ⟨world, seen⟩ := (holds law known).starts sample member
  obtain ⟨got, now⟩ := runs see holds world (seen.trans same)
  exact got ▸ now ▸ ends see holds world (seen.trans same)

end Outside

end SoftwareChallenge
