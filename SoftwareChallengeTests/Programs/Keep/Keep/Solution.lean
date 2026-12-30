module

public import Keep
public import Keep.Outside
import Std.Data.ExtTreeMap.Lemmas

public section

open SoftwareChallenge Outside

def writeAll (descriptor : UInt32) (bytes : ByteArray) : IO Unit := do
  let mut start : USize := 0
  while start < bytes.usize do
    match ← writeFrom descriptor bytes start with
    | .ok count => start := start + count
    | .error code => throw (.userError s!"{code}")

def keep (descriptor : UInt32) : IO Unit := do
  let input ← IO.getStdin
  repeat
    let chunk ← input.read 65536
    if chunk.isEmpty then break
    writeAll descriptor chunk

def refuse (name : String) : IO UInt32 := do
  IO.eprint (refusal name)
  return 1

def main : List String → IO UInt32
  | [name] => do
    if !isPlain name then return 2
    let .ok descriptor ← openFile name | refuse name
    let kept ← try keep descriptor; pure true catch _ => pure false
    close descriptor
    if kept then return 0 else refuse name
  | _ => return 2

@[simp] theorem add_own (desk : Desk) (name : String) (bytes : ByteArray) : (desk.add name bytes).own = desk.own := rfl

@[simp] theorem add_add (desk : Desk) (name : String) (one other : ByteArray) :
    (desk.add name one).add name other = desk.add name (one ++ other) := by
  simp only [Desk.add, Std.ExtTreeMap.getD_insert_self, ByteArray.append_assoc]
  congr 1
  exact Std.ExtTreeMap.ext_getElem? fun file => by grind

theorem writeAll_ends (fails : Bool) (descriptor : UInt32) (name : String) (bytes done : ByteArray) (desk : Desk)
    (known : desk.own[descriptor]? = some name) (plain : isPlain name) (short : bytes.size < USize.size) :
    (Desk.desk fails).Ends (writeAll descriptor bytes) (desk.add name done) fun
      | .ok (), after => after = desk.add name (done ++ bytes)
      | .error _, after => fails ∧ ∃ count, after = desk.add name (done ++ bytes.extract 0 count) := by
  have size : bytes.usize.toNat = bytes.size := by simp [ByteArray.usize, Nat.mod_eq_of_lt short]
  simp only [writeAll, USize.lt_iff_toNat_lt, size]
  steps [Desk.writes fails, Ends.loop (fun start seen => seen = desk.add name (done ++ bytes.extract 0 start.toNat))
    fun start _ => bytes.size - start.toNat]
  case starts => simp
  case isTrue.refine_1 same more never =>
    exact absurd ⟨.ok 1, _, by simp [same, known, plain, ← USize.toNat_inj]; exact ⟨more, rfl⟩⟩ never
  case h_1 start _ same more _ _ count fits =>
    simp [same, known, plain, ← USize.toNat_inj] at fits
    have next : (start + count).toNat = start.toNat + count.toNat := by
      rw [USize.toNat_add, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt fits.1.2 short)]
    exact ⟨by simp [fits.2, ByteArray.append_assoc, next, Nat.max_eq_right], by omega⟩
  case h_2 fits => exact ⟨by simp_all, _, by simp_all; rfl⟩
  case isFalse same full => rw [same, ← Nat.max_eq_left (Nat.le_of_not_lt full), ByteArray.extract_zero_max_size]

def KeptPart (desk : Desk) (name : String) (after : Desk) : Prop :=
  ∃ kept lost left, kept ++ lost ++ left = desk.input ∧ after = (desk.leaving left).add name kept

theorem keep_ends (fails : Bool) (descriptor : UInt32) (name : String) (desk : Desk)
    (known : desk.own[descriptor]? = some name) (plain : isPlain name) :
    (Desk.desk fails).Ends (keep descriptor) (desk.add name .empty) fun
      | .ok (), after => after = (desk.leaving .empty).add name desk.input
      | .error _, after => fails ∧ KeptPart desk name after := by
  unfold keep
  steps [Ends.loop (fun _ seen => ∃ kept left, kept ++ left = desk.input ∧ seen = (desk.leaving left).add name kept)
    fun _ seen => seen.input.size]
  case starts => exact ⟨.empty, desk.input, by simp, rfl⟩
  case step.refine_1 => simp
  case isTrue seen chunk left read ended _ empty =>
    obtain ⟨kept, _, all, rfl⟩ := seen
    obtain ⟨rfl, rfl⟩ := ByteArray.append_eq_empty_iff.mp (read ▸ ended empty)
    obtain rfl : _ = ByteArray.empty := read
    simp [← all]
    rfl
  case isFalse seen chunk left read _ small some =>
    obtain ⟨kept, _, all, rfl⟩ := seen
    obtain rfl : _ = chunk ++ left := read
    exact .mono (writeAll_ends fails descriptor name chunk kept (desk.leaving left) known plain
      (Nat.lt_of_le_of_lt small (USize.toNat_lt_size _))) fun
      | .ok (), _, wrote => .pure ⟨⟨kept ++ chunk, left, by rw [← all, ByteArray.append_assoc], wrote⟩,
        by simpa [wrote, Desk.add, Desk.leaving, ByteArray.isEmpty, Nat.pos_iff_ne_zero] using some⟩
      | .error _, _, ⟨failing, count, wrote⟩ => ⟨failing, kept ++ chunk.extract 0 count,
        chunk.extract count chunk.size, left, by simp [← all, ByteArray.append_assoc], wrote⟩

theorem close_runs {fails : Bool} {descriptor : UInt32} {seen : Desk} (own : Std.ExtTreeMap UInt32 String)
    (name : String) (free : own.contains descriptor = false) (opened : seen.own = own.insert descriptor name) :
    (Desk.desk fails).Runs (close descriptor) seen () { seen with own } := by
  have same : (own.insert descriptor name).erase descriptor = own := Std.ExtTreeMap.ext_getElem? fun other => by grind
  steps [Desk.closes] <;> simp_all

theorem main_keeps_or_owns_up (fails : Bool) : (Desk.desk fails).Keeps (if fails then ownsUp else keeps) main := by
  intro args before
  unfold main refuse
  steps [Desk.opens fails]
  case isTrue plain => cases fails <;> simp_all
  case isFalse.refine_1 name plain never =>
    refine absurd ?_ never
    by_cases closed : before.refuses name = false ∧ before.own = {}
    · exact ⟨.ok 0, _, by simp_all; rfl⟩
    · exact ⟨.error 0, before, by cases refused : before.refuses name <;> simp_all⟩
  case h_2 opened after fits _ other => cases opened <;> cases fails <;> simp_all [Desk.saying, or_comm]
  case h_2 =>
    match args with
    | [] | _ :: _ :: _ => cases fails <;> simp
    | [name] => simp_all
  case h_1 name plain after _ descriptor fits =>
    replace plain : isPlain name := by simpa using plain
    simp only [plain, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at fits
    obtain ⟨⟨named, free⟩, rfl⟩ := fits
    let desk : Desk := { before with own := before.own.insert descriptor name }
    refine .mono (keep_ends fails descriptor name desk Std.ExtTreeMap.getElem?_insert_self plain) fun
      | .ok (), _, whole => ?_
      | .error _, _, ⟨failing, kept, lost, left, all, part⟩ => ?_
    all_goals steps [close_runs before.own name free]
    case refine_1.runs | refine_2.runs => simp_all [desk, Desk.add, Desk.leaving]
    case refine_1.fits =>
      obtain rfl := whole
      cases fails <;> simp [plain, named, desk, Desk.add, Desk.leaving]
    case refine_2.fits.isFalse =>
      subst failing part
      have last : before.input.extract (kept ++ lost).size before.input.size = left := by
        rw [← show _ = before.input from all, ByteArray.extract_append_eq_right rfl ByteArray.size_append]
      have first : before.input.extract 0 kept.size = kept := by
        rw [← show _ = before.input from all, ByteArray.append_assoc, ByteArray.extract_append_eq_left rfl]
      simp only [↓reduceIte, plain, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, List.mem_range, beq_iff_eq]
      refine .inr ⟨⟨trivial, rfl⟩, .inr ⟨(kept ++ lost).size, ?_, kept.size, by simp; omega, by rw [last, first]; rfl⟩⟩
      simp [← show _ = before.input from all]
      omega

theorem main_keeps : healthy.Keeps keeps main := main_keeps_or_owns_up false

theorem main_owns_up : faulty.Keeps ownsUp main := main_keeps_or_owns_up true
