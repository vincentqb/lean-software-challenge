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

theorem insert_erase (own : Std.ExtTreeMap UInt32 String) (descriptor : UInt32) (name : String)
    (free : own.contains descriptor = false) : (own.insert descriptor name).erase descriptor = own := by
  apply Std.ExtTreeMap.ext_getElem?
  intro other
  rw [Std.ExtTreeMap.getElem?_erase, Std.ExtTreeMap.getElem?_insert]
  split
  case isTrue same =>
    obtain rfl := Std.LawfulEqCmp.eq_of_compare same
    exact (Std.ExtTreeMap.getElem?_eq_none (by simp [← Std.ExtTreeMap.contains_iff_mem, free])).symm
  case isFalse => rfl

theorem add_add (desk : Desk) (name : String) (one other : ByteArray) :
    (desk.add name one).add name other = desk.add name (one ++ other) := by
  simp only [Desk.add, Std.ExtTreeMap.getD_insert_self, ByteArray.append_assoc]
  congr 1
  apply Std.ExtTreeMap.ext_getElem?
  intro file
  simp only [Std.ExtTreeMap.getElem?_insert]
  split <;> rfl

theorem writeAll_ends (fails : Bool) (descriptor : UInt32) (name : String) (bytes done : ByteArray) (desk : Desk)
    (known : desk.own[descriptor]? = some name) (plain : isPlain name) (short : bytes.size < USize.size) :
    (Desk.desk fails).Ends (writeAll descriptor bytes) (desk.add name done) fun result after =>
      ∃ kept left, kept ++ left = bytes ∧ after = desk.add name (done ++ kept) ∧
        (result = .ok () ∧ left = .empty ∨ fails ∧ ∃ error, result = .error error) := by
  refine .bind (middle := fun result after => ∃ kept left, kept ++ left = bytes ∧ after = desk.add name (done ++ kept) ∧
      ((∃ start, result = .ok start) ∧ left = .empty ∨ fails ∧ ∃ error, result = .error error))
    (.loop (fun start seen => ∃ kept left, kept ++ left = bytes ∧ kept.size = start.toNat ∧
        seen = desk.add name (done ++ kept)) (fun start _ => bytes.size - start.toNat)
      ⟨.empty, bytes, by simp, by simp, by simp⟩ fun start seen ⟨kept, left, all, place, same⟩ => ?_)
    (fun start seen fits => ?_) fun error seen fits => ?_
  · have size : bytes.usize.toNat = bytes.size := by simp [ByteArray.usize, Nat.mod_eq_of_lt short]
    have whole := congrArg ByteArray.size all
    simp only [ByteArray.size_append] at whole
    dsimp only
    split
    case isTrue more =>
      have more : start.toNat < bytes.size := size ▸ USize.lt_iff_toNat_lt.mp more
      have opened : seen.own[descriptor]? = some name := same ▸ known
      refine .bind (.call (law := Desk.writes fails) (by known) rfl (descriptor, bytes, start)
        ⟨.ok (.ok 1), seen.add name (bytes.extract start.toNat (start.toNat + 1)), ?_⟩)
        (fun wrote after fits => ?_) (by simp)
      · simp [opened, plain, ← USize.toNat_inj]
        exact more
      match wrote with
      | .ok count =>
        simp only [opened, plain, Bool.true_and, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, beq_iff_eq] at fits
        obtain ⟨⟨some, fits⟩, wrote⟩ := fits
        have some : count.toNat ≠ 0 := fun none => some (USize.toNat_inj.mp none)
        have next : (start + count).toNat = start.toNat + count.toNat := by
          rw [USize.toNat_add, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt fits short)]
        refine .pure ⟨⟨bytes.extract 0 (start + count).toNat, bytes.extract (start + count).toNat bytes.size,
          ?_, ?_, ?_⟩, ?_⟩
        · rw [ByteArray.extract_append_extract, Nat.zero_min, ByteArray.extract_zero_max_size]
        · rw [ByteArray.size_extract]
          omega
        · have kept : kept = bytes.extract 0 start.toNat := by
            rw [← all, ← place, ByteArray.extract_append_size_left, ByteArray.extract_zero_size]
          rw [wrote, same, add_add, kept, ByteArray.append_assoc, ByteArray.extract_append_extract, next,
            Nat.zero_min, Nat.max_eq_right (Nat.le_add_right ..)]
        · omega
      | .error code =>
        simp only [Bool.and_eq_true, beq_iff_eq] at fits
        rw [fits.2]
        exact .bind (.throw (allowed := fun result after => (∃ error, result = .error error) ∧ after = seen)
          ⟨⟨_, rfl⟩, rfl⟩) (by simp) fun _ _ ⟨_, same⟩ => ⟨kept, left, all, by simp [*], .inr ⟨fits.1.1, _, rfl⟩⟩
    case isFalse full =>
      have full : bytes.size ≤ start.toNat :=
        Nat.le_of_not_lt fun more => full (USize.lt_iff_toNat_lt.mpr (size.symm ▸ more))
      have none : left = .empty := ByteArray.ext (Array.eq_empty_of_size_eq_zero (by show left.size = 0; omega))
      exact .pure ⟨kept, left, all, same, .inl ⟨⟨_, rfl⟩, none⟩⟩
  · obtain ⟨kept, left, all, same, ends⟩ := fits
    exact .pure ⟨kept, left, all, same, by simpa using ends⟩
  · simpa using fits

theorem keep_ends (fails : Bool) (descriptor : UInt32) (name : String) (desk : Desk)
    (known : desk.own[descriptor]? = some name) (plain : isPlain name) :
    (Desk.desk fails).Ends (keep descriptor) (desk.add name .empty) fun result after =>
      ∃ kept lost left, kept ++ lost ++ left = desk.input ∧ after = (desk.leaving left).add name kept ∧
        (result = .ok () ∧ lost = .empty ∧ left = .empty ∨ fails ∧ ∃ error, result = .error error) := by
  refine .stdin fun input reads => .bind (middle := fun result after =>
      ∃ kept lost left, kept ++ lost ++ left = desk.input ∧ after = (desk.leaving left).add name kept ∧
        (result = .ok () ∧ lost = .empty ∧ left = .empty ∨ fails ∧ ∃ error, result = .error error))
    (.loop (fun _ seen => ∃ kept left, kept ++ left = desk.input ∧ seen = (desk.leaving left).add name kept)
      (fun _ seen => seen.input.size) ⟨.empty, desk.input, by simp, rfl⟩ fun _ seen ⟨kept, left, all, same⟩ => ?_)
    (fun _ _ fits => .pure fits) fun _ _ fits => by simpa using fits
  refine .bind (reads 65536 seen (by simp)) fun chunk after ⟨_, got, read, ended, small⟩ => ?_
  cases got
  have rest : left = chunk ++ after.input := by simpa [same, Desk.add, Desk.leaving] using congrArg (·.input) read
  have now : after = (desk.leaving after.input).add name kept :=
    (show after = { seen with input := after.input } by rw [read]).trans (by rw [same]; rfl)
  rw [rest] at all
  split
  case isTrue empty =>
    have none : chunk ++ after.input = .empty := by
      rw [← rest]
      simpa [same, Desk.add, Desk.leaving] using ended empty
    simp only [ByteArray.append_eq_empty_iff] at none
    exact .pure ⟨kept, .empty, .empty, by simpa [none] using all, by rw [now, none.2], .inl ⟨rfl, rfl, rfl⟩⟩
  case isFalse some =>
    rw [now]
    refine .bind (writeAll_ends fails descriptor name chunk kept (desk.leaving after.input) known plain
      (Nat.lt_of_le_of_lt small (USize.toNat_lt_size _))) (fun _ next ⟨more, lost, whole, wrote, ends⟩ => ?_)
      fun _ next ⟨more, lost, whole, wrote, ends⟩ => ?_
    · obtain rfl : lost = .empty := by simpa using ends
      refine .pure ⟨⟨kept ++ more, after.input, by simp [← all, ← whole, ByteArray.append_assoc], wrote⟩, ?_⟩
      have : chunk.size ≠ 0 := fun none => some (by simp [ByteArray.isEmpty, none])
      rw [wrote, read]
      simp only [Desk.add, Desk.leaving, ByteArray.size_append]
      omega
    · exact ⟨kept ++ more, lost, after.input, by simp [← all, ← whole, ByteArray.append_assoc], wrote,
        by simpa using ends⟩

theorem main_ends (fails : Bool) (name : String) (before : Desk) (plain : isPlain name) :
    (Desk.desk fails).Ends (main [name]) before fun result after =>
      result = .ok 0 ∧ name ≠ "" ∧ after = (before.leaving .empty).add name before.input ∨
      result = .ok 1 ∧ ((fails ∨ name = "" ∨ before.own ≠ {}) ∧ after = before.saying (refusal name) ∨
        fails ∧ ∃ kept lost left, kept ++ lost ++ left = before.input ∧
          after = ((before.leaving left).add name kept).saying (refusal name)) := by
  have refuses (seen : Desk) : (Desk.desk fails).Runs (refuse name) seen 1 (seen.saying (refusal name)) :=
    (Runs.eprint _).then Runs.pure
  simp only [main, plain, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  refine .bind (.call (law := Desk.opens fails) (by known) rfl name ?_) (fun opened after fits => ?_) (by simp)
  · by_cases closed : name ≠ "" ∧ before.own = {}
    · exact ⟨.ok (.ok 0), _, by simp [plain, closed]; rfl⟩
    · exact ⟨.ok (.error 0), before, by by_cases name = "" <;> simp_all⟩
  match opened with
  | .error _ =>
    simp only [plain, Bool.true_and, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, or_assoc] at fits
    exact .mono (refuses after) fun _ _ ⟨same, seen⟩ => .inr ⟨same, .inl ⟨fits.1, fits.2 ▸ seen⟩⟩
  | .ok descriptor =>
    simp only [plain, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, bne_iff_ne] at fits
    let desk : Desk := { before with own := before.own.insert descriptor name }
    have known : desk.own[descriptor]? = some name := Std.ExtTreeMap.getElem?_insert_self
    obtain ⟨⟨named, free⟩, same⟩ := fits
    have same : after = desk.add name .empty := same
    rw [same]
    refine .bind (middle := fun result after => ∃ kept lost left, kept ++ lost ++ left = before.input ∧
        after = (desk.leaving left).add name kept ∧
          (result = .ok true ∧ lost = .empty ∧ left = .empty ∨ fails ∧ result = .ok false))
      (.tryCatch (middle := fun result after => ∃ kept lost left, kept ++ lost ++ left = before.input ∧
          after = (desk.leaving left).add name kept ∧
            (result = .ok true ∧ lost = .empty ∧ left = .empty ∨ fails ∧ ∃ error, result = .error error))
        (.bind (keep_ends fails descriptor name desk known plain) (fun _ _ ends => .pure (by simpa using ends))
          fun _ _ ends => by simpa using ends)
        (fun _ _ ⟨kept, lost, left, all, seen, ends⟩ => ⟨kept, lost, left, all, seen, .inl (by simpa using ends)⟩)
        fun _ _ ends => .pure (by simpa using ends))
      (fun result after => ?_) (by simp)
    intro ⟨kept, lost, left, all, seen, ends⟩
    have opened : after.own = before.own.insert descriptor name := by rw [seen]; rfl
    refine .bind (.call (law := Desk.closes) (by known) rfl descriptor ⟨.ok (), _, by simp [opened]; rfl⟩)
      (fun _ last fits => ?_) (by simp)
    simp only [opened, insert_erase _ _ _ free, Bool.and_eq_true, beq_iff_eq] at fits
    have last : last = (before.leaving left).add name kept := by rw [fits.2, seen]; rfl
    rw [last]
    split
    case isTrue kept =>
      obtain ⟨rfl, rfl⟩ : lost = .empty ∧ left = .empty := by simpa [kept] using ends
      exact .pure (.inl ⟨rfl, named, by rw [← all, ByteArray.append_empty, ByteArray.append_empty]⟩)
    case isFalse stopped =>
      exact .mono (refuses _) fun _ _ ⟨same, said⟩ =>
        .inr ⟨same, .inr ⟨by simpa [stopped] using ends, kept, lost, left, all, said⟩⟩

theorem main_keeps : healthy.Keeps keeps main := by
  intro args before
  match args with
  | [] | _ :: _ :: _ => exact .pure (by simp [keeps])
  | [name] =>
    by_cases plain : isPlain name
    case neg =>
      simp only [main, plain, Bool.not_false, ↓reduceIte]
      exact .pure (by simp [keeps, plain])
    exact .mono (main_ends false name before plain) fun _ _ ends => by
      obtain ⟨rfl, named, rfl⟩ | ⟨rfl, why, rfl⟩ := by simpa using ends
      · simp [keeps, plain, named]
      · by_cases closed : before.own = {} <;> simp_all [keeps]

theorem main_owns_up : faulty.Keeps ownsUp main := by
  intro args before
  match args with
  | [] | _ :: _ :: _ => exact .pure (by simp [ownsUp, keeps])
  | [name] =>
    by_cases plain : isPlain name
    case neg =>
      simp only [main, plain, Bool.not_false, ↓reduceIte]
      exact .pure (by simp [ownsUp, keeps, plain])
    exact .mono (main_ends true name before plain) fun _ _ ends => by
      obtain ⟨rfl, named, rfl⟩ | ⟨rfl, ⟨_, rfl⟩ | ⟨_, kept, lost, left, all, rfl⟩⟩ := ends
      · simp [ownsUp, keeps, plain, named]
      · simp [ownsUp, plain]
      · have cut : before.input.extract (kept ++ lost).size before.input.size = left ∧
            before.input.extract 0 kept.size = kept := by
          rw [← all]
          exact ⟨ByteArray.extract_append_eq_right rfl (by simp),
            by rw [ByteArray.append_assoc, ByteArray.extract_append_eq_left rfl]⟩
        simp only [ownsUp, plain, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, List.mem_range, beq_iff_eq]
        refine .inr ⟨⟨trivial, rfl⟩, .inr ⟨(kept ++ lost).size, ?_, kept.size, ?_, by rw [cut.1, cut.2]⟩⟩
        · simp [← all]
          omega
        · simp
          omega
