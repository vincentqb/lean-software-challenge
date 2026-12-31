module

public import Note
public import Note.Outside
import Std.Data.ExtTreeMap.Lemmas

public section

open SoftwareChallenge Outside

def main (_ : List String) : IO UInt32 := do
  append "notes" .empty
  repeat
    let line ← hear
    if line.isEmpty then break
    append "notes" line
    Shell.say (.bytes line)
  return 0

theorem mem_splits {one two text : ByteArray} : (one, two) ∈ splits text ↔ one ++ two = text := by
  simp only [splits, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨place, some, rfl, rfl⟩
    simp
  · rintro rfl
    exact ⟨one.size, by simp; omega, ByteArray.extract_append_eq_left rfl,
      ByteArray.extract_append_eq_right rfl (by simp)⟩

theorem fits {before : Shell} {code : UInt32} {kept said held rest input : ByteArray}
    (whole : kept ++ rest = before.input) (all : said ++ held = kept) (ends : code = killed ∨ held = .empty ∧
      (code = waiting ∧ 10 ∉ rest.data ∨ code = 0 ∧ rest = .empty)) :
    notes.allows [] before code (noted before kept said input) := by
  simp only [Bool.or_eq_true, List.any_eq_true]
  exact .inr ⟨_, mem_splits.mpr whole, _, mem_splits.mpr all, by simpa [noted, ByteArray.isEmpty] using ends⟩

theorem heard {before after : Shell} {done input line : ByteArray}
    (hears : hears.allows () (noted before done done input) (.ok line) after) :
    ∃ rest, after = noted before done done rest ∧ line ++ rest = input ∧ (line.isEmpty → rest = .empty) := by
  simp only [Bool.and_eq_true, beq_iff_eq] at hears
  obtain ⟨rfl, rfl⟩ := hears
  refine ⟨_, rfl, by simp [noted], ?_⟩
  simp only [noted, lineEnd]
  cases input.data.idxOf? 10 <;> simp +contextual [ByteArray.isEmpty]

theorem append_noted {before after : Shell} {kept said input line : ByteArray}
    (wrote : appends.allows ("notes", line) (noted before kept said input) (.ok ()) after) :
    after = noted before (kept ++ line) said input := by
  rw [eq_of_beq wrote]
  simp only [noted, Std.ExtTreeMap.getD_insert_self, ByteArray.append_assoc]
  congr 1
  exact Std.ExtTreeMap.ext_getElem? fun file => by grind

theorem main_notes : desk.Always notes main := by
  intro args before waits kill
  unfold main
  steps [hears, appends, Shell.says, Ends.turns (fun _ seen => ∃ done input, seen = noted before done done input ∧
    done ++ input = before.input) fun _ seen => seen.input.size]
  case starts => exact ⟨.empty, before.input, by simp_all [noted], by simp⟩
  case step.refine_1 held =>
    obtain ⟨_, _, rfl, whole⟩ := held
    exact fits whole ByteArray.append_empty (.inl rfl)
  case step.refine_2 held waits =>
    obtain ⟨_, _, rfl, whole⟩ := held
    exact fits whole ByteArray.append_empty (.inr ⟨rfl, .inl ⟨rfl, by simpa [noted] using waits⟩⟩)
  case isTrue held line after _ _ hears none =>
    obtain ⟨_, _, rfl, whole⟩ := held
    obtain ⟨_, rfl, rfl, last⟩ := heard hears
    obtain rfl := last none
    exact ⟨fits whole ByteArray.append_empty (.inr ⟨rfl, .inr ⟨rfl, by simpa [ByteArray.isEmpty] using none⟩⟩),
      fits whole ByteArray.append_empty (.inl rfl)⟩
  case step.refine_4.refl.isFalse.refine_1 held line after _ _ hears some =>
    obtain ⟨_, _, rfl, whole⟩ := held
    obtain ⟨_, rfl, rfl, _⟩ := heard hears
    exact fits whole ByteArray.append_empty (.inl rfl)
  case step.refine_4.refl.isFalse.refine_4.refl.refine_1 held line after hears some _ next _ _ wrote =>
    obtain ⟨_, _, rfl, whole⟩ := held
    obtain ⟨_, rfl, rfl, _⟩ := heard hears
    exact append_noted wrote ▸ fits (by rwa [ByteArray.append_assoc]) rfl (.inl rfl)
  case step.refine_4.refl.isFalse.refine_4.refl.refine_4.refl held line after hears some _ next wrote _ last _ _ said =>
    obtain ⟨done, _, rfl, whole⟩ := held
    obtain ⟨rest, rfl, rfl, _⟩ := heard hears
    obtain rfl := append_noted wrote
    obtain rfl := eq_of_beq said
    refine ⟨⟨done ++ line, rest, by simp [noted, ByteArray.append_assoc], by rwa [ByteArray.append_assoc]⟩, ?_⟩
    have : line.size ≠ 0 := by simpa [ByteArray.isEmpty] using some
    simp only [noted, ByteArray.size_append]
    omega
  all_goals simp_all

theorem answered_is_noted {before after : Shell} {code : UInt32} (allowed : notes.allows [] before code after) :
    ∃ said held, after.output = before.output ++ said ∧
      after.files.getD "notes" .empty = before.files.getD "notes" .empty ++ said ++ held := by
  simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at allowed
  obtain ⟨_, rfl⟩ | ⟨_, _, ⟨_, held⟩, all, same, _⟩ := allowed
  · exact ⟨.empty, .empty, by simp, by simp⟩
  · rw [same]
    exact ⟨_, held, rfl, by simp [noted, ← mem_splits.mp all, ByteArray.append_assoc]⟩
