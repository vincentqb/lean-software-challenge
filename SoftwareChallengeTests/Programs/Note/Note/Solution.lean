module

public import Note
public import Note.Outside
import Std.Data.ExtTreeMap.Lemmas

public section

open SoftwareChallenge Outside

def main (_ : List String) : IO UInt32 := do
  try append .empty catch _ => return 1
  repeat
    let line ← hear
    if line.isEmpty then break
    append line
    Shell.say (.bytes line)
  return 0

theorem fits {before : Shell} {code : UInt32} {kept said held rest : ByteArray}
    (free : before.folders.contains "notes" = false) (whole : kept ++ rest = before.input) (all : said ++ held = kept)
    (ends : code = killed ∨ held = .empty ∧ (code = waiting ∧ 10 ∉ rest.data ∨ code = 0 ∧ rest = .empty)) :
    notes.allows [] before code (noted before kept said) := by
  simp only [free, Bool.or_eq_true, Bool.false_eq_true, ↓reduceIte, Shell.anySplit_iff]
  exact .inr ⟨_, _, whole, _, _, all, by simpa [ByteArray.isEmpty] using ends⟩

theorem heard {before after : Shell} {input line : ByteArray}
    (hears : hears.allows () { before with input } (.ok line) after) :
    ∃ rest, after = { before with input := rest } ∧ line ++ rest = input ∧ (line.isEmpty → rest = .empty) := by
  simp only [Bool.and_eq_true, beq_iff_eq] at hears
  obtain ⟨rfl, rfl⟩ := hears
  refine ⟨_, rfl, by simp, ?_⟩
  simp only [lineEnd]
  cases input.data.idxOf? 10 <;> simp +contextual [ByteArray.isEmpty]

theorem adding_noted (before : Shell) (kept said input line : ByteArray) :
    adding { noted before kept said with input } line = { noted before (kept ++ line) said with input } := by
  simp only [noted, adding, Std.ExtTreeMap.getD_insert_self, ByteArray.append_assoc]
  congr 1
  exact Std.ExtTreeMap.ext_getElem? fun file => by grind

theorem append_noted {before after : Shell} {kept said input line : ByteArray}
    (wrote : appends.allows line { noted before kept said with input } (.ok ()) after) :
    after = { noted before (kept ++ line) said with input } := by
  simp only [Bool.and_eq_true, beq_iff_eq] at wrote
  rw [wrote.2, adding_noted]

theorem main_notes : desk.Always notes main := by
  intro args before waits kill
  unfold main
  steps [hears, appends, Shell.says, Ends.turns (fun _ seen => before.folders.contains "notes" = false ∧
    ∃ done input, seen = { noted before done done with input } ∧ done ++ input = before.input) fun _ seen =>
      seen.input.size]
  case refine_4.refl.starts wrote =>
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at wrote
    exact ⟨wrote.1, .empty, before.input, by simp [wrote.2, noted, adding], by simp⟩
  case refine_4.refl.step.refine_1 held =>
    obtain ⟨free, _, _, rfl, whole⟩ := held
    exact fits free whole ByteArray.append_empty (.inl rfl)
  case refine_4.refl.step.refine_2 held waits =>
    obtain ⟨free, _, _, rfl, whole⟩ := held
    exact fits free whole ByteArray.append_empty (.inr ⟨rfl, .inl ⟨rfl, by simpa using waits⟩⟩)
  case refine_4.refl.step.refine_4.refl.isTrue held line after _ _ hears none =>
    obtain ⟨free, _, _, rfl, whole⟩ := held
    obtain ⟨_, rfl, rfl, last⟩ := heard hears
    obtain rfl := last none
    exact ⟨fits free whole ByteArray.append_empty (.inr ⟨rfl, .inr ⟨rfl, by simpa [ByteArray.isEmpty] using none⟩⟩),
      fits free whole ByteArray.append_empty (.inl rfl)⟩
  case refine_4.refl.step.refine_4.refl.isFalse.refine_1 held line after _ _ hears some =>
    obtain ⟨free, _, _, rfl, whole⟩ := held
    obtain ⟨_, rfl, rfl, _⟩ := heard hears
    exact fits free whole ByteArray.append_empty (.inl rfl)
  case refine_4.refl.step.refine_4.refl.isFalse.refine_4.refl.refine_1 held line after hears some _ next _ _ wrote =>
    obtain ⟨free, _, _, rfl, whole⟩ := held
    obtain ⟨_, rfl, rfl, _⟩ := heard hears
    exact append_noted wrote ▸ fits free (by rwa [ByteArray.append_assoc]) rfl (.inl rfl)
  case refine_4.refl.step.refine_4.refl.isFalse.refine_4.refl.refine_4.refl held line after hears some _ next wrote _
      last _ _ said =>
    obtain ⟨free, done, _, rfl, whole⟩ := held
    obtain ⟨rest, rfl, rfl, _⟩ := heard hears
    obtain rfl := append_noted wrote
    obtain rfl := eq_of_beq said
    refine ⟨⟨free, done ++ line, rest, by simp [noted, adding, ByteArray.append_assoc],
      by rwa [ByteArray.append_assoc]⟩, ?_⟩
    have : line.size ≠ 0 := by simpa [ByteArray.isEmpty] using some
    simp only [ByteArray.size_append]
    omega
  case refine_4.refl.step.refine_4.refl.isFalse.refine_6.refl held line after _ hears some _ torn =>
    obtain ⟨free, _, _, rfl, whole⟩ := held
    obtain ⟨_, rfl, rfl, _⟩ := heard hears
    obtain ⟨_, torn⟩ := Bool.and_eq_true_iff.mp torn
    obtain ⟨_, _, rfl, wrote⟩ := Shell.anySplit_iff.mp torn
    rw [adding_noted, beq_iff_eq] at wrote
    exact wrote ▸ fits free (by simpa [ByteArray.append_assoc] using whole) rfl (.inl rfl)
  case refine_4.refl.step.refine_4.refl.isFalse.refine_4.refl.refine_6.refl held line _ hears some _ _ _ wrote _ torn =>
    obtain ⟨free, _, _, rfl, whole⟩ := held
    obtain ⟨_, rfl, rfl, _⟩ := heard hears
    obtain rfl := append_noted wrote
    obtain ⟨_, _, found, said⟩ := Shell.anySplit_iff.mp torn
    obtain rfl := found.trans ByteArray.empty_append
    simpa only [eq_of_beq said, noted, Shell.Put.on, ByteArray.append_assoc] using
      fits free (by simpa [ByteArray.append_assoc] using whole) ByteArray.append_assoc (.inl rfl)
  case refine_6.refl torn =>
    simp only [Option.all_some, Bool.and_eq_true, Bool.not_eq_true', Shell.anySplit_iff, beq_iff_eq] at torn
    obtain ⟨free, _, _, start, rfl⟩ := torn
    obtain ⟨rfl, rfl⟩ := ByteArray.append_eq_empty_iff.mp start
    simpa [noted, adding] using fits (before := before) free ByteArray.empty_append ByteArray.append_empty (.inl rfl)
  case refine_4.refl.step.refine_4.refl.isFalse.refine_5.refl held _ _ hears _ _ _ _ _ fails =>
    obtain ⟨free, _, _, rfl, _⟩ := held
    obtain ⟨_, rfl, rfl, _⟩ := heard hears
    simp_all [noted, adding]
  all_goals simp_all [noted, adding]

theorem answered_is_noted {before after : Shell} {code : UInt32} (allowed : notes.allows [] before code after) :
    ∃ said held, after.output = before.output ++ said ∧
      after.files.getD "notes" .empty = before.files.getD "notes" .empty ++ said ++ held := by
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at allowed
  split at allowed <;> simp only [Shell.anySplit_iff, Bool.and_eq_true, beq_iff_eq] at allowed
  · obtain ⟨_, rfl⟩ | ⟨_, rfl⟩ := allowed <;> exact ⟨.empty, .empty, by simp, by simp⟩
  · obtain ⟨_, rfl⟩ | ⟨_, _, _, _, held, all, rfl, _⟩ := allowed
    · exact ⟨.empty, .empty, by simp, by simp⟩
    · exact ⟨_, held, rfl, by simp [noted, adding, ← all, ByteArray.append_assoc]⟩
