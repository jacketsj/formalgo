import MachineKit.Rows

/-! Packed records are accessed by raw field offsets. The local read and
write laws compose for products and induce accesses to lists of rows. -/
namespace MachineKit.Control
open Layout

class Row (A : Type) [Formalgo.Code A Nat] [Layout A] [Layout.Flat A] where
  zero : A
  zero_words : words zero = List.replicate (width (A := A)) 0
  read : List Nat → Nat → A
  write : List Nat → Nat → A → List Nat
  read_row : ∀ (pre : List Nat) (x : A) (rest : List Nat),
    read (pre ++ words x ++ rest) pre.length = x
  write_row : ∀ (pre : List Nat) (x : A) (rest : List Nat) (v : A),
    write (pre ++ words x ++ rest) pre.length v = pre ++ words v ++ rest
  read_past : ∀ xs i, xs.length ≤ i → read xs i = zero
  write_past : ∀ xs i v, xs.length ≤ i → write xs i v = xs

namespace Row
variable {A B : Type} [Formalgo.Code A Nat] [Layout A] [Flat A]
    [Formalgo.Code B Nat] [Layout B] [Flat B]

theorem words_length (x : A) : (words x).length = width (A := A) :=
  (congrArg List.length (Flat.encode x)).symm.trans (Layout.length x)

instance nat : Row Nat where
  zero := 0
  zero_words := rfl
  read xs i := (xs[i]?).getD 0
  write xs i v := xs.set i v
  read_row pre x rest := by
    change ((pre ++ [x] ++ rest)[pre.length]?).getD 0 = x
    rw [List.append_assoc, List.getElem?_append_right (Nat.le_refl _)]
    simp
  write_row pre x rest v := by
    change (pre ++ [x] ++ rest).set pre.length v = pre ++ [v] ++ rest
    simp [List.append_assoc, List.set_append_right]
  read_past xs i h := by simp [List.getElem?_eq_none h]
  write_past _ _ _ h := List.set_eq_of_length_le h

instance pair [Row A] [Row B] : Row (A × B) where
  zero := (zero (A := A), zero (A := B))
  zero_words := by
    change words (zero (A := A)) ++ words (zero (A := B)) =
      List.replicate (width (A := A) + width (A := B)) 0
    rw [zero_words (A := A), zero_words (A := B), List.replicate_append_replicate]
  read xs i := (read (A := A) xs i, read (A := B) xs (i + width (A := A)))
  write xs i v := write (A := B) (write (A := A) xs i v.1) (i + width (A := A)) v.2
  read_row pre x rest := by
    change (read (A := A) (pre ++ (words x.1 ++ words x.2) ++ rest) pre.length,
      read (A := B) (pre ++ (words x.1 ++ words x.2) ++ rest) (pre.length + width (A := A))) = x
    apply Prod.ext
    · simpa only [List.append_assoc] using read_row pre x.1 (words x.2 ++ rest)
    · simpa only [List.length_append, words_length, List.append_assoc] using
        read_row (pre ++ words x.1) x.2 rest
  write_row pre x rest v := by
    change write (A := B) (write (A := A) (pre ++ (words x.1 ++ words x.2) ++ rest)
      pre.length v.1) (pre.length + width (A := A)) v.2 = pre ++ (words v.1 ++ words v.2) ++ rest
    have hl : write (A := A) (pre ++ (words x.1 ++ words x.2) ++ rest) pre.length v.1 =
        (pre ++ words v.1) ++ words x.2 ++ rest := by
      simpa only [List.append_assoc] using write_row pre x.1 (words x.2 ++ rest) v.1
    rw [hl]
    simpa only [List.length_append, words_length, List.append_assoc] using
      write_row (pre ++ words v.1) x.2 rest v.2
  read_past xs i h := by
    rw [read_past (A := A) xs i h, read_past (A := B) xs _ (by omega)]
  write_past xs i v h := by
    rw [write_past xs i v.1 h, write_past xs _ v.2 (by omega)]

omit [Layout A] [Flat A] in
private theorem payload_at (xs : List A) {i : Nat} (hi : i < xs.length) :
    (rows xs).2 = (rows (xs.take i)).2 ++ words xs[i] ++ (rows (xs.drop (i + 1))).2 := by
  have split : xs.take i ++ xs[i] :: xs.drop (i + 1) = xs := by
    rw [← List.drop_eq_getElem_cons hi, List.take_append_drop]
  simpa only [rows, List.flatMap_append, List.flatMap_cons, List.append_assoc] using
    congrArg (fun ys => ys.flatMap words) split.symm

private theorem offset_at (xs : List A) {i : Nat} (hi : i < xs.length) :
    (rows (xs.take i)).2.length = i * width (A := A) := by
  rw [length_payload, List.length_take, Nat.min_eq_left (Nat.le_of_lt hi), Nat.mul_comm]

private theorem offset_past (xs : List A) {i : Nat} (hi : xs.length ≤ i) :
    (rows xs).2.length ≤ i * width (A := A) := by
  rw [length_payload, Nat.mul_comm (width (A := A)) xs.length]
  exact Nat.mul_le_mul_right _ hi

variable [Row A]

/-- The same total read, expressed in rows or in the packed payload. -/
theorem fetch (xs : List A) (i : Nat) :
    (xs[i]?).getD (zero (A := A)) = read (rows xs).2 (i * width (A := A)) := by
  by_cases hi : i < xs.length
  · rw [List.getElem?_eq_getElem hi, payload_at xs hi, ← offset_at xs hi]
    exact (read_row (rows (xs.take i)).2 xs[i] (rows (xs.drop (i + 1))).2).symm
  · have hp := Nat.le_of_not_gt hi
    rw [List.getElem?_eq_none hp, read_past _ _ (offset_past xs hp)]
    rfl

/-- Replacing a row leaves the logical length unchanged, and changes only
its portion of the payload. -/
theorem replace (xs : List A) (i : Nat) (v : A) :
    rows (xs.set i v) = ((rows xs).1, write (rows xs).2 (i * width (A := A)) v) := by
  apply Prod.ext
  · simp [rows]
  · by_cases hi : i < xs.length
    · rw [payload_at xs hi, ← offset_at xs hi]
      have h := write_row (rows (xs.take i)).2 xs[i] (rows (xs.drop (i + 1))).2 v
      rw [h, List.set_eq_take_append_cons_drop, if_pos hi]
      simp only [rows, List.flatMap_append, List.flatMap_cons, List.append_assoc]
    · have hp := Nat.le_of_not_gt hi
      rw [List.set_eq_of_length_le hp, write_past _ _ _ (offset_past xs hp)]

omit [Layout A] [Flat A] [Row A] in
theorem length (xs : List A) : xs.length = (rows xs).1 := rfl

/-- A nonzero default can depend on the current state. Read it only
outside the logical range, regardless of the allocated capacity. -/
theorem fetchWith (xs : List A) (i : Nat) (fallback : A) :
    (xs[i]?).getD fallback =
      if i < (rows xs).1 then read (rows xs).2 (i * width (A := A)) else fallback := by
  rw [← length, ← fetch]
  by_cases hi : i < xs.length <;> simp [hi]

end Row
end MachineKit.Control
