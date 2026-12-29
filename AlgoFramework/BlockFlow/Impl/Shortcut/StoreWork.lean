import BlockFlow.Impl.Shortcut.EagerStore
import Engine.Library.Buckets

/-!
# Structural credit of eager incidence storage

Use the total length of the two actual direction tables as a credit.
An insertion makes precisely two new incidence records. Erasure
updates the old slot but leaves its incidences available for later
cleanup. Trimming drops each dead prefix record once. These identities
depend only on the indexed storage, so they hold for arbitrary opaque
scalar replies, independently of flow validity.
-/

namespace BlockFlow.Impl.Shortcut.Store

open Engine Finset

variable {A V : Type} [DecidableEq V] {k : ℕ}

/-- Number of retained incidence-stack records in the physical tables. -/
def credit (s : Store A V k) : ℕ :=
  Buckets.size (s.adj true) + Buckets.size (s.adj false)

-- Sketch: Separate the written position from the remaining finite
-- sum. At that position the new stack replaces the old stack;
-- every other position retains its length.
omit [DecidableEq V] in
theorem writeCell_size (idx : V ↪ Fin k) (a : Vector (List ℕ) k) (v : V) (xs : List ℕ) :
    Buckets.size (writeCell idx a v xs) + (readCell idx a v).length =
      Buckets.size a + xs.length := by
  let i := idx v
  let b := writeCell idx a v xs
  have he (j : Fin k) (hj : j ≠ i) : Buckets.row b j = Buckets.row a j := by
    unfold b writeCell Buckets.row
    rw [Vector.getElem_set]
    simp [show (idx v).val ≠ j.val from fun h => hj (Fin.ext h.symm)]
  have hi : Buckets.row b i = xs := by
    unfold b writeCell Buckets.row i
    simp
  have hr : (∑ j ∈ (univ : Finset (Fin k)).erase i, (Buckets.row b j).length) =
      ∑ j ∈ (univ : Finset (Fin k)).erase i, (Buckets.row a j).length := by
    apply sum_congr rfl
    intro j hj
    rw [he j (mem_erase.mp hj).1]
  have h₁ := sum_erase_add univ (fun j => (Buckets.row b j).length) (mem_univ i)
  have h₂ := sum_erase_add univ (fun j => (Buckets.row a j).length) (mem_univ i)
  unfold Buckets.size
  change _ + (Buckets.row a i).length = _
  rw [← h₁, ← h₂, hr, hi]
  omega

-- Sketch: The two initialized tables contain no incidence records.
omit [DecidableEq V] in
theorem credit_emptyEager : (emptyEager (A := A) (V := V) (k := k)).credit = 0 := by
  simp [credit, emptyEager, directionTable, Buckets.size, Buckets.row]

-- Sketch: Each of the two eager direction writes adds exactly one
-- fresh handle at the corresponding endpoint.
theorem credit_insertEager (idx : V ↪ Fin k) (s : Store A V k) (a : Record A V) :
    (s.insertEager idx a).credit = s.credit + 2 := by
  have hi := writeCell_size idx (s.adj true) a.head (s.slots.size :: readCell idx (s.adj true) a.head)
  have ho := writeCell_size idx (s.adj false) a.tail (s.slots.size :: readCell idx (s.adj false) a.tail)
  simp only [List.length_cons] at hi ho
  unfold credit insertEager directionTable
  simp only [if_true, Bool.false_eq_true, if_false]
  omega

-- Sketch: Sum the two added incidence records over the actual
-- eager batch fold.
theorem credit_insertAllEager (idx : V ↪ Fin k) (es : List (Record A V)) (s : Store A V k) :
    (insertAllEager idx es s).credit = s.credit + 2 * es.length := by
  induction es with
  | nil => simp [insertAllEager]
  | cons a es ih =>
    change ((insertAllEager idx es s).insertEager idx a).credit = _
    rw [credit_insertEager, ih, List.length_cons]
    omega

-- Sketch: Erasing a record leaves the lazy incidence tables intact.
omit [DecidableEq V] in
theorem credit_erase (idx : V ↪ Fin k) (s : Store A V k) (i : ℕ) (a : Record A V) :
    (s.erase idx i a).credit = s.credit := rfl

-- Sketch: Each removed dead-prefix handle consumes one list cell.
omit [DecidableEq V] in
theorem trimDead_length (s : Store A V k) (xs : List ℕ) :
    (s.trimDead xs).1.length + (s.trimDead xs).2 = xs.length := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    cases h : s.get i
    · simp only [trimDead, h, List.length_cons]
      omega
    · simp [trimDead, h]

-- Sketch: Replace only the selected direction stack by the returned
-- suffix. Its lost length is exactly the number of skipped handles.
theorem credit_trimAdjEager (idx : V ↪ Fin k) (s : Store A V k) (dir : Bool) (v : V) :
    (s.trimAdjEager idx dir v).1.credit + (s.trimAdjEager idx dir v).2 = s.credit := by
  have ht := trimDead_length s (readCell idx (s.adj dir) v)
  have hs := writeCell_size idx (s.adj dir) v (s.trimDead (readCell idx (s.adj dir) v)).1
  cases dir <;> simp only [trimAdjEager, Bool.false_eq_true, if_false, if_true, credit, directionTable]
  all_goals omega

-- Sketch: Appending one record adds one allocated slot. Summing
-- the physical append count gives the exact final array length.
omit [DecidableEq V] in
theorem slots_insertAllEager (idx : V ↪ Fin k) (es : List (Record A V)) (s : Store A V k) :
    (insertAllEager idx es s).slots.size = s.slots.size + es.length := by
  induction es with
  | nil => simp [insertAllEager]
  | cons a es ih =>
    change (((insertAllEager idx es s).insertEager idx a).slots).size = _
    simp only [insertEager, Array.size_push, List.length_cons, ih, Nat.add_assoc]

-- Sketch: Neither a lazy erase nor stack trimming alters the
-- allocated extent of the record array.
omit [DecidableEq V] in
theorem slots_erase (idx : V ↪ Fin k) (s : Store A V k) (i : ℕ) (a : Record A V) :
    (s.erase idx i a).slots.size = s.slots.size := by simp [erase]

omit [DecidableEq V] in
theorem slots_trimAdjEager (idx : V ↪ Fin k) (s : Store A V k) (dir : Bool) (v : V) :
    (s.trimAdjEager idx dir v).1.slots.size = s.slots.size := by
  cases dir <;> rfl

end BlockFlow.Impl.Shortcut.Store
