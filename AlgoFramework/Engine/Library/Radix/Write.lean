import Engine.Library.Radix.Pass

/-!
# Filling a stable partition by indexed writes

An output cursor represents an exact prefix, padded to the allocation
length. The space bound uses the number of selected entries, so the
same lemma applies to the second traversal with a nonempty prefix.
-/

namespace Engine.Library.Radix

def padded (n : Nat) (ys : List Nat) : Cursor :=
  (ys.length, ys ++ List.replicate (n - ys.length) 0)

def write (p : Nat → Bool) (t : Cursor) (j : Nat) : Cursor :=
  if p j then (t.1 + 1, t.2.set t.1 j) else t

-- Sketch: The next write replaces the first padding word.
theorem write_one (p : Nat → Bool) (n j : Nat) (ys : List Nat)
    (h : p j = true) (hlt : ys.length < n) :
    write p (padded n ys) j = padded n (ys ++ [j]) := by
  have he : n - ys.length = n - (ys.length + 1) + 1 := by omega
  simp only [write, h, ↓reduceIte, padded, List.length_append, List.length_singleton,
    List.set_append_right _ _ (le_refl _), he, List.replicate_succ, Nat.sub_self,
    List.set_cons_zero, List.append_assoc, List.singleton_append]

-- Sketch: A selected element consumes exactly one free slot. A
-- skipped element leaves both the cursor and the remaining bound intact.
theorem write_all (p : Nat → Bool) (n : Nat) (xs ys : List Nat)
    (h : ys.length + (xs.filter p).length ≤ n) :
    xs.foldl (write p) (padded n ys) = padded n (ys ++ xs.filter p) := by
  induction xs generalizing ys with
  | nil => simp
  | cons j xs ih =>
    rw [List.foldl_cons, List.filter_cons]
    rw [List.filter_cons] at h
    split
    · next hj =>
      simp only [hj, ↓reduceIte, List.length_cons] at h
      rw [write_one p n j ys hj (by omega), ih (ys ++ [j]) (by simp; omega)]
      simp
    · next hj =>
      simp only [hj] at h
      rw [show write p (padded n ys) j = padded n ys by simp [write, hj]]
      exact ih _ h

-- Sketch: Sequential reads through the full index range reproduce
-- precisely the source table.
theorem read_all (xs : List Nat) :
    (List.range xs.length).map (fun i => xs.getD i 0) = xs := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp [List.getD_eq_getElem?_getD, hj]

variable {X : Type} (key : X → Nat → Nat)

/-- Selected digit at place s. -/
def test (x : X) (s d j : Nat) := decide (key x j / s % 2 = d)

-- Sketch: Reindex the scan through the permutation before applying
-- the padding invariant.
theorem emit_all (x : X) (s d n : Nat) (xs ys : List Nat)
    (hn : xs.length = n) (h : ys.length + (xs.filter (test key x s d)).length ≤ n) :
    (List.range n).foldl (emit key d (x,s,xs)) (padded n ys) =
      padded n (ys ++ xs.filter (test key x s d)) := by
  have hr : (List.range n).map (fun i => xs.getD i 0) = xs := by
    rw [← hn, read_all]
  rw [← write_all _ _ _ _ h]
  refine Eq.trans ?_ (congrArg (fun us => List.foldl (write (test key x s d)) (padded n ys) us) hr)
  rw [List.foldl_map]
  unfold emit
  simp only [write, test, decide_eq_true_eq]

end Engine.Library.Radix
