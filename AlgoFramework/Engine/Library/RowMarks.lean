import Engine.Library.Buckets

/-!
# Row-local membership queries

A boolean scratch vector is initialized once. For each row, set the
listed bits, evaluate its callback, and clear exactly those bits.
Repetition is harmless. Callbacks intended for in-place execution
must consume the membership queries before releasing the row.
-/

namespace Engine.RowMarks

variable {n m : ℕ} {α : Type}

/-- Set the indicated positions. Work scales with the supplied list. -/
def paint (b : Bool) (xs : List (Fin m)) (a : Vector Bool m) : Vector Bool m :=
  xs.foldl (fun t i => t.set i.val b) a

-- Sketch: A bit is affected precisely when listed, irrespective of repeats.
theorem get_paint (b : Bool) (xs : List (Fin m)) (a : Vector Bool m) (j : Fin m) :
    (paint b xs a)[j.val] = if j ∈ xs then b else a[j.val] := by
  induction xs generalizing a with
  | nil => simp [paint]
  | cons i xs ih =>
    change (paint b xs (a.set i.val b))[j.val] = _
    simp only [ih, Vector.getElem_set, Fin.val_inj]
    by_cases he : i = j
    · subst i; simp
    · simp [he, Ne.symm he]

-- Sketch: Every changed bit is cleared and every other bit stays false.
theorem clear_paint (xs : List (Fin m)) :
    paint false xs (paint true xs (Vector.replicate m false)) =
      Vector.replicate m false := by
  ext j hj
  let i : Fin m := ⟨j, hj⟩
  change (paint false xs _)[i.val] = _
  rw [get_paint, get_paint]
  simp

/-- Transfer one row through a membership callback. -/
def step (r : Fin n → List (Fin m)) (f : Fin n → (Fin m → Bool) → α)
    (i : Fin n) (state : Vector Bool m × Vector α n) : Vector Bool m × Vector α n :=
  let marked := paint true (r i) state.1
  let y := f i (fun j => marked[j.val])
  (paint false (r i) marked, state.2.set i.val y)

/-- Evaluate all rows using one reusable scratch vector. -/
def tabulate (r : Fin n → List (Fin m)) (f : Fin n → (Fin m → Bool) → α)
    (empty : α) : Vector α n :=
  ((List.finRange n).foldr (step r f)
    (Vector.replicate m false, Vector.replicate n empty)).2

-- Sketch: The scratch vector is empty between rows.
private theorem fold_step (r : Fin n → List (Fin m)) (f : Fin n → (Fin m → Bool) → α)
    (empty : α) (l : List (Fin n)) :
    l.foldr (step r f) (Vector.replicate m false, Vector.replicate n empty) =
      (Vector.replicate m false,
        l.foldr (fun i a => a.set i.val (f i (fun j => decide (j ∈ r i))))
          (Vector.replicate n empty)) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    have hm : (fun j : Fin m =>
        (paint true (r i) (Vector.replicate m false))[j.val]) =
        fun j => decide (j ∈ r i) := by
      funext j
      rw [get_paint]
      simp
    rw [List.foldr_cons, ih, List.foldr_cons]
    simp only [step, clear_paint, hm]

-- Sketch: Every index is visited. Earlier updates to other slots
-- leave the computed entry unchanged.
theorem get_tabulate (r : Fin n → List (Fin m)) (f : Fin n → (Fin m → Bool) → α)
    (empty : α) (i : Fin n) :
    (tabulate r f empty)[i.val] = f i (fun j => decide (j ∈ r i)) := by
  rw [tabulate, fold_step]
  generalize hl : List.finRange n = l
  have hi := hl ▸ List.mem_finRange i
  clear hl
  induction l with
  | nil => simp at hi
  | cons j l ih =>
    simp only [List.foldr_cons, Vector.getElem_set, Fin.val_inj]
    by_cases h : j = i
    · subst j; simp
    · rw [if_neg h]
      exact ih (List.mem_cons.mp hi |>.resolve_left (Ne.symm h))

end Engine.RowMarks
