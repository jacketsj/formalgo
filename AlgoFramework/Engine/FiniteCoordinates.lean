import Engine.IndexChoice

/-! A finite coordinate function can be materialized as a list, and
pointwise updates correspond to ordinary list updates. -/

namespace Engine.Coordinates

variable {α : Type} {n : Nat}

/-- Materialize all coordinates of a finite function in index order. -/
def materialize (f : Fin n → α) : List α := List.ofFn f

@[simp] theorem length_materialize (f : Fin n → α) : (materialize f).length = n :=
  List.length_ofFn

variable [Inhabited α]

@[simp] theorem vector_materialize (f : Fin n → α) : vector n (materialize f) = f :=
  vector_eq (CellView.ofFn f)

/-- A natural-index tabulation materializes any agreeing finite function. -/
theorem materialize_eq {f : Fin n → α} {g : Nat → α} (h : ∀ i, f i = g i.val) :
    materialize f = tabulate n g := by
  apply ext (length_materialize f) (length_tabulate n g)
  funext i
  rw [vector_materialize, vector_tabulate, h]

/-- A constant finite function gives a replicated list. -/
theorem materialize_const (n : Nat) (a : α) :
    materialize (fun _ : Fin n => a) = List.replicate n a := by
  apply ext (length_materialize _) (List.length_replicate)
  funext i
  simp

/-- Materializing the coordinate view reconstructs an exactly sized list. -/
theorem materialize_vector {xs : List α} (h : xs.length = n) :
    materialize (vector n xs) = xs :=
  ext (length_materialize _) h (vector_materialize _)

/-- Updating the finite function corresponds to setting one list entry. -/
theorem materialize_update (f : Fin n → α) (i : Fin n) (a : α) :
    materialize (Function.update f i a) = (materialize f).set i.val a := by
  apply ext (length_materialize _) (by simp)
  funext j
  rw [vector_materialize, vector_set (length_materialize f)]
  simp [Function.update_apply]

/-- Increasing one natural coordinate corresponds to the list increment. -/
theorem materialize_add_one (f : Fin n → Nat) (i : Fin n) :
    materialize (fun j => f j + if i = j then 1 else 0) = increment (materialize f) i := by
  apply ext (length_materialize _) (by simp)
  funext j
  rw [vector_materialize, vector_increment (length_materialize f), vector_materialize]

end Engine.Coordinates
