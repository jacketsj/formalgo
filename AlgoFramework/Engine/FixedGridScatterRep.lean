import Engine.FixedGridScatter

/-!
# Sparse write representation law

A batch of indexed column replacements agrees with its target function
on every emitted key, and retains the old value elsewhere. Duplicated
keys are allowed when they prescribe the same payload. The local
stopping norm is maintained by the runtime, independently of this view.
-/

namespace Engine.FixedGrid.Storage

/-- On a valid index, primal replacement has exactly the usual
pointwise semantics. -/
theorem read_setPrimal (t : Dynamic) (c : Nat) (x : Parts) (i : Nat) (hi : i < t.1.length) :
    read (setPrimal t c x).1 i = if i=c then x else read t.1 i := by
  rw [setPrimal_primal]
  unfold read Coordinates.read
  by_cases he : i=c
  · subst c
    simp [List.getElem?_set_self hi]
  · simp [he,List.getElem?_set_ne (Ne.symm he)]

/-- On a valid index, column replacement writes the new record at
the selected key and keeps every other column. -/
theorem read_setColumnState (t : Dynamic) (j : Nat) (z : ColumnState) (i : Nat)
    (hi : i < t.2.1.length) :
    read (setColumnState t j z).2.1 i = if i=j then z else read t.2.1 i := by
  rw [setColumnState_columns]
  unfold read Coordinates.read
  by_cases he : i=j
  · subst j
    simp [List.getElem?_set_self hi]
  · simp [he,List.getElem?_set_ne (Ne.symm he)]

/-- The sparse batch has the stated target payload on all its keys.
The proof is independent of the order in which they are written. -/
theorem read_writeColumns (us : List Updates.ColumnUpdate) (t : Dynamic)
    (target : Nat → ColumnState)
    (hwrite : ∀ u ∈ us, (u.2.1, u.2.2.1) = target u.1)
    (i : Nat) (hi : i < t.2.1.length) :
    read (writeColumns (us,t)).2.1 i =
      if i ∈ us.map Prod.fst then target i else read t.2.1 i := by
  induction us generalizing t with
  | nil => simp [writeColumns]
  | cons u rest ih =>
    have hi' : i < (setColumn t u).2.1.length := by simpa [setColumn] using hi
    have hu := hwrite u (by simp)
    have hr (v : Updates.ColumnUpdate) (hv : v ∈ rest) :=
      hwrite v (List.mem_cons_of_mem _ hv)
    change read (writeColumns (rest,setColumn t u)).2.1 i = _
    rw [ih _ hr hi']
    by_cases hm : i ∈ rest.map Prod.fst
    · simp [hm]
    · rw [if_neg hm]
      unfold setColumn
      rw [read_setColumnState t _ _ i hi]
      by_cases he : i=u.1
      · subst i
        simp [hu]
      · simp [he,hm]

@[simp] theorem scatterBlock_primal (x : ScatterInput) :
    (scatterBlock x).1 = x.2.2.1.set x.1 x.2.1.1 := by
  simp [scatterBlock]

@[simp] theorem scatterBlock_columns_length (x : ScatterInput) :
    (scatterBlock x).2.1.length = x.2.2.2.1.length := by
  rw [scatterBlock,writeColumns_length,setPrimal_columns]

end Engine.FixedGrid.Storage
