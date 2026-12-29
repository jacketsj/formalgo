import BlockFlow.Ipm.Nonlinear.Words.Update.Vector

namespace BlockFlow.Ipm.Nonlinear.Words.Update
open Engine Engine.FixedGrid Engine.FixedGrid.Storage Engine.NaturalMassTree

-- Sketch: The existing two-leaf transaction on a column writes
-- the same two patches, independently of the primal record array.
private theorem fold_heap (a : Shape) (us : List Updates.ColumnUpdate) (t : Mutable) :
    (us.foldl (applyPrice a) t).2 =
      batch (us.flatMap (priceLeaves a),a.2.2.1,a.2.2.2,t.2) := by
  induction us generalizing t with
  | nil => rfl
  | cons u rest ih =>
    change (rest.foldl (applyPrice a) (applyPrice a t u)).2 = _
    rw [ih]
    rfl

-- Sketch: Project the column transaction onto the retained
-- record array. This is the existing ordered column scatter.
private theorem fold_dynamic (a : Shape) (us : List Updates.ColumnUpdate) (t : Mutable) :
    (us.foldl (applyPrice a) t).1 = writeColumns (us,t.1) := by
  induction us generalizing t with
  | nil => rfl
  | cons u rest ih => exact ih (applyPrice a t u)

-- Sketch: fold over price writes, preserving the independent heap update.
theorem heap (x : Input) :
    (apply x).2 = batch (blockLeaves x.1 x.2.1 x.2.2.2.1,
      x.1.2.2.1,x.1.2.2.2,x.2.2.2.2.2) := by
  unfold apply
  rw [fold_heap]
  rfl

-- Sketch: the first projection of the fold is writeColumns.
theorem dynamic (x : Input) :
    (apply x).1 = writeColumns (x.2.2.2.1.1,primals x.2.2.1 x.2.2.2.2.1) := by
  unfold apply
  rw [fold_dynamic]
  rfl

-- Sketch: each indexed replacement maintains the cached norm.
theorem norm (x : Input) (h : NormValid x.2.2.2.2.1) : NormValid (apply x).1 := by
  have hprimal (us : List Entry) (t : Storage.Dynamic) (ht : NormValid t) :
      NormValid (primals us t) := by
    induction us generalizing t with
    | nil => exact ht
    | cons u rest ih => exact ih _ (setPrimal_norm _ ht u.1 u.2)
  rw [dynamic]
  exact writeColumns_norm _ _ (hprimal _ _ h)

-- Sketch: induct on the primal write list, then use read_setPrimal.
theorem read_primals (us : List Entry) (t : Storage.Dynamic) (target : ℕ → Parts)
    (hwrite : ∀ u ∈ us, u.2 = target u.1) (i : ℕ) (hi : i < t.1.length) :
    read (primals us t).1 i =
      if i ∈ us.map Prod.fst then target i else read t.1 i := by
  induction us generalizing t with
  | nil => simp [primals]
  | cons u rest ih =>
    have hi' : i < (put t u).1.length := by simpa [put] using hi
    have hu := hwrite u (by simp)
    have hr (z : Entry) (hz : z ∈ rest) := hwrite z (List.mem_cons_of_mem _ hz)
    change read (primals rest (put t u)).1 i = _
    rw [ih _ hr hi']
    by_cases hm : i ∈ rest.map Prod.fst
    · simp [hm]
    · rw [if_neg hm]
      unfold put
      rw [read_setPrimal _ _ _ _ hi]
      by_cases he : i=u.1
      · subst i
        simp [hu]
      · simp [he,hm]

-- Sketch: setPrimal never resizes arrays or modifies the column table.
theorem shape (us : List Entry) (t : Storage.Dynamic) :
    (primals us t).1.length = t.1.length ∧ (primals us t).2.1 = t.2.1 := by
  induction us generalizing t with
  | nil => exact ⟨rfl,rfl⟩
  | cons u rest ih =>
    change (primals rest (put t u)).1.length=t.1.length ∧
      (primals rest (put t u)).2.1=t.2.1
    obtain ⟨hn,hc⟩ := ih (put t u)
    exact ⟨hn.trans (by simp [put]),hc.trans (by simp [put])⟩

end BlockFlow.Ipm.Nonlinear.Words.Update
