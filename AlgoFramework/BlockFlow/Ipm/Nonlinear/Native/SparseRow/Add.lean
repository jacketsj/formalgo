import BlockFlow.Ipm.Nonlinear.Native.SparseRow.Scan

/-! # Physical sparse scatter into the price accumulator -/

namespace BlockFlow.Ipm.Nonlinear.Native.SparseRow

open Engine NativeReal IndexedExpr IndexLoop Spec Cache

def addValue (r : ℕ) : IndexedExpr :=
  .app .add (.fetch (pointer r)) (.app .mul (column r (r+4)) (.reg (r+6)))

def addPlan (r : ℕ) : Scatter.Plan where
  cursor := r
  temp := r+7
  capacity := 6
  pointer := pointer r
  value := addValue r
  gap := by omega
  fitsP := by simp [pointer,column,space]
  fitsV := by simp [addValue,pointer,column,space]

variable {r : ℕ} {b : Segment} {t : Memory} {es : Entries ℝ (Fin b.length)}
    {acc : Fin b.length → ℝ} {dc : ℝ}

structure AddInput (r : ℕ) (b : Segment) (t : Memory)
    (es : Entries ℝ (Fin b.length)) (dc : ℝ) (acc : Fin b.length → ℝ) : Prop where
  after : r+13 ≤ b.base
  row : Row (addPlan r) b t es
  base : t.read (r+5) = b.base
  delta : t.read (r+6) = dc
  accum : b.Rep acc t

theorem AddInput.correct (h : AddInput r b t es dc acc) :
    Scatter.Correct (addPlan r) b t (Prod.fst ∘ es.get)
      (fun a i => a (es.get i).1 + (es.get i).2 * dc) := by
  intro a u i hu hi
  have := h.after
  have hf : ¬(addPlan r).writeSet b (r+5) := by
    simp only [Scatter.Plan.writeSet,addPlan,scratch,Segment.contains]
    omega
  have hg : ¬(addPlan r).writeSet b (r+6) := by
    simp only [Scatter.Plan.writeSet,addPlan,scratch,Segment.contains]
    omega
  have hx := h.row.address h.base hf hu i hi
  have ha : (addPlan r).active (b.addr (es.get i).1) := by
    simp only [Scatter.Plan.active,addPlan,scratch,Segment.addr]
    omega
  exact ⟨hx,(Computes.fetch hx ha (hu.1 _)).add ((h.row.weights.get hu i hi).mul
    (.reg (active_of_fixed hg) ((hu.2 _ hg).trans h.delta)))⟩

theorem scatter_eq {n : ℕ} (xs : Entries ℝ (Fin n)) (d : ℝ) (a : Fin n → ℝ) :
    evalExact (scatterRowM xs d a) =
      xs.foldl (fun x e => Function.update x e.1 (x e.1 + e.2*d)) a := by
  induction xs generalizing a with
  | nil => rfl
  | cons e xs ih =>
    unfold scatterRowM at *
    rw [List.foldlM_cons, evalExact_bind, ih]
    rfl

-- Sketch: the value fetch sees the latest accumulator, including
-- any increments to the same key from earlier entries.
theorem AddInput.runs (h : AddInput r b t es dc acc) :
    ∃ u, (addPlan r).code.Runs sem t u (23*es.length+1) ∧
      b.Rep (evalExact (scatterRowM es dc acc)) u ∧
      PreservesOutside t u ((addPlan r).writeSet b) ∧ Cursor r es.length es.length u := by
  rw [scatter_eq]
  exact scan Prod.fst (fun a e => a e.1 + e.2 * dc) h.after h.accum h.row.start h.correct

end BlockFlow.Ipm.Nonlinear.Native.SparseRow
