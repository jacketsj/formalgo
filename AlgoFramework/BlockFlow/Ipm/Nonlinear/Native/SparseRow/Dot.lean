import BlockFlow.Ipm.Nonlinear.Native.SparseRow.Scan

/-! # Read from an indexed vector and accumulate one dot product -/

namespace BlockFlow.Ipm.Nonlinear.Native.SparseRow

open Engine NativeReal IndexedExpr IndexLoop Spec Cache

def dotValue (r : ℕ) : IndexedExpr :=
  .app .add (.fetch (.reg (r+6))) (.app .mul (column r (r+4)) (.fetch (pointer r)))

def dotPlan (r : ℕ) : Scatter.Plan where
  cursor := r
  temp := r+7
  capacity := 6
  pointer := .reg (r+6)
  value := dotValue r
  gap := by omega
  fitsP := by simp [space]
  fitsV := by simp [dotValue,pointer,column,space]

def out (D : ℕ) : Segment := ⟨D,1⟩

variable {r D : ℕ} {b : Segment} {t : Memory} {es : Entries ℝ (Fin b.length)}
    {x : Fin b.length → ℝ} {z : ℝ}

structure DotInput (r D : ℕ) (b : Segment) (t : Memory)
    (es : Entries ℝ (Fin b.length)) (x : Fin b.length → ℝ) (z : ℝ) : Prop where
  after : r+13 ≤ D
  row : Row (dotPlan r) (out D) t es
  base : t.read (r+5) = b.base
  dest : t.read (r+6) = D
  array : b.Rep x t
  separate : ∀ i, b.contains i → ¬(dotPlan r).writeSet (out D) i
  start : t.read D = z

theorem DotInput.correct (h : DotInput r D b t es x z) :
    Scatter.Correct (dotPlan r) (out D) t (fun _ : Fin es.length => (0 : Fin 1))
      (fun a i => a (0 : Fin 1) + (es.get i).2 * x (es.get i).1) := by
  intro a u i hu hi
  have := h.after
  have hf : ¬(dotPlan r).writeSet (out D) (r+5) := by
    simp only [Scatter.Plan.writeSet,dotPlan,scratch,Segment.contains,out]
    omega
  have hg : ¬(dotPlan r).writeSet (out D) (r+6) := by
    simp only [Scatter.Plan.writeSet,dotPlan,scratch,Segment.contains,out]
    omega
  have hx := h.row.address h.base hf hu i hi
  have hd := Computes.reg (active_of_fixed hg) ((hu.2 _ hg).trans h.dest)
  have ha : (dotPlan r).active D := by
    simp only [Scatter.Plan.active,dotPlan,scratch]
    omega
  have hk := h.separate _ (b.contains_addr (es.get i).1)
  have hv := Computes.fetch hx (active_of_fixed hk) ((hu.2 _ hk).trans (h.array _))
  exact ⟨hd,(Computes.fetch hd ha (hu.1 (0 : Fin 1))).add ((h.row.weights.get hu i hi).mul hv)⟩


theorem dot_eq {n : ℕ} (xs : Entries ℝ (Fin n)) (f : Fin n → ℝ) (a : Fin 1 → ℝ) :
    xs.foldl (fun y e => Function.update y 0 (y 0 + e.2 * f e.1)) a 0 =
      evalExact (weightedSumM xs f (a 0)) := by
  induction xs generalizing a with
  | nil => rfl
  | cons e xs ih =>
    unfold weightedSumM at *
    rw [List.foldl_cons,ih,Function.update_self,List.foldlM_cons,evalExact_bind]
    rfl

-- Sketch: the singleton output evolves by the very same recurrence
-- as the exact sparse method. The input vector is read-only.
theorem DotInput.runs (h : DotInput r D b t es x z) :
    ∃ u, (dotPlan r).code.Runs sem t u (19*es.length+1) ∧
      u.read D = evalExact (weightedSumM es x z) ∧
      PreservesOutside t u ((dotPlan r).writeSet (out D)) ∧ Cursor r es.length es.length u := by
  have ha : (out D).Rep (fun _ => z) t := by
    intro i
    have hi : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    rw [hi]
    exact h.start
  obtain ⟨u,hu,hr,hf,he⟩ := scan (p := dotPlan r) (b := out D) (es := es)
    (fun _ => (0 : Fin 1)) (fun a e => a (0 : Fin 1) + e.2 * x e.1)
    h.after ha h.row.start h.correct
  exact ⟨u,hu,(hr (0 : Fin 1)).trans (dot_eq es x (fun _ => z)),hf,he⟩

end BlockFlow.Ipm.Nonlinear.Native.SparseRow
