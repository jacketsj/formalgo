import Engine.NativeRealScatter

/-! # Read-only input columns of an indexed pass

The caller places a base address in each column register. Input
arrays are disjoint from the cursor, scratch cells and output.
Several columns can refer to the same read-only array. -/
namespace BlockFlow.Ipm.Nonlinear.Native

open Engine NativeReal IndexedExpr IndexLoop

def column (r j : ℕ) : IndexedExpr := .fetch (.app .add (.reg j) (.reg r))

variable {m : ℕ}

def Column (p : Scatter.Plan) (b : Segment) (t : Memory) (j : ℕ) (data : Fin m → ℝ) : Prop :=
  ¬p.writeSet b j ∧ ∃ base : ℕ, t.read j = base ∧
    ∀ i : Fin m, ¬p.writeSet b (base+i.val) ∧ t.read (base+i.val) = data i

variable {p : Scatter.Plan} {b : Segment} {t u : Memory} {j : ℕ}
    {data : Fin m → ℝ} {a : Fin b.length → ℝ}

theorem active_of_fixed (h : ¬p.writeSet b j) : p.active j :=
  fun hs => h (.inr (.inl hs))

theorem Column.get (h : Column p b t j data) (hu : Scatter.State p b t a u)
    (i : Fin m) (hi : Cursor p.cursor m i.val u) :
    Computes u p.active (column p.cursor j) (data i) := by
  obtain ⟨hj,d,hd,hx⟩ := h
  have hr : p.active p.cursor := fun hs => by
    have := p.gap
    unfold scratch at hs
    omega
  exact .fetch ((Computes.reg (active_of_fixed hj) ((hu.2 j hj).trans hd)).nadd
    (.reg hr hi.index)) (active_of_fixed (hx i).1)
    ((hu.2 _ (hx i).1).trans (hx i).2)

end BlockFlow.Ipm.Nonlinear.Native
