import BlockFlow.Ipm.Nonlinear.Native.Column

/-! # Indirect reads from represented columns

An edge row contains a group or vertex index. Use that exact
natural index to address a different read-only column, with neither
an integer conversion nor a scan of the target column.
-/
namespace BlockFlow.Ipm.Nonlinear.Native

open Engine NativeReal IndexedExpr IndexLoop

/-- Indexed read by an arbitrary computed offset. -/
def lookup (base : ℕ) (offset : IndexedExpr) : IndexedExpr :=
  .fetch (.app .add (.reg base) offset)

variable {m : ℕ} {p : Scatter.Plan} {b : Segment} {t u : Memory} {j : ℕ}
    {data : Fin m → ℝ} {a : Fin b.length → ℝ}

-- Sketch: Both the base register and the selected data cell are
-- preserved by the scatter invariant. The exact offset certifies
-- that their sum is the physical address of the required entry.
theorem Column.lookup (h : Column p b t j data) (hu : Scatter.State p b t a u)
    (i : Fin m) {offset : IndexedExpr} (hi : Computes u p.active offset (i.val : ℝ)) :
    Computes u p.active (lookup j offset) (data i) := by
  obtain ⟨hj,d,hd,hx⟩ := h
  exact .fetch ((Computes.reg (active_of_fixed hj) ((hu.2 j hj).trans hd)).nadd hi)
    (active_of_fixed (hx i).1) ((hu.2 _ (hx i).1).trans (hx i).2)

end BlockFlow.Ipm.Nonlinear.Native
