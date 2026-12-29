import BlockFlow.Ipm.Nonlinear.Cache.Scatter
import BlockFlow.Ipm.Nonlinear.Native.Column

/-! # In-place scans of sparse pairs with a nonzero initial state -/

namespace BlockFlow.Ipm.Nonlinear.Native.SparseRow

open Engine NativeReal IndexedExpr IndexLoop Spec Cache

variable {p : Scatter.Plan} {b : Segment} {t : Memory} {ι : Type}
    {es : Entries ℝ ι} {a : Fin b.length → ℝ}

/-- The columns hold keys and coefficients at matching offsets. -/
structure Row (p : Scatter.Plan) (b : Segment) (t : Memory) {n : ℕ}
    (es : Entries ℝ (Fin n)) : Prop where
  start : Cursor p.cursor es.length 0 t
  keys : Column p b t (p.cursor+3) (fun i => (es.get i).1.val)
  weights : Column p b t (p.cursor+4) (fun i => (es.get i).2)

-- Sketch: index the list by its positions, preserving order and
-- multiplicity. No initialization pass over the destination is needed.
theorem scan (idx : ι × ℝ → Fin b.length)
    (v : (Fin b.length → ℝ) → ι × ℝ → ℝ)
    (hd : p.temp+p.capacity ≤ b.base) (ha : b.Rep a t)
    (hs : Cursor p.cursor es.length 0 t)
    (hc : Scatter.Correct p b t (idx ∘ es.get) (fun x => v x ∘ es.get)) :
    ∃ u, p.code.Runs sem t u ((p.cost+2)*es.length+1) ∧
      b.Rep (es.foldl (fun x e => Function.update x (idx e) (v x e)) a) u ∧
      PreservesOutside t u (p.writeSet b) ∧ Cursor p.cursor es.length es.length u := by
  obtain ⟨u,hu,hr,he⟩ := (Scatter.scan _ _ _ _ _ hd hc).runs a t
    ⟨ha,fun _ _ => rfl⟩ hs
  refine ⟨u,hu,?_,hr.2,he⟩
  have heq : (List.finRange es.length).map es.get = es := by
    rw [← List.ofFn_eq_map,List.ofFn_get]
  conv => arg 2; rhs; rw [← heq]
  rw [List.foldl_map]
  exact hr.1

def pointer (r : ℕ) : IndexedExpr :=
  .app .add (.reg (r+5)) (column r (r+3))

theorem Row.address {n : ℕ} {es : Entries ℝ (Fin n)}
    (h : Row p b t es) {D : ℕ} (hd : t.read (p.cursor+5) = D)
    (hf : ¬p.writeSet b (p.cursor+5)) {u : Memory} (hu : Scatter.State p b t a u)
    (i : Fin es.length) (hi : Cursor p.cursor es.length i.val u) :
    Computes u p.active (pointer p.cursor) (D + (es.get i).1.val : ℕ) :=
  (Computes.reg (active_of_fixed hf) ((hu.2 _ hf).trans hd)).nadd (h.keys.get hu i hi)

end BlockFlow.Ipm.Nonlinear.Native.SparseRow
