import MachineKit.HandleRoute

/-! Composition of code over indirection. A proof records the logical
states, including only live blocks. Physical allocations can outlive a
logical reference. The space for them is paid for by the same step bound. -/

namespace MachineKit.Control.Handles
open Formalgo.Lib.IR

/-- A local step estimate is uniform over every assignment of the
incoming handles and every sufficiently large ambient word cap. -/
structure Run (W : Nat) (p : Stmt) (s u : State) (k : Nat) : Prop where
  words : heapWords u.heap ≤ heapWords s.heap + k
  exec : ∀ {V : Nat} {t : State}, 1 < V → W ≤ V → View s.heap.length s t →
    t.heap.length + k < V →
    ∃ r j, Exec [] V p t r j ∧ View u.heap.length u r ∧
      r.heap.length ≤ t.heap.length + k ∧ j ≤ k

namespace Run
variable {W V i j : Nat} {p q : Stmt} {s u z : State} {e : Expr} {v : Nat}

theorem widen (h : Run W p s u i) (le : W ≤ V) : Run V p s u i :=
  ⟨h.words, fun one enough => h.exec one (Nat.le_trans le enough)⟩

theorem weaken (h : Run W p s u i) (le : i ≤ j) : Run W p s u j where
  words := Nat.le_trans h.words (Nat.add_le_add_left le _)
  exec := by
    intro V t one enough view room
    obtain ⟨r,k,run,last,bound,work⟩ := h.exec one enough view (by omega)
    exact ⟨r,k,run,last,by omega,by omega⟩

theorem seq (h : Run W p s u i) (g : Run W q u z j) : Run W (.seq p q) s z (i+j) where
  words := by have := h.words; have := g.words; omega
  exec := by
    intro V t one enough view room
    obtain ⟨r,k,l,middle,a,b⟩ := h.exec one enough view (by omega)
    obtain ⟨a',k',right,last,c,d⟩ := g.exec one enough middle (by omega)
    exact ⟨a',k+k', .seq l right,last,by omega,by omega⟩

theorem ifTrue (he : evalExpr W s.env e = some v) (hv : v ≠ 0) (h : Run W p s u i) :
    Run W (.ifThenElse (liftExpr e) p q) s u (i+1) where
  words := by have := h.words; omega
  exec := by
    intro V t one enough view room
    obtain ⟨r,k,l,last,a,b⟩ := h.exec one enough view (by omega)
    exact ⟨r,_, .ifTrue (view.eval (widen_eval he enough)) hv l,last,by omega,by omega⟩

theorem ifFalse (he : evalExpr W s.env e = some 0) (h : Run W q s u i) :
    Run W (.ifThenElse (liftExpr e) p q) s u (i+1) where
  words := by have := h.words; omega
  exec := by
    intro V t one enough view room
    obtain ⟨r,k,l,last,a,b⟩ := h.exec one enough view (by omega)
    exact ⟨r,_, .ifFalse (view.eval (widen_eval he enough)) l,last,by omega,by omega⟩

theorem whileFalse (he : evalExpr W s.env e = some 0) :
    Run W (.whileLoop (liftExpr e) p) s s 1 where
  words := by omega
  exec := by
    intro V t _ enough view _
    exact ⟨t,1,.whileFalse (view.eval (widen_eval he enough)),view,by omega,le_refl _⟩

theorem whileTrue (he : evalExpr W s.env e = some v) (hv : v ≠ 0)
    (h : Run W p s u i) (g : Run W (.whileLoop (liftExpr e) p) u z j) :
    Run W (.whileLoop (liftExpr e) p) s z (1+i+j) where
  words := by have := h.words; have := g.words; omega
  exec := by
    intro V t one enough view room
    obtain ⟨r,k,l,middle,a,b⟩ := h.exec one enough view (by omega)
    obtain ⟨a',k',right,last,c,d⟩ := g.exec one enough middle (by omega)
    exact ⟨a',_, .whileTrue (view.eval (widen_eval he enough)) hv l right,
      last,by omega,by omega⟩

end Run
end MachineKit.Control.Handles
