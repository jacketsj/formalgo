import Engine.Recursive

/-! Eliminate a return stack exactly when all recursive branches
return the recursive answer unchanged. These equations are independent of any implementation. -/

namespace Engine.Equation

variable {A B : Type}

/-- Every reachable return continuation of the selected equation is
the identity. A direct answer needs no continuation. -/
def Tail : Equation A B → Prop
  | .done _ => True
  | .recur _ k => k = id

theorem tail_done (b : B) : Tail (.done (A := A) b) := trivial

theorem tail_recur (a : A) : Tail (.recur (B := B) a id) := rfl

theorem Tail.ite {l r : Equation A B} (p : Prop) [Decidable p]
    (yes : Tail l) (no : Tail r) : Tail (if p then l else r) := by
  split <;> assumption

theorem Tail.cond {l r : Equation A B} (p : Bool)
    (yes : Tail l) (no : Tail r) : Tail (cond p l r) := by
  cases p <;> assumption

end Engine.Equation

namespace Engine.Recursive

theorem resume_identity {A B : Type} (q : Recursive A B)
    (h : ∀ a, (q.step a).Tail)
    (a c f : A) (next : q.ranked.step a = .next c f) (b : B) :
    q.ranked.resume f b = b := by
  cases e : q.step a with
  | done v => simp [ranked, e, Equation.decide] at next
  | recur x k =>
    simp only [ranked, e, Equation.decide, Decision.next.injEq] at next
    have eq := h a
    rw [e] at eq
    have hk : k = id := eq
    rw [← next.2]
    simp only [ranked, e, hk, Equation.apply, id_eq]

end Engine.Recursive
