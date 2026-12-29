import BlockFlow.MaxFlow.Problem

/-!
# L7: residual reachability and simple directed paths

A residual arc advances along an unsaturated original edge, or
backwards along an edge carrying positive flow. Every reachable
vertex has a simple residual path. When prepending a vertex
already present in a path, take the suffix starting there instead.
This provides a finite path whose unit augmentation uses each
edge at most once.
-/

namespace BlockFlow.MaxFlow.Input

open Finset

variable (P : Input)

/-- Directed residual adjacency of an integral flow. -/
def ResidualAdj (f : Fin P.m → ℕ) (u v : Fin P.n) : Prop :=
  ∃ e, (P.G.tail e = u ∧ P.G.head e = v ∧ f e < P.cap e) ∨
    (P.G.head e = u ∧ P.G.tail e = v ∧ 0 < f e)

/-- Simple directed residual path with its visited vertex set. -/
inductive ResidualPath (f : Fin P.m → ℕ) : Fin P.n → Fin P.n → Finset (Fin P.n) → Prop
  | nil (v : Fin P.n) : ResidualPath f v v {v}
  | cons {u v w : Fin P.n} {S : Finset (Fin P.n)}
      (arc : P.ResidualAdj f u v) (tail : ResidualPath f v w S) (fresh : u ∉ S) :
      ResidualPath f u w (insert u S)

namespace ResidualPath

variable {P} {f : Fin P.m → ℕ} {u v : Fin P.n} {S : Finset (Fin P.n)}

/-- The first vertex belongs to a simple path's visited set. -/
-- Sketch: Both constructors insert their first vertex.
theorem start_mem (p : P.ResidualPath f u v S) : u ∈ S := by
  cases p <;> simp

/-- A vertex appearing on a simple path has a suffix reaching the end. -/
-- Sketch: In the cons case either the vertex is the first one or it
-- lies in the remaining path; use induction in the latter case.
theorem suffix (p : P.ResidualPath f u v S) {x : Fin P.n} (hx : x ∈ S) :
    ∃ T, P.ResidualPath f x v T := by
  induction p with
  | nil y =>
    have heq := Finset.mem_singleton.mp hx
    subst x
    exact ⟨_, .nil _⟩
  | @cons a b c T arc tail fresh ih =>
    rcases Finset.mem_insert.mp hx with h | h
    · subst x
      exact ⟨_, .cons arc tail fresh⟩
    · exact ih h

/-- Reachability supplies a path with no repeated vertices. -/
-- Sketch: Induct on the relation closure by prepending arcs. If the
-- new head is already visited, select its suffix; otherwise prepend.
theorem exists_of_reach (h : Relation.ReflTransGen (P.ResidualAdj f) u v) :
    ∃ S, P.ResidualPath f u v S := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨_, .nil _⟩
  | @head a b hab h ih =>
    obtain ⟨T, p⟩ := ih
    by_cases hm : a ∈ T
    · exact p.suffix hm
    · exact ⟨_, .cons hab p hm⟩

end ResidualPath
end BlockFlow.MaxFlow.Input
