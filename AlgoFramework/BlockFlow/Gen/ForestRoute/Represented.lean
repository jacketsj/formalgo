import BlockFlow.Gen.ForestRoute.Residual
import BlockFlow.Gen.ForestRouting

/-!
# Represented rooted forest for exact routing

A rooted forest is represented by one parent arc per nonroot
vertex and a list of all vertices, with children preceding
parents. The arc points from the child to its parent in the
undirected forest, retaining the original edge orientation.
These are the only data needed by the postorder routing scan.
The proof relates the represented edges to a mathematical
forest used in the exact-balance estimates.
-/

namespace BlockFlow.Gen.ForestRoute

open Engine Engine.Library BlockFlow.Gen.BinaryRounding

variable {n m : ℕ}

/-- Parent arcs and an actual postorder enumeration, with all roots
included. -/
structure Postorder (n m : ℕ) where
  parents : Vector (Option (Euler.Arc m)) n
  vertices : List (Fin n)

/-- Indexed lookup of a vertex's parent arc. -/
def Postorder.parent (p : Postorder n m) (v : Fin n) : Option (Euler.Arc m) :=
  vectorFn p.parents v

/-- A represented edge belongs to the supplied list's child vertices. -/
def Postorder.uses (p : Postorder n m) (vs : List (Fin n)) (e : Fin m) : Prop :=
  ∃ v ∈ vs, ∃ a, p.parent v = some a ∧ a.1 = e

/-- The stored postorder data describe exactly the selected edges,
each once with its own nonloop child endpoint. -/
structure Postorder.Rep (x : Euler.Input n m) (p : Postorder n m)
    (F : Finset (Fin m)) : Prop where
  nodup : p.vertices.Nodup
  cover : ∀ v, v ∈ p.vertices
  child : ∀ v a, p.parent v = some a → x.graph.tail a = v
  nonloop : ∀ v a, p.parent v = some a → x.graph.head a ≠ v
  order : p.vertices.Pairwise (fun v u =>
    ∀ a, p.parent u = some a → x.graph.head a ≠ v)
  unique : ∀ v u a b, p.parent v = some a → p.parent u = some b →
    a.1 = b.1 → v = u
  selected : ∀ e, p.uses p.vertices e ↔ e ∈ F

/-- A represented postorder has exactly one entry per vertex. -/
-- Sketch: A duplicate-free, exhaustive finite enumeration has full cardinality.
theorem Postorder.Rep.length {x : Euler.Input n m} {p : Postorder n m}
    {F : Finset (Fin m)} (h : p.Rep x F) : p.vertices.length = n := by
  classical
  rw [← List.toFinset_card_of_nodup h.nodup]
  have he : p.vertices.toFinset = Finset.univ := by
    ext v
    simp [h.cover v]
  rw [he, Finset.card_univ, Fintype.card_fin]

/-- A root contributes no represented edge. -/
-- Sketch: Expand membership in the head-plus-tail list.
theorem Postorder.uses_cons_none (p : Postorder n m) {v : Fin n}
    {vs : List (Fin n)} (h : p.parent v = none) (e : Fin m) :
    p.uses (v :: vs) e ↔ p.uses vs e := by
  constructor
  · rintro ⟨u, hu, a, ha, rfl⟩
    rcases List.mem_cons.mp hu with rfl | hu
    · rw [h] at ha
      contradiction
    · exact ⟨u, hu, a, ha, rfl⟩
  · rintro ⟨u, hu, a, ha, rfl⟩
    exact ⟨u, List.mem_cons_of_mem _ hu, a, ha, rfl⟩

/-- A nonroot contributes its parent edge plus the remaining list's edges. -/
-- Sketch: Split whether the represented child is the first list entry.
theorem Postorder.uses_cons_some (p : Postorder n m) {v : Fin n}
    {vs : List (Fin n)} {a : Euler.Arc m} (h : p.parent v = some a) (e : Fin m) :
    p.uses (v :: vs) e ↔ e = a.1 ∨ p.uses vs e := by
  constructor
  · rintro ⟨u, hu, b, hb, rfl⟩
    rcases List.mem_cons.mp hu with rfl | hu
    · rw [h, Option.some.injEq] at hb
      exact Or.inl (congrArg Prod.fst hb.symm)
    · exact Or.inr ⟨u, hu, b, hb, rfl⟩
  · rintro (rfl | ⟨u, hu, b, hb, rfl⟩)
    · exact ⟨v, List.mem_cons_self, a, h, rfl⟩
    · exact ⟨u, List.mem_cons_of_mem _ hu, b, hb, rfl⟩

/-- A parent's edge does not occur again in its remaining postorder. -/
-- Sketch: Use uniqueness of the represented child of an edge.
theorem Postorder.Rep.uses_tail_not {x : Euler.Input n m} {p : Postorder n m}
    {F : Finset (Fin m)} (h : p.Rep x F) {v : Fin n} {vs : List (Fin n)}
    {a : Euler.Arc m} (ha : p.parent v = some a) (hnd : (v :: vs).Nodup) :
    ¬ p.uses vs a.1 := by
  rintro ⟨u, hu, b, hb, he⟩
  have hvu := h.unique v u a b ha hb he.symm
  subst u
  exact (List.nodup_cons.mp hnd).1 hu

/-- At its postorder visit a vertex has no remaining child edge. -/
-- Sketch: The child of any remaining represented edge is different
-- from the visited vertex, and ordering excludes its parent too.
theorem Postorder.Rep.tail_edges_away {x : Euler.Input n m} {p : Postorder n m}
    {F : Finset (Fin m)} (h : p.Rep x F) {v : Fin n} {vs : List (Fin n)}
    (hnd : (v :: vs).Nodup)
    (ho : (v :: vs).Pairwise (fun v u =>
      ∀ a, p.parent u = some a → x.graph.head a ≠ v))
    {e : Fin m} (he : p.uses vs e) :
    x.graph.src e ≠ v ∧ x.graph.dst e ≠ v := by
  rcases he with ⟨u, hu, a, ha, rfl⟩
  have htail := h.child u a ha
  have hhead := (List.pairwise_cons.mp ho).1 u hu a ha
  have hne : x.graph.tail a ≠ v := by
    rw [htail]
    intro huv
    exact (List.nodup_cons.mp hnd).1 (huv ▸ hu)
  rcases a with ⟨e, b⟩
  cases b
  · exact ⟨hhead, hne⟩
  · exact ⟨hne, hhead⟩

end BlockFlow.Gen.ForestRoute
