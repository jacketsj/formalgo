import BlockFlow.Gen.ForestRoute.Discovery.Advance

/-!
# Parent paths in a finite postorder

In an exhaustive child-before-parent list, every vertex can
follow parent arcs to a root. The proof is induction on the
list suffix; any parent of a remaining vertex occurs in that
suffix strictly after its child. Two distinct vertices cannot
assign one another as parents, so each represented edge has
at most one child endpoint.
-/

namespace BlockFlow.Gen.ForestRoute.Discovery

open Engine Engine.Library BlockFlow.Gen.BinaryRounding
open BlockFlow.Gen.ForestRouting

variable {n m : ℕ}

/-- The edge set represented by the parent arcs, used only
for the connectivity proof. -/
noncomputable def selectedEdges (p : Postorder n m) : Finset (Fin m) :=
  open Classical in Finset.univ.filter fun e => p.uses p.vertices e

/-- Parent-edge set membership is precisely represented use. -/
-- Sketch: Unfold the finite filter.
@[simp] theorem mem_selectedEdges (p : Postorder n m) (e : Fin m) :
    e ∈ selectedEdges p ↔ p.uses p.vertices e := by
  classical
  simp [selectedEdges]

/-- An oriented arc gives the corresponding undirected edge
adjacency between its endpoints. -/
-- Sketch: Split the arc direction flag.
theorem arc_adj (x : Euler.Input n m) {F : Finset (Fin m)}
    (a : Euler.Arc m) (ha : a.1 ∈ F) :
    adjIn (storedGraph x) F (x.graph.tail a) (x.graph.head a) := by
  rcases a with ⟨e, dir⟩
  cases dir
  · exact ⟨e, ha, Or.inr ⟨rfl, rfl⟩⟩
  · exact ⟨e, ha, Or.inl ⟨rfl, rfl⟩⟩

/-- Every vertex in a closed child-before-parent suffix reaches
a root using only the selected parent edges. -/
-- Sketch: Induct on the suffix. A later vertex cannot point
-- to its first vertex, so the tail is closed. The first
-- vertex is a root or has its parent in the tail.
theorem parent_reaches_root (x : Euler.Input n m) (p : Postorder n m)
    (A : Finset (Fin m))
    (ht : ∀ v a, p.parent v = some a → x.graph.tail a = v)
    (hn : ∀ v a, p.parent v = some a → x.graph.head a ≠ v)
    (he : ∀ v a, p.parent v = some a → a.1 ∈ A)
    (vs : List (Fin n))
    (ho : vs.Pairwise (fun v u => ∀ a, p.parent u = some a → x.graph.head a ≠ v))
    (hc : ∀ v ∈ vs, ∀ a, p.parent v = some a → x.graph.head a ∈ vs) :
    ∀ v ∈ vs, ∃ r : Fin n, p.parent r = none ∧ reach (storedGraph x) A v r := by
  induction vs with
  | nil =>
    intro v hv
    simp at hv
  | cons u us ih =>
    obtain ⟨hfirst, htail⟩ := List.pairwise_cons.mp ho
    have hclose : ∀ v ∈ us, ∀ a, p.parent v = some a → x.graph.head a ∈ us := by
      intro v hv a ha
      have hh := hc v (List.mem_cons_of_mem _ hv) a ha
      exact (List.mem_cons.mp hh).resolve_left (hfirst v hv a ha)
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · cases ha : p.parent v with
      | none => exact ⟨v, ha, Relation.ReflTransGen.refl⟩
      | some a =>
        have hh := hc v List.mem_cons_self a ha
        have htailmem := (List.mem_cons.mp hh).resolve_left (hn v a ha)
        obtain ⟨r, hr, hreach⟩ := ih htail hclose (x.graph.head a) htailmem
        have hadj := arc_adj x a (he v a ha)
        rw [ht v a ha] at hadj
        exact ⟨r, hr, reach_trans (Relation.ReflTransGen.single hadj) hreach⟩
    · exact ih htail hclose v hv

/-- Two vertices in a child-before-parent list cannot have
parent arcs pointing to one another. -/
-- Sketch: Induct over the list until the first of the two
-- vertices appears; its later partner's parent is excluded
-- from pointing back to it by pairwise ordering.
theorem no_mutual_parent (x : Euler.Input n m) (p : Postorder n m)
    (vs : List (Fin n))
    (ho : vs.Pairwise (fun v u => ∀ a, p.parent u = some a → x.graph.head a ≠ v))
    {v u : Fin n} (hv : v ∈ vs) (hu : u ∈ vs) (hne : v ≠ u)
    {a b : Euler.Arc m} (ha : p.parent v = some a) (hb : p.parent u = some b)
    (hpa : x.graph.head a = u) (hpb : x.graph.head b = v) : False := by
  induction vs with
  | nil => simp at hv
  | cons w ws ih =>
    obtain ⟨hfirst, htail⟩ := List.pairwise_cons.mp ho
    rcases List.mem_cons.mp hv with rfl | hv'
    · have hu' := (List.mem_cons.mp hu).resolve_left hne.symm
      exact hfirst u hu' b hb hpb
    · rcases List.mem_cons.mp hu with rfl | hu'
      · exact hfirst v hv' a ha hpa
      · exact ih htail hv' hu'

/-- Two oriented incidences of the same edge are either equal
or reversals of one another. -/
-- Sketch: Compare the direction flags.
theorem arc_eq_or_flip {a b : Euler.Arc m} (h : a.1 = b.1) :
    a = b ∨ b = Incidence.flip a := by
  rcases a with ⟨e, dir⟩
  rcases b with ⟨f, dir'⟩
  change e = f at h
  subst f
  cases dir <;> cases dir' <;> simp [Incidence.flip]

/-- Each represented edge has a unique child endpoint in an
exhaustive child-before-parent list. -/
-- Sketch: Equal oriented arcs have equal tails. Reversed arcs
-- would make the two distinct child vertices mutual parents.
theorem parent_unique (x : Euler.Input n m) (p : Postorder n m)
    (ht : ∀ v a, p.parent v = some a → x.graph.tail a = v)
    (hc : ∀ v, v ∈ p.vertices)
    (ho : p.vertices.Pairwise (fun v u =>
      ∀ a, p.parent u = some a → x.graph.head a ≠ v))
    (v u : Fin n) (a b : Euler.Arc m) (ha : p.parent v = some a)
    (hb : p.parent u = some b) (he : a.1 = b.1) : v = u := by
  rcases arc_eq_or_flip he with rfl | hflip
  · exact (ht v a ha).symm.trans (ht u a hb)
  · by_contra hne
    have hpa : x.graph.head a = u := by rw [← Incidence.tail_flip, ← hflip, ht u b hb]
    have hpb : x.graph.head b = v := by rw [hflip, Incidence.head_flip, ht v a ha]
    exact no_mutual_parent x p p.vertices ho (hc v) (hc u) hne ha hb hpa hpb

end BlockFlow.Gen.ForestRoute.Discovery
