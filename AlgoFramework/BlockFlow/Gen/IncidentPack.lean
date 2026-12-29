import BlockFlow.Core.Graph

/-!
# Compact graph of the edges incident to a parent set

Retain each original edge with at least one endpoint in the parent.
Represent parent vertices bijectively by local indices; exterior
vertices may share a dummy index. No exterior index is in the local
parent. This representation preserves all parent incidences and allows
induced flows to be transferred without computing any original-graph
flow witness in the implementation.
-/

namespace BlockFlow.Gen

open Finset

variable {n m k l : ℕ}

/-- Original edges with at least one endpoint in the parent set. -/
def incidentEdges (G : Digraph n m) (A : Finset (Fin n)) : Finset (Fin m) :=
  univ.filter fun e => G.tail e ∈ A ∨ G.head e ∈ A

/-- Representation contract of a packed parent graph. -/
structure IncidentPack (G : Digraph n m) (A : Finset (Fin n)) (k l : ℕ) where
  pack : Fin n → Fin k
  localA : Finset (Fin k)
  inside : ∀ v, v ∈ A ↔ pack v ∈ localA
  injective_inside : Set.InjOn pack ↑A
  covers : ∀ w ∈ localA, ∃ v ∈ A, pack v = w
  edge : Fin l ↪ Fin m
  edge_mem : ∀ e, (∃ i, edge i = e) ↔ e ∈ incidentEdges G A
  vertex_le : k ≤ n
  vertex_local : k ≤ A.card + 1

namespace IncidentPack

variable {G : Digraph n m} {A : Finset (Fin n)} (p : IncidentPack G A k l)

/-- The compact graph uses the packed endpoints of retained edges. -/
def graph : Digraph k l :=
  ⟨fun i => p.pack (G.tail (p.edge i)), fun i => p.pack (G.head (p.edge i))⟩

/-- Capacities of retained edges. -/
def cap {R : Type*} (c : Fin m → R) : Fin l → R := fun i => c (p.edge i)

/-- Translate a local cut to its original parent vertex subset. -/
def liftSet (U : Finset (Fin k)) : Finset (Fin n) := A.filter fun v => p.pack v ∈ U

/-- Map an original parent subset to its local position set. -/
def localSet (U : Finset (Fin n)) : Finset (Fin k) := U.image p.pack

-- Sketch: The lifted set is a filter of the original parent.
theorem liftSet_subset (U : Finset (Fin k)) : p.liftSet U ⊆ A := filter_subset _ _

-- Sketch: The local set of an original parent subset is inside the local parent.
theorem localSet_subset {U : Finset (Fin n)} (hU : U ⊆ A) : p.localSet U ⊆ p.localA := by
  intro w hw
  obtain ⟨v, hv, rfl⟩ := mem_image.mp hw
  exact (p.inside v).mp (hU hv)

-- Sketch: On a parent subset the pack map is injective, so lifting its image
-- recovers precisely the original members.
theorem lift_local {U : Finset (Fin n)} (hU : U ⊆ A) : p.liftSet (p.localSet U) = U := by
  ext v
  simp only [liftSet, localSet, mem_filter, mem_image]
  constructor
  · rintro ⟨hv, u, hu, he⟩
    exact p.injective_inside (hU hu) hv he ▸ hu
  · intro hv
    exact ⟨hU hv, v, hv, rfl⟩

-- Sketch: Coverage provides an original preimage for every local parent member.
theorem local_lift {U : Finset (Fin k)} (hU : U ⊆ p.localA) : p.localSet (p.liftSet U) = U := by
  ext w
  simp only [localSet, liftSet, mem_image, mem_filter]
  constructor
  · rintro ⟨v, ⟨_, hv⟩, rfl⟩
    exact hv
  · intro hw
    obtain ⟨v, hv, rfl⟩ := p.covers w (hU hw)
    exact ⟨v, ⟨hv, hw⟩, rfl⟩

-- Sketch: The local parent membership predicate agrees with the original.
theorem lift_parent : p.liftSet p.localA = A := by
  ext v
  simp only [liftSet, mem_filter, ← p.inside, and_self]

-- Sketch: Injectivity and coverage identify the local parent with the image.
theorem local_parent : p.localSet A = p.localA :=
  (congrArg p.localSet p.lift_parent).symm.trans (p.local_lift Subset.rfl)

-- Sketch: The complete parent bijection preserves its cardinality.
theorem parent_card : p.localA.card = A.card := by
  rw [← p.local_parent]
  exact card_image_of_injOn p.injective_inside

-- Sketch: If one endpoint is in A, equality of local indices forces the other
-- endpoint into A and injectivity identifies the original vertices.
theorem pack_eq_iff {v w : Fin n} (hv : v ∈ A) : p.pack w = p.pack v ↔ w = v := by
  constructor
  · intro h
    have hw : w ∈ A := (p.inside w).mpr (h.symm ▸ (p.inside v).mp hv)
    exact p.injective_inside hw hv h
  · rintro rfl
    rfl

-- Sketch: Retained-edge coverage identifies the indexed image exactly with
-- the incident-edge finite set.
theorem edge_image : (univ : Finset (Fin l)).map p.edge = incidentEdges G A := by
  ext e
  simpa only [mem_map, mem_univ, true_and] using p.edge_mem e

-- Sketch: Reindex an edge sum by the injective embedding.
theorem sum_edges {R : Type*} [AddCommMonoid R] (f : Fin m → R) :
    ∑ i, f (p.edge i) = ∑ e ∈ incidentEdges G A, f e := by
  rw [← p.edge_image, sum_map]

-- Sketch: Every retained edge is in the original edge set.
include p in
theorem edge_le : l ≤ m := by
  have h := card_le_univ (incidentEdges G A)
  rw [← p.edge_image, card_map, card_univ, Fintype.card_fin, Fintype.card_fin] at h
  exact h

/-- Mathematical inverse lookup on a local parent vertex. -/
noncomputable def original (w : Fin k) (hw : w ∈ p.localA) : Fin n :=
  (p.covers w hw).choose

-- Sketch: The inverse's witness belongs to the original parent.
theorem original_mem (w : Fin k) (hw : w ∈ p.localA) : p.original w hw ∈ A :=
  (p.covers w hw).choose_spec.1

-- Sketch: The inverse's witness has the prescribed local index.
theorem pack_original (w : Fin k) (hw : w ∈ p.localA) : p.pack (p.original w hw) = w :=
  (p.covers w hw).choose_spec.2

-- Sketch: Injectivity on A identifies the inverse of a packed member.
theorem original_pack (v : Fin n) (hv : v ∈ A) :
    p.original (p.pack v) ((p.inside v).mp hv) = v :=
  p.injective_inside (p.original_mem _ _) hv (p.pack_original _ _)

/-- Restrict a vector to the parent and pack it, zero outside the local parent. -/
noncomputable def restrict {R : Type*} [Zero R] (x : Fin n → R) (w : Fin k) : R :=
  if hw : w ∈ p.localA then x (p.original w hw) else 0

/-- Lift a local vector to original positions, zero outside the original parent. -/
def expand {R : Type*} [Zero R] (x : Fin k → R) (v : Fin n) : R :=
  if v ∈ A then x (p.pack v) else 0

-- Sketch: On an original parent vertex the mathematical inverse is exact.
theorem restrict_pack {R : Type*} [Zero R] (x : Fin n → R) (v : Fin n) (hv : v ∈ A) :
    p.restrict x (p.pack v) = x v := by
  unfold restrict
  rw [dif_pos ((p.inside v).mp hv), p.original_pack v hv]

-- Sketch: At outside vertices both the original supported vector and its
-- expansion vanish, while inverse lookup agrees at inside vertices.
theorem expand_restrict {R : Type*} [Zero R] (x : Fin n → R) (hx : ∀ v, v ∉ A → x v = 0) :
    p.expand (p.restrict x) = x := by
  funext v
  by_cases hv : v ∈ A
  · simp [expand, hv, p.restrict_pack x v hv]
  · simp [expand, hv, hx v hv]

-- Sketch: The injective local image of the lifted cut is the cut itself.
-- Reindex the sum by that image.
theorem sum_lift {R : Type*} [AddCommMonoid R] (U : Finset (Fin k)) (hU : U ⊆ p.localA)
    (f : Fin k → R) : ∑ w ∈ U, f w = ∑ v ∈ p.liftSet U, f (p.pack v) := by
  calc
    _ = ∑ w ∈ p.localSet (p.liftSet U), f w := by rw [p.local_lift hU]
    _ = _ := by
      unfold localSet
      apply sum_image
      intro x hx y hy he
      exact p.injective_inside (p.liftSet_subset U hx) (p.liftSet_subset U hy) he

end IncidentPack
end BlockFlow.Gen
