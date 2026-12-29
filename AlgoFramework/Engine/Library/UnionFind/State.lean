import Engine.Charged
import Mathlib.Data.Nat.Log
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Indexed union by size

The disjoint-set table holds an optional parent pointer and
the size of the component when its vertex was a root. Roots
have no pointer, and attaching a root to another root keeps
its old size. The larger root's size increases by the attached
size. Parent sizes at least double along nontrivial pointers,
giving logarithmic find without path compression.

The mathematical invariant also tracks the sum of all current
root sizes. This equals the number of vertices and bounds the
size entries, including those of former roots.
-/

namespace Engine.Library.UnionFind

open Finset

variable {n : ℕ}

/-- Disjoint-set storage in two fixed-size indexed vectors. -/
structure State (n : ℕ) where
  parents : Vector (Option (Fin n)) n
  sizes : Vector ℕ n

/-- A missing pointer makes the vertex its own parent. -/
def State.parent (s : State n) (v : Fin n) : Fin n :=
  (s.parents[v.val]).getD v

/-- The current or former component size. -/
def State.size (s : State n) (v : Fin n) : ℕ := s.sizes[v.val]

/-- The total size at roots, a proof-only quantity. -/
def State.rootMass (s : State n) : ℕ :=
  ∑ v, if s.parent v = v then s.size v else 0

/-- Initially every vertex is a singleton root. -/
def start (n : ℕ) : State n :=
  ⟨Vector.replicate n none, Vector.replicate n 1⟩

/-- Attach root a to root b and increase b's size. No other
parent pointer or size is changed. -/
def State.link (s : State n) (a b : Fin n) : State n :=
  ⟨s.parents.set a.val (some b), s.sizes.set b.val (s.size b + s.size a)⟩

/-- Semantic invariant for logarithmic union by size. -/
structure Valid (s : State n) : Prop where
  size_pos : ∀ v, 0 < s.size v
  size_le : ∀ v, s.size v ≤ n
  doubling : ∀ v, s.parent v ≠ v → 2 * s.size v ≤ s.size (s.parent v)
  mass : s.rootMass = n

/-- Initial parent pointers are all self-pointers. -/
-- Sketch: The stored parent entry is none.
@[simp] theorem start_parent (v : Fin n) : (start n).parent v = v := by
  simp [start, State.parent]

/-- Initial sizes are all one. -/
-- Sketch: The size vector is replicated one.
@[simp] theorem start_size (v : Fin n) : (start n).size v = 1 := by
  simp [start, State.size]

/-- The singleton initialization satisfies all union-by-size invariants. -/
-- Sketch: Every vertex is its own root with positive size one.
theorem start_valid (n : ℕ) : Valid (start n) := by
  refine ⟨fun v => by simp, fun v => ?_, fun v hv => by simp at hv, ?_⟩
  · simp only [start_size]
    have := v.isLt
    omega
  · simp [State.rootMass]

/-- Linking changes just the attached root's parent. -/
-- Sketch: Apply the vector indexed replacement equality.
theorem State.link_parent (s : State n) (a b v : Fin n) :
    (s.link a b).parent v = if v = a then b else s.parent v := by
  by_cases hv : v = a
  · subst v
    simp [State.link, State.parent]
  · simp [State.link, State.parent, Fin.val_inj, hv, Ne.symm hv]

/-- Linking increases only the receiving root's size. -/
-- Sketch: Apply the vector indexed replacement equality.
theorem State.link_size (s : State n) (a b v : Fin n) :
    (s.link a b).size v = if v = b then s.size b + s.size a else s.size v := by
  by_cases hv : v = b
  · subst v
    simp [State.link, State.size]
  · simp [State.link, State.size, Fin.val_inj, hv, Ne.symm hv]

/-- Linking is monotone for every size entry. -/
-- Sketch: The receiving root adds a nonnegative size.
theorem State.link_size_mono (s : State n) (a b v : Fin n) :
    s.size v ≤ (s.link a b).size v := by
  rw [State.link_size]
  split
  · next hv => subst v; omega
  · exact le_rfl

/-- Linking two distinct roots conserves total root mass. -/
-- Sketch: The attached root disappears from the root sum and
-- contributes the same size to the receiving root.
theorem State.link_mass (s : State n) {a b : Fin n}
    (ha : s.parent a = a) (hb : s.parent b = b) (hne : a ≠ b) :
    (s.link a b).rootMass = s.rootMass := by
  have hsum :
      (∑ v, ((if (s.link a b).parent v = v then (s.link a b).size v else 0) +
        (if v = a then s.size a else 0))) =
      ∑ v, ((if s.parent v = v then s.size v else 0) +
        (if v = b then s.size a else 0)) := by
    apply sum_congr rfl
    intro v _
    by_cases hva : v = a
    · subst v
      simp [State.link_parent, hne, hne.symm, ha]
    · by_cases hvb : v = b
      · subst v
        simp [State.link_parent, State.link_size, hva, hb]
      · simp [State.link_parent, State.link_size, hva, hvb]
  simp only [sum_add_distrib] at hsum
  simpa [State.rootMass] using hsum

/-- Any root's size is at most the total root mass. -/
-- Sketch: Its nonnegative term belongs to the finite root sum.
theorem State.size_le_mass_of_root (s : State n) (v : Fin n) (hv : s.parent v = v) :
    s.size v ≤ s.rootMass := by
  unfold State.rootMass
  have h := single_le_sum (f := fun u => if s.parent u = u then s.size u else 0)
    (fun _ _ => Nat.zero_le _) (mem_univ v)
  simpa [hv] using h

/-- Attaching the smaller of two roots to the larger preserves
the positivity, size bound, doubling and root-mass invariants. -/
-- Sketch: Only the attached root gains a nontrivial parent,
-- whose new size is at least twice the attached size. Existing
-- pointers retain or increase their receiving size. The new
-- root mass remains n, bounding its new size.
theorem Valid.link {s : State n} (h : Valid s) {a b : Fin n}
    (ha : s.parent a = a) (hb : s.parent b = b) (hne : a ≠ b)
    (hsize : s.size a ≤ s.size b) : Valid (s.link a b) := by
  have hm : (s.link a b).rootMass = n := (s.link_mass ha hb hne).trans h.mass
  have hb' : (s.link a b).parent b = b := by simp [State.link_parent, hne.symm, hb]
  refine ⟨fun v => (h.size_pos v).trans_le (s.link_size_mono a b v), ?_, ?_, hm⟩
  · intro v
    by_cases hv : v = b
    · subst v
      exact (s.link a b).size_le_mass_of_root b hb' |>.trans_eq hm
    · rw [State.link_size, if_neg hv]
      exact h.size_le v
  · intro v hv
    by_cases hva : v = a
    · subst v
      rw [State.link_parent, if_pos rfl]
      rw [State.link_size s a b a, if_neg hne, State.link_size s a b b, if_pos rfl]
      omega
    · by_cases hvb : v = b
      · subst v
        exact False.elim (hv hb')
      · rw [State.link_parent, if_neg hva] at hv ⊢
        rw [State.link_size, if_neg hvb]
        exact (h.doubling v hv).trans (s.link_size_mono a b (s.parent v))

end Engine.Library.UnionFind
