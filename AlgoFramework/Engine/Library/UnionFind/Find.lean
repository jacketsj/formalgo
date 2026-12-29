import Engine.Library.UnionFind.State

/-!
# Logarithmic parent walk

At most floor(log₂ n)+1 parent reads suffice to reach a root
in a valid union-by-size table. Each nontrivial parent pointer
doubles the stored component size, which is positive and at
most n. A root absorbs any additional parent reads.
-/

namespace Engine.Library.UnionFind

variable {n : ℕ}

/-- Uniform parent-read allowance for a table of n vertices. -/
def findLimit (n : ℕ) : ℕ := n.log2 + 1

/-- The bounded parent walk. It remains executable without
proofs or inspection of variable-size mathematical sets. -/
def State.find (s : State n) (v : Fin n) : Fin n :=
  s.parent^[findLimit n] v

/-- A nonterminal parent walk of length k has multiplied the
initial size by at least 2^k. -/
-- Sketch: If the final vertex is not a root, no earlier one
-- was a root either. Apply doubling and induct on the walk.
theorem Valid.walk_growth {s : State n} (h : Valid s) (k : ℕ) (v : Fin n)
    (hn : s.parent (s.parent^[k] v) ≠ s.parent^[k] v) :
    2 ^ k * s.size v ≤ s.size (s.parent^[k] v) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply'] at hn ⊢
    have hprev : s.parent (s.parent^[k] v) ≠ s.parent^[k] v := by
      intro he
      apply hn
      simp only [he]
    have hh := Nat.mul_le_mul_left 2 (ih hprev)
    rw [pow_succ', Nat.mul_assoc]
    exact hh.trans (h.doubling (s.parent^[k] v) hprev)

/-- The bounded find walk returns a genuine root. -/
-- Sketch: A nonroot at the limit would have size at least
-- 2^findLimit n, strictly greater than the table size.
theorem Valid.find_root {s : State n} (h : Valid s) (v : Fin n) :
    s.parent (s.find v) = s.find v := by
  by_contra hn
  have hg := h.walk_growth (findLimit n) v hn
  have hpos : 1 ≤ s.size v := h.size_pos v
  have hsize := h.size_le (s.find v)
  have hpow : n < 2 ^ findLimit n := by
    have hn0 : n ≠ 0 := by have hh := v.isLt; omega
    exact (Nat.log2_lt hn0).mp (Nat.lt_succ_self _)
  have hle := Nat.mul_le_mul_left (2 ^ findLimit n) hpos
  rw [Nat.mul_one] at hle
  exact (not_lt_of_ge ((hle.trans hg).trans hsize)) hpow

/-- A root remains fixed by the bounded parent walk. -/
-- Sketch: Every iterate of a fixed point is the same point.
theorem State.find_of_root (s : State n) (v : Fin n) (hv : s.parent v = v) :
    s.find v = v :=
  Function.iterate_fixed hv (findLimit n)

/-- The root returned by bounded find is unique among roots
reachable by any number of parent steps. -/
-- Sketch: Extend both walks to the sum of their lengths,
-- using absorption at their root endpoints.
theorem Valid.find_eq_of_walk_root {s : State n} (h : Valid s)
    (v r : Fin n) (k : ℕ) (hk : s.parent^[k] v = r) (hr : s.parent r = r) :
    s.find v = r := by
  calc
    s.find v = s.parent^[k] (s.find v) := (Function.iterate_fixed (h.find_root v) k).symm
    _ = s.parent^[k + findLimit n] v := by rw [Function.iterate_add_apply]; rfl
    _ = s.parent^[findLimit n + k] v := by rw [Nat.add_comm k]
    _ = s.parent^[findLimit n] (s.parent^[k] v) := Function.iterate_add_apply _ _ _ _
    _ = r := by rw [hk, Function.iterate_fixed hr]

/-- Initial find returns the vertex itself. -/
-- Sketch: Every initial vertex is a singleton root.
@[simp] theorem start_find (v : Fin n) : (start n).find v = v :=
  (start n).find_of_root v (start_parent v)

/-- An old parent walk to a root extends to the same root after
linking, unless that root is the attached one, when it extends
to the receiving root. -/
-- Sketch: Induct over the old walk. Its step is unchanged
-- at every vertex except the attached root, where the new
-- pointer reaches the receiving root in one step.
theorem State.link_walk_root (s : State n) {a b : Fin n}
    (ha : s.parent a = a) (v r : Fin n) (k : ℕ)
    (hk : s.parent^[k] v = r) :
    ∃ j, (s.link a b).parent^[j] v = if r = a then b else r := by
  induction k generalizing v with
  | zero =>
    change v = r at hk
    subst r
    by_cases hv : v = a
    · refine ⟨1, ?_⟩
      simp [State.link_parent, hv]
    · refine ⟨0, ?_⟩
      simp [hv]
  | succ k ih =>
    by_cases hv : v = a
    · subst v
      rw [Function.iterate_fixed ha] at hk
      subst r
      refine ⟨1, ?_⟩
      simp [State.link_parent]
    · rw [Function.iterate_succ_apply] at hk
      obtain ⟨j, hj⟩ := ih (s.parent v) hk
      refine ⟨j + 1, ?_⟩
      rw [Function.iterate_succ_apply, State.link_parent, if_neg hv]
      exact hj

/-- Union by size changes only the attached root label in the
find results. -/
-- Sketch: Extend the old find walk using link_walk_root and
-- verify its endpoint is an actual root of the valid new table.
theorem Valid.link_find {s : State n} (h : Valid s) {a b : Fin n}
    (ha : s.parent a = a) (hb : s.parent b = b) (hne : a ≠ b)
    (hsize : s.size a ≤ s.size b) (v : Fin n) :
    (s.link a b).find v = if s.find v = a then b else s.find v := by
  let r := s.find v
  have hr := h.find_root v
  obtain ⟨j, hj⟩ := s.link_walk_root ha v r (findLimit n) rfl
  apply (h.link ha hb hne hsize).find_eq_of_walk_root v _ j hj
  by_cases he : r = a
  · simp [he, State.link_parent, hne.symm, hb]
  · simp [he, State.link_parent, hr, r]

end Engine.Library.UnionFind
