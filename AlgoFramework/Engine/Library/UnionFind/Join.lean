import Engine.Library.UnionFind.Find

/-!
# Joining two equivalence classes

Join compares the two root labels, leaves the table alone
when they coincide, and otherwise attaches the smaller
root to the larger. The exact effect on the find-equivalence
relation merges only the two old classes.
-/

namespace Engine.Library.UnionFind

variable {n : ℕ}

/-- Result of an attempted union, recording whether a merge occurred. -/
structure JoinResult (n : ℕ) where
  state : State n
  merged : Bool

/-- Join two root labels. -/
def State.joinRoots (s : State n) (a b : Fin n) : JoinResult n :=
  if a = b then ⟨s, false⟩
  else if s.size a ≤ s.size b then ⟨s.link a b, true⟩
  else ⟨s.link b a, true⟩

/-- Join the equivalence classes of two supplied vertices. -/
def State.join (s : State n) (u v : Fin n) : JoinResult n :=
  s.joinRoots (s.find u) (s.find v)

/-- A merge occurs precisely when the root labels differ. -/
-- Sketch: Split the root test and the size comparison.
@[simp] theorem State.joinRoots_merged (s : State n) (a b : Fin n) :
    (s.joinRoots a b).merged = decide (a ≠ b) := by
  by_cases he : a = b
  · simp [State.joinRoots, he]
  · by_cases hs : s.size a ≤ s.size b <;> simp [State.joinRoots, he, hs]

/-- Joined root tables preserve validity. -/
-- Sketch: The equal-root branch is unchanged; distinct roots
-- use the union-by-size link invariant in one direction.
theorem Valid.joinRoots {s : State n} (h : Valid s) {a b : Fin n}
    (ha : s.parent a = a) (hb : s.parent b = b) : Valid (s.joinRoots a b).state := by
  unfold State.joinRoots
  split
  · exact h
  · next hne =>
    split
    · next hsize => exact h.link ha hb hne hsize
    · next hsize => exact h.link hb ha (Ne.symm hne) (Nat.le_of_not_ge hsize)

/-- Replacing one label by another identifies just those two
classes in addition to preexisting equalities. -/
-- Sketch: Inspect whether either old label is the replaced label.
theorem rename_eq_iff {a b r q : Fin n} :
    ((if r = a then b else r) = (if q = a then b else q)) ↔
      r = q ∨ (r = a ∧ q = b) ∨ (r = b ∧ q = a) := by
  by_cases hr : r = a <;> by_cases hq : q = a <;> simp [hr, hq] ; aesop

/-- Joining two root labels merges just their previous classes
under the bounded find operation. -/
-- Sketch: Equal labels leave the table unchanged. Otherwise
-- use the link-find equality and the elementary label replacement
-- characterization, symmetrizing the exchanged roles when needed.
theorem Valid.joinRoots_find_eq {s : State n} (h : Valid s) {a b : Fin n}
    (ha : s.parent a = a) (hb : s.parent b = b) (i j : Fin n) :
    (s.joinRoots a b).state.find i = (s.joinRoots a b).state.find j ↔
      s.find i = s.find j ∨
        (s.find i = a ∧ s.find j = b) ∨ (s.find i = b ∧ s.find j = a) := by
  unfold State.joinRoots
  by_cases he : a = b
  · subst b
    rw [if_pos (rfl : a = a)]
    constructor
    · exact Or.inl
    · rintro (hij | ⟨hi, hj⟩ | ⟨hi, hj⟩)
      · exact hij
      · exact hi.trans hj.symm
      · exact hi.trans hj.symm
  · rw [if_neg he]
    by_cases hs : s.size a ≤ s.size b
    · rw [if_pos hs]
      change (s.link a b).find i = (s.link a b).find j ↔ _
      rw [h.link_find ha hb he hs, h.link_find ha hb he hs]
      exact rename_eq_iff
    · rw [if_neg hs]
      change (s.link b a).find i = (s.link b a).find j ↔ _
      rw [h.link_find hb ha (Ne.symm he) (Nat.le_of_not_ge hs),
        h.link_find hb ha (Ne.symm he) (Nat.le_of_not_ge hs), rename_eq_iff]
      tauto

/-- Joining arbitrary vertices preserves table validity. -/
-- Sketch: Bounded find returns genuine roots, so use joinRoots.
theorem Valid.join {s : State n} (h : Valid s) (u v : Fin n) :
    Valid (s.join u v).state :=
  h.joinRoots (h.find_root u) (h.find_root v)

/-- Vertex union merges precisely the two old find classes. -/
-- Sketch: Apply root joining to the actual bounded find labels.
theorem Valid.join_find_eq {s : State n} (h : Valid s) (u v i j : Fin n) :
    (s.join u v).state.find i = (s.join u v).state.find j ↔
      s.find i = s.find j ∨
        (s.find i = s.find u ∧ s.find j = s.find v) ∨
        (s.find i = s.find v ∧ s.find j = s.find u) :=
  h.joinRoots_find_eq (h.find_root u) (h.find_root v) i j

/-- The vertex union reports a merge exactly when its classes
were distinct. -/
-- Sketch: Substitute the two actual root labels in joinRoots_merged.
@[simp] theorem State.join_merged (s : State n) (u v : Fin n) :
    (s.join u v).merged = decide (s.find u ≠ s.find v) :=
  s.joinRoots_merged _ _

end Engine.Library.UnionFind
