import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.List.Nodup

/-! A worklist represents a predicate exactly. A step that processes the
head and may enable another index needs at most two conditional prepends.
Natural-valued potentials admit local balance equations without subtraction. -/

namespace Engine.ActiveSet

variable {ι : Type*} {P Q : ι → Prop} {xs : List ι} {u v : ι}

/-- The worklist contains every active index exactly once. -/
structure Valid (P : ι → Prop) (xs : List ι) : Prop where
  nodup : xs.Nodup
  mem : ∀ i, i ∈ xs ↔ P i

theorem Valid.head (h : Valid P (u :: xs)) : P u :=
  (h.mem u).mp List.mem_cons_self

theorem Valid.mem_tail (h : Valid P (u :: xs)) (i : ι) :
    i ∈ xs ↔ P i ∧ i ≠ u := by
  constructor
  · intro hi
    refine ⟨(h.mem i).mp (List.mem_cons_of_mem u hi), ?_⟩
    rintro rfl
    exact (List.nodup_cons.mp h.nodup).1 hi
  · rintro ⟨hi, ne⟩
    exact (List.mem_cons.mp ((h.mem i).mpr hi)).resolve_left ne

theorem Valid.empty (h : Valid P []) (i : ι) : ¬ P i := by
  simpa using (h.mem i).symm

/-- Conditionally allocate one cons cell, looking only at the given decision. -/
def prependIf (i : ι) (p : Prop) [Decidable p] (xs : List ι) : List ι :=
  if p then i :: xs else xs

@[simp] theorem mem_prependIf (i x : ι) (p : Prop) [Decidable p] (xs : List ι) :
    x ∈ prependIf i p xs ↔ (x = i ∧ p) ∨ x ∈ xs := by
  by_cases hp : p <;> simp [prependIf, hp]

theorem nodup_prependIf (i : ι) (p : Prop) [Decidable p] {xs : List ι}
    (hn : xs.Nodup) (fresh : p → i ∉ xs) : (prependIf i p xs).Nodup := by
  by_cases hp : p
  · simpa [prependIf, hp, List.nodup_cons] using And.intro (fresh hp) hn
  · simpa [prependIf, hp] using hn

/-- Process the head, prepending it again if it is still active. -/
def updateOne (Q : ι → Prop) (u : ι) [Decidable (Q u)] (xs : List ι) : List ι :=
  prependIf u (Q u) xs

/-- Activate an index in a worklist if it became active during the step. -/
def activate (P Q : ι → Prop) (v : ι) [Decidable (P v)] [Decidable (Q v)]
    (xs : List ι) : List ι :=
  prependIf v (¬ P v ∧ Q v) xs

/-- Process the head and possibly activate a second index, using the old
tail. Only three local decisions and at most two cons cells are needed. -/
def updatePair (P Q : ι → Prop) (u v : ι) [Decidable (Q u)] [Decidable (P v)]
    [Decidable (Q v)] (xs : List ι) : List ι :=
  updateOne Q u (activate P Q v xs)

theorem Valid.updateOne [Decidable (Q u)] (h : Valid P (u :: xs))
    (frame : ∀ i, i ≠ u → (P i ↔ Q i)) : Valid Q (updateOne Q u xs) := by
  refine ⟨nodup_prependIf u (Q u) (List.nodup_cons.mp h.nodup).2
    (fun _ => (List.nodup_cons.mp h.nodup).1), ?_⟩
  intro i
  rw [ActiveSet.updateOne, mem_prependIf, h.mem_tail]
  by_cases hi : i = u
  · subst i
    simp
  · simp [hi, frame i hi]

theorem Valid.activate [Decidable (P v)] [Decidable (Q v)] (h : Valid P xs)
    (persist : P v → Q v) (frame : ∀ i, i ≠ v → (P i ↔ Q i)) :
    Valid Q (activate P Q v xs) := by
  refine ⟨nodup_prependIf v (¬ P v ∧ Q v) h.nodup
    (fun hv hm => hv.1 ((h.mem v).mp hm)), ?_⟩
  intro i
  rw [ActiveSet.activate, mem_prependIf, h.mem]
  by_cases hi : i = v
  · subst i
    by_cases hp : P v
    · simp [hp, persist hp]
    · simp [hp]
  · simp [hi, frame i hi]

/-- Only the popped index can cease to be active. The second index can
remain unchanged or become newly active. Every other predicate value agrees. -/
theorem Valid.updatePair [Decidable (Q u)] [Decidable (P v)] [Decidable (Q v)]
    (h : Valid P (u :: xs)) (different : u ≠ v) (persist : P v → Q v)
    (frame : ∀ i, i ≠ u → i ≠ v → (P i ↔ Q i)) :
    Valid Q (updatePair P Q u v xs) := by
  have hn := List.nodup_cons.mp h.nodup
  refine ⟨?_, ?_⟩
  · unfold ActiveSet.updatePair ActiveSet.updateOne ActiveSet.activate
    apply nodup_prependIf
    · exact nodup_prependIf v (¬ P v ∧ Q v) hn.2
        (fun hv hm => hv.1 ((h.mem_tail v).mp hm).1)
    · intro _ hu
      rcases (mem_prependIf v u (¬ P v ∧ Q v) xs).mp hu with hv | hm
      · exact different hv.1
      · exact hn.1 hm
  · intro i
    rw [ActiveSet.updatePair, ActiveSet.updateOne, ActiveSet.activate,
      mem_prependIf, mem_prependIf, h.mem_tail]
    by_cases hi : i = u
    · subst i
      simp [different]
    · by_cases hj : i = v
      · subst i
        by_cases hp : P v
        · simp [hi, hp, persist hp]
        · simp [hi, hp]
      · simp [hi, hj, frame i hi hj]

section Potential

open scoped BigOperators

/-- The summand of an active-set potential at one index. -/
def contribution (P : ι → Prop) [DecidablePred P] (w : ι → Nat) (i : ι) : Nat :=
  if P i then w i else 0

theorem contribution_congr [DecidablePred P] [DecidablePred Q]
    {w z : ι → Nat} {i : ι} (active : P i ↔ Q i) (weight : w i = z i) :
    contribution P w i = contribution Q z i := by
  simp [contribution, active, weight]

variable [Fintype ι] [DecidablePred P] [DecidablePred Q] {w z : ι → Nat}

/-- Total weight of all active indices. -/
def potential (P : ι → Prop) [DecidablePred P] (w : ι → Nat) : Nat :=
  ∑ i, contribution P w i

/-- A valid worklist computes the potential by summing all its weights. -/
theorem Valid.potential_eq (h : Valid P xs) (w : ι → Nat) :
    potential P w = (xs.map w).sum := by
  classical
  have he : Finset.univ.filter P = xs.toFinset := by
    ext i
    simp [h.mem]
  unfold potential contribution
  rw [← Finset.sum_filter, he, List.sum_toFinset _ h.nodup]

/-- Balance equation for any finite set of affected indices. Only their
old and new contributions appear in the accounting. -/
theorem potential_balance (changed : Finset ι)
    (frame : ∀ i, i ∉ changed → contribution P w i = contribution Q z i) :
    potential Q z + (∑ i ∈ changed, contribution P w i) =
      potential P w + (∑ i ∈ changed, contribution Q z i) := by
  classical
  have old := Finset.sum_sdiff (f := contribution P w) (Finset.subset_univ changed)
  have new := Finset.sum_sdiff (f := contribution Q z) (Finset.subset_univ changed)
  have rest : (∑ i ∈ Finset.univ \ changed, contribution P w i) =
      ∑ i ∈ Finset.univ \ changed, contribution Q z i :=
    Finset.sum_congr rfl (fun i hi => frame i (Finset.mem_sdiff.mp hi).2)
  rw [potential, potential, ← old, ← new, rest]
  ac_rfl

/-- The one-index balance when predicates or weights change locally. -/
theorem potential_balance_one
    (frame : ∀ i, i ≠ u → contribution P w i = contribution Q z i) :
    potential Q z + contribution P w u = potential P w + contribution Q z u := by
  classical
  simpa using potential_balance (P := P) (Q := Q) (w := w) (z := z) {u}
    (fun i hi => frame i (by simpa using hi))

/-- The two-index balance for distinct locally changed indices. -/
theorem potential_balance_pair (different : u ≠ v)
    (frame : ∀ i, i ≠ u → i ≠ v → contribution P w i = contribution Q z i) :
    potential Q z + contribution P w u + contribution P w v =
      potential P w + contribution Q z u + contribution Q z v := by
  classical
  have h := potential_balance (P := P) (Q := Q) (w := w) (z := z) {u, v}
    (fun i hi => frame i (fun eq => hi (by simp [eq])) (fun eq => hi (by simp [eq])))
  simpa only [Finset.sum_pair different, add_assoc] using h

end Potential

end Engine.ActiveSet
