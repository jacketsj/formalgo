import Engine.Grid
import Engine.IndexFold

/-! An index cut on a finite interval. The result is a natural number so
it can be used directly in expressions. Preconditions belong to the
correspondence lemmas. -/

namespace Engine.IndexFold

/-- Choose the least index below `n` satisfying `p`. The fallback is zero. -/
def first (n : Nat) (p : Nat → Prop) [DecidablePred p] : Nat :=
  least n fun k => if p k then k else n

/-- A witness below the bound identifies the cut if every earlier
index fails the predicate. -/
theorem first_eq {n k : Nat} {p : Nat → Prop} [DecidablePred p]
    (h : k < n) (hit : p k) (earliest : ∀ j < n, p j → k ≤ j) : first n p = k := by
  have le := least_le (fun j => if p j then j else n) h
  change (if p (first n p) then first n p else n) ≤ (if p k then k else n) at le
  rw [if_pos hit] at le
  by_cases good : p (first n p)
  · rw [if_pos good] at le
    exact le_antisymm le (earliest _ (lt_of_le_of_lt le h) good)
  · rw [if_neg good] at le
    exact False.elim (Nat.not_le_of_gt h le)

/-- If the predicate fails everywhere, the initial index is retained. -/
theorem first_of_none {n : Nat} {p : Nat → Prop} [DecidablePred p]
    (no : ∀ i < n, ¬ p i) : first n p = 0 := by
  unfold first
  suffices ∀ m ≤ n, least m (fun k => if p k then k else n) = 0 by exact this n le_rfl
  intro m hm
  induction m with
  | zero => rfl
  | succ m ih => rw [least_succ, ih (by omega)]; simp [no m hm, no 0 (by omega)]

end Engine.IndexFold

namespace Engine.Grid

/-- Round up on a bounded grid. An unrepresentable answer returns zero. -/
def bounded (a d cap : Nat) : Nat :=
  IndexFold.first (cap + 1) fun i => a ≤ i * d

theorem bounded_eq {a d cap : Nat} (h : a ≤ cap * d) :
    bounded a d cap = roundUp a d := by
  by_cases hz : d = 0
  · subst d
    have ha : a = 0 := by simpa using h
    subst a
    simp only [roundUp_zero_left]
    exact IndexFold.first_eq (Nat.zero_lt_succ cap) (Nat.zero_le _) (fun i _ _ => Nat.zero_le i)
  · have hp := Nat.pos_of_ne_zero hz
    exact IndexFold.first_eq (Nat.lt_succ_of_le ((roundUp_le_iff hp).2 h))
      (le_roundUp_mul a d hp) (fun _ _ e => (roundUp_le_iff hp).2 e)

theorem bounded_of_gt {a d cap : Nat} (h : cap * d < a) : bounded a d cap = 0 := by
  apply IndexFold.first_of_none
  intro i hi
  exact Nat.not_le_of_gt (lt_of_le_of_lt (Nat.mul_le_mul_right d (Nat.le_of_lt_succ hi)) h)

end Engine.Grid
