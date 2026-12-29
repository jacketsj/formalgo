import BlockFlow.MaxFlow.Check.Scan
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.FinRange

/-!
# Summing indexed observations

A state observation that increases by a known summand at each
index yields a finite sum after the bounded range fold. The
invariant allows the accumulation law to depend on buffer sizes.
-/

namespace BlockFlow.MaxFlow.Check

variable {n : ℕ} {A : Type}

-- Sketch: Both enumerations contain the same index at each position.
theorem range_eq (n : ℕ) : List.range n = (List.finRange n).map Fin.val := by
  apply List.ext_getElem
  · simp
  · intro i h h'
    simp

-- Sketch: Sum the local increments. The size invariant is propagated
-- before the induction hypothesis is applied to the next state.
private theorem fold_sum_aux (f : A → ℕ → A) (obs : A → ℕ) (inv : A → Prop)
    (w : Fin n → ℕ) (hs : ∀ a, inv a → ∀ i : Fin n, inv (f a i.val))
    (ho : ∀ a, inv a → ∀ i : Fin n, obs (f a i.val) = obs a + w i)
    (l : List (Fin n)) (a : A) (ha : inv a) :
    obs ((l.map Fin.val).foldl f a) = obs a + (l.map w).sum := by
  induction l generalizing a with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, List.foldl_cons, ih _ (hs a ha i), ho a ha i,
      List.map_cons, List.sum_cons, Nat.add_assoc]

-- Sketch: Convert the loop indices to bounded indices and use that
-- the full enumeration has no repeated positions.
theorem fold_sum (f : A → ℕ → A) (obs : A → ℕ) (inv : A → Prop)
    (w : Fin n → ℕ) (hs : ∀ a, inv a → ∀ i : Fin n, inv (f a i.val))
    (ho : ∀ a, inv a → ∀ i : Fin n, obs (f a i.val) = obs a + w i)
    (a : A) (ha : inv a) (hz : obs a = 0) :
    obs ((List.range n).foldl f a) = ∑ i, w i := by
  rw [range_eq, fold_sum_aux f obs inv w hs ho _ a ha, hz,
    Nat.zero_add, ← List.sum_toFinset _ (List.nodup_finRange n)]
  simp

-- Sketch: A write changes the observed position exactly when the
-- indices agree. Only the read position needs an in-bounds proof.
theorem read_bump (a : List ℕ) (u f v : ℕ) (h : v < a.length) :
    (bump a u f).getD v 0 = a.getD v 0 + if u = v then f else 0 := by
  simp only [bump, List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases he : u = v
  · subst u; simp [h]
  · simp [he]

end BlockFlow.MaxFlow.Check
