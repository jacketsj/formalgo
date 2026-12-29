import Mathlib.Order.Fin.Basic
import Engine.Library.GroupRuns.Sort

/-!
# Adjacent runs of a sorted table

Folding from the right permits both accumulating a row and creating
a new row by a single cons. Expansion recovers all records in order.
-/

namespace Engine.Library.GroupRuns

variable {u : Nat} {α : Type}

/-- Insert before a suffix that is already grouped. -/
def push (p : Fin u × α) : List (Fin u × List α) → List (Fin u × List α)
  | [] => [(p.1, [p.2])]
  | r :: rs =>
    if p.1 = r.1 then (r.1, p.2 :: r.2) :: rs else (p.1, [p.2]) :: r :: rs

def runs (xs : List (Fin u × α)) := xs.foldr push []

def expand (r : Fin u × List α) := r.2.map (fun a => (r.1, a))

-- Sketch: Both branches restore exactly the supplied head.
theorem expand_push (p : Fin u × α) (rs : List (Fin u × List α)) :
    (push p rs).flatMap expand = p :: rs.flatMap expand := by
  cases rs with
  | nil => simp [push, expand]
  | cons r rs =>
    by_cases h : p.1 = r.1
    · simp [push, expand, ← h]
    · simp [push, expand, h]

-- Sketch: Iterate the head identity.
theorem expand_runs (xs : List (Fin u × α)) :
    (runs xs).flatMap expand = xs := by
  induction xs with
  | nil => rfl
  | cons p xs ih => rw [show runs (p :: xs) = push p (runs xs) by rfl, expand_push, ih]

-- Sketch: New heads always contain the incoming record.
theorem runs_nonempty (xs : List (Fin u × α)) :
    ∀ r ∈ runs xs, r.2 ≠ [] := by
  induction xs with
  | nil => simp [runs]
  | cons p xs ih =>
    change ∀ r ∈ push p (runs xs), r.2 ≠ []
    cases h : runs xs with
    | nil => simp [push]
    | cons r rs =>
      rw [h] at ih
      by_cases he : p.1 = r.1 <;> simp [push, he] at ih ⊢ <;> tauto

-- Sketch: Any row in the suffix supplies a record with its key.
theorem runs_lower {p : Fin u × α} {xs : List (Fin u × α)}
    (h : ∀ x ∈ xs, p.1 ≤ x.1) (r) (hr : r ∈ runs xs) : p.1 ≤ r.1 := by
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ (runs_nonempty xs r hr)
  apply h (r.1,a)
  rw [← expand_runs xs]
  exact List.mem_flatMap.mpr ⟨r, hr, List.mem_map.mpr ⟨a, ha, rfl⟩⟩

-- Sketch: Merge equal keys at the boundary. A fresh head key must
-- strictly precede the next key and hence every remaining key.
theorem runs_strict {xs : List (Fin u × α)} (h : xs.Pairwise (fun a b => a.1 ≤ b.1)) :
    (runs xs).Pairwise (fun a b => a.1 < b.1) := by
  induction xs with
  | nil => exact .nil
  | cons p xs ih =>
    obtain ⟨hp, hs⟩ := List.pairwise_cons.mp h
    specialize ih hs
    change (push p (runs xs)).Pairwise _
    cases he : runs xs with
    | nil => simp [push]
    | cons r rs =>
      rw [he] at ih
      simp only [push]
      by_cases hm : p.1 = r.1
      · rw [if_pos hm]
        exact List.pairwise_cons.mpr (List.pairwise_cons.mp ih)
      · rw [if_neg hm]
        have hlt := lt_of_le_of_ne (runs_lower (p := p) hp r (by simp [he])) hm
        refine List.pairwise_cons.mpr ⟨?_, ih⟩
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact hlt
        · exact lt_trans hlt ((List.pairwise_cons.mp ih).1 q hq)

end Engine.Library.GroupRuns
