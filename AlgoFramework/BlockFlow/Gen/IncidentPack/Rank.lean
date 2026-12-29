import BlockFlow.Gen.IncidentPack
import Engine.Library.RowMarks

/-!
# Local ranks using reusable vertex scratch

Only the vertices of the current parent are touched. Unused rank
entries may retain values from earlier parents: the membership bit
guards every valid rank read. The marks are cleared by scanning the
same vertex list after all local endpoint data has been gathered.
-/

namespace BlockFlow.Gen.IncidentPack

open Finset Engine

variable {n : ℕ}

/-- Assign consecutive ranks, writing directly into an existing table. -/
def paintRanks (a : Vector ℕ n) : ℕ → List (Fin n) → Vector ℕ n
  | _, [] => a
  | j, v :: vs => paintRanks (a.set v.val j) (j + 1) vs

-- Sketch: A vertex absent from the supplied list is never written.
theorem paintRanks_absent (a : Vector ℕ n) (j : ℕ) (vs : List (Fin n))
    (v : Fin n) (hv : v ∉ vs) : (paintRanks a j vs)[v.val] = a[v.val] := by
  induction vs generalizing a j with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.mem_cons, not_or] at hv
    rw [paintRanks, ih _ _ hv.2, Vector.getElem_set]
    simp [show w.val ≠ v.val from fun h => hv.1 (Fin.ext h.symm)]

-- Sketch: By duplicate-freeness a written rank survives all later
-- updates. Induct on the list and its selected position.
theorem paintRanks_get (a : Vector ℕ n) (j : ℕ) (vs : List (Fin n))
    (hn : vs.Nodup) (i : Fin vs.length) :
    (paintRanks a j vs)[(vs.get i).val] = j + i.val := by
  induction vs generalizing a j with
  | nil => exact Fin.elim0 i
  | cons v vs ih =>
    have hn' := List.nodup_cons.mp hn
    refine Fin.cases ?_ (fun t => ?_) i
    · change (paintRanks (a.set v.val j) (j + 1) vs)[v.val] = j + 0
      rw [paintRanks_absent _ _ _ _ hn'.1, Nat.add_zero]
      simp
    · change (paintRanks (a.set v.val j) (j + 1) vs)[(vs.get t).val] = j + (t.val + 1)
      rw [ih _ _ hn'.2 t]
      omega

/-- The prepared membership and rank table borrow the original
scratch. Both scans visit the current vertex list once. -/
structure RankedParent (vs : List (Fin n)) where
  marks : Vector Bool n
  ranks : Vector ℕ n
  marked : ∀ v : Fin n, marks[v.val] = decide (v ∈ vs)
  ranked : ∀ i : Fin vs.length, ranks[(vs.get i).val] = i.val

/-- Reuse an arbitrary rank table and the all-clear membership scratch. -/
def RankedParent.prepare (vs : List (Fin n)) (hn : vs.Nodup)
    (marks : Vector Bool n) (clear : ∀ v : Fin n, marks[v.val] = false)
    (ranks : Vector ℕ n) : RankedParent vs where
  marks := RowMarks.paint true vs marks
  ranks := paintRanks ranks 0 vs
  marked := by
    intro v
    rw [RowMarks.get_paint, clear v]
    split_ifs <;> simp_all
  ranked := fun i => by simpa using paintRanks_get ranks 0 vs hn i

namespace RankedParent

variable {vs : List (Fin n)} (r : RankedParent vs)

-- Sketch: Every marked vertex has a list position, and its stored
-- rank is exactly that position.
theorem rank_lt (v : Fin n) (hv : r.marks[v.val] = true) :
    r.ranks[v.val] < vs.length := by
  rw [r.marked] at hv
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp (of_decide_eq_true hv)
  rw [r.ranked]
  exact i.isLt

-- Sketch: Clearing exactly the prepared vertices restores the input
-- all-clear scratch vector without scanning the full domain.
theorem clear (v : Fin n) : (RowMarks.paint false vs r.marks)[v.val] = false := by
  rw [RowMarks.get_paint, r.marked]
  split_ifs <;> simp_all

end RankedParent
end BlockFlow.Gen.IncidentPack
