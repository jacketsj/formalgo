import BlockFlow.Impl.Fair.TraceSweep
import BlockFlow.Impl.RationalOrder
import Engine.RationalPrefixItems

/-!
# Physical inputs to the sparse fair-cut sweep

Positions in the sorted list address both the original key table
and the lifted error column. Adjacent-key tests implement the
source boundary query, including the last group.
-/

namespace BlockFlow.Impl.Fair.SweepWords

open Engine Engine.RationalWords Engine.FixedGrid BlockFlow.Spec BlockFlow.Gen
open BlockFlow.Impl.Finite.RationalService (width_fits)

variable {n w D : ℕ} (p err : Fin n → ℚ)

def errors (D : ℕ) : GridLift.Input :=
  (List.ofFn (fun i => encode (err i)),D)

def column (D : ℕ) := GridLift.column (errors err D)

def records (w D : ℕ) (xs : List (Fin n)) :=
  PrefixScan.items ((RationalOrder.table p w,xs.map Fin.val),column err D)

def marks (b : Vector Bool n) : List Nat := b.toList.map (fun f => if f then 1 else 0)

theorem marks_set (b : Vector Bool n) (i : Fin n) :
    marks (b.set i.val true) = (marks b).set i.val 1 := by
  simp [marks,Vector.toList_set,List.map_set]

theorem lifted (he : ∀ i, Denom D (err i)) (i : Fin n) :
    raw ((column err D).getD i.val (0,0)) = (D : ℝ) * (err i : ℝ) := by
  simp [column,GridLift.column,errors,List.getD,i.isLt,GridLift.raw_lift (he i)]

-- Sketch: Distinct keys have the same strict order as the
-- rational potentials. The final entry always ends its group.
theorem gap (hp : ∀ i, RatWidth w (p i)) (j : Fin n) (xs : List (Fin n)) :
    ∃ b : Bool, evalRat (endGroupM p j xs) = some b ∧
      PrefixScan.gap (RationalOrder.table p w) j.val (xs.map Fin.val) =
        if b then 1 else 0 := by
  cases xs with
  | nil => exact ⟨true,rfl,rfl⟩
  | cons k xs =>
    refine ⟨!(decide (p k ≤ p j)),rfl,?_⟩
    rw [List.map_cons,PrefixScan.gap,RationalOrder.table_key p w k,
      RationalOrder.table_key p w j]
    simp [Rank.key_order (width_fits (hp k)) (width_fits (hp j))
      (encode_den_pos _) (encode_den_pos _), le_encode, -not_le, ite_not]

end BlockFlow.Impl.Fair.SweepWords
