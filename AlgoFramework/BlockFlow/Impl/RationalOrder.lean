import BlockFlow.Spec.RationalSort
import BlockFlow.Impl.Finite.RationalService
import Engine.RationalRankSort

/-!
# Exact correspondence of opaque rational and physical radix order

Use the sorted source index list itself, including its order within
tied groups, to describe the integer output of the machine.
-/

namespace BlockFlow.Impl.RationalOrder

open BlockFlow.Spec Engine Engine.RationalWords Engine.Library BlockFlow.Gen
open BlockFlow.Impl.Finite.RationalService (width_fits)

variable {n w : ℕ} (p : Fin n → ℚ)

def input (w : ℕ) : Rank.Sort.Input :=
  (List.ofFn (fun i => encode (p i)), 2 ^ w)

def table (w : ℕ) := Rank.Sort.table (input p w)

theorem table_length (w : ℕ) : Rank.Sort.len (table p w) = n := by
  simp [Rank.Sort.len, table, Rank.Sort.table, input]

theorem table_key (w : ℕ) (i : Fin n) :
    Rank.Sort.value (table p w) i.val = Rank.key (2 ^ w) (encode (p i)) := by
  simp [Rank.Sort.value,table,Rank.Sort.table,input,List.getD,i.isLt]

-- Sketch: Compare each cross product via its bounded key. The stable
-- ordering theorem applies on the original enumeration, so equal
-- potentials occur in precisely the same positions.
theorem exact_order (hp : ∀ i, RatWidth w (p i)) :
    ∃ ys, evalRat (sortByM p (List.finRange n)) = some ys ∧
      Rank.Sort.output (input p w) = ys.map Fin.val := by
  obtain ⟨ys,hy,hs⟩ := sortByM_rat (f := p) (g := fun i => (p i : ℝ))
    (fun _ => rfl) (List.finRange n)
  refine ⟨ys,hy,?_⟩
  rw [hs,evalExact_interpretId,sortByM]
  refine Radix.order_eq_sort Rank.Sort.len Rank.Sort.bound Rank.Sort.value (table p w)
    (table_length p w) ?_ _ evalOp ?_
  · intro i hi
    rw [table_length] at hi
    rw [table_key p w ⟨i,hi⟩]
    exact Rank.key_le _ _
  · intro i j
    rw [table_key p w i,table_key p w j]
    change decide ((p i : ℝ) ≤ (p j : ℝ)) = _
    apply decide_eq_decide.mpr
    rw [Rank.key_order (width_fits (hp i)) (width_fits (hp j))
      (encode_den_pos _) (encode_den_pos _),le_encode,decide_eq_true_eq]
    exact_mod_cast Iff.rfl

end BlockFlow.Impl.RationalOrder
