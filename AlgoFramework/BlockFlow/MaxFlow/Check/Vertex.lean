import BlockFlow.MaxFlow.Check.EdgeScan

/-!
# Conservation and terminal values

The check uses only natural arithmetic. Conservation is an equality
of two totals. At the sink the incoming total must equal the outgoing
total plus the claimed value. A negative net inflow cannot pass.
-/

namespace BlockFlow.MaxFlow.Check

open Finset

variable (P : Input) (y : Candidate)

/-- The zero-based local condition matches the indexed vertex scan. -/
def LocalOK (a : Stats) (v : Fin P.n) : Prop :=
  v = P.s ∨ v = P.t ∨ a.1.getD v.val 0 = a.2.1.getD v.val 0

-- Sketch: Each failure contributes one and all contributions are
-- nonnegative. Replace equality of numeric indices by vertex equality.
theorem violations_zero (h : Sized P y) (a : Stats) :
    violations (graph P, y) a = 0 ↔ ∀ v, LocalOK P a v := by
  let w (v : Fin P.n) :=
    if v = P.s ∨ v = P.t ∨ a.1.getD v.val 0 = a.2.1.getD v.val 0 then 0 else 1
  have hv : violations (graph P, y) a = ∑ v, w v := by
    simp only [violations, h.2]
    refine fold_sum _ id (fun _ => True) w (by simp) ?_ 0 trivial rfl
    intro b _ v
    simp only [id_eq, vertex, graph, Fin.val_inj, w]
  rw [hv, sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  simp only [mem_univ, true_implies]
  refine forall_congr' fun i => ?_
  by_cases hv : LocalOK P a i
  · exact iff_of_true (if_pos hv) hv
  · exact iff_of_false (by unfold LocalOK at hv; unfold w; rw [if_neg hv]; decide) hv

-- Sketch: Remove the terminal disjuncts at nonterminal vertices and
-- convert equality of natural totals to the integer inflow equation.
theorem violations_iff (h : Sized P y) :
    violations (graph P, y) (scan (graph P, y)) = 0 ↔
      ∀ v, v ≠ P.s → v ≠ P.t → P.G.inflow (fun e => ((decode P y).flow e : ℤ)) v = 0 := by
  rw [violations_zero P y h]
  constructor
  · intro hv v hs ht
    have he := ((hv v).resolve_left hs).resolve_left ht
    rw [scan_inflow P y h v, he, sub_self]
  · intro hv v
    by_cases hs : v = P.s
    · exact Or.inl hs
    by_cases ht : v = P.t
    · exact Or.inr (Or.inl ht)
    have he := hv v hs ht
    rw [scan_inflow P y h v, sub_eq_zero] at he
    exact Or.inr (Or.inr (by exact_mod_cast he))

-- Sketch: Rearrange the equality in the integers, then remove the casts.
theorem sink_iff (h : Sized P y) :
    (scan (graph P, y)).1.getD P.t.val 0 =
      (scan (graph P, y)).2.1.getD P.t.val 0 + y.1 ↔
      P.value (decode P y).flow = ((decode P y).value : ℤ) := by
  rw [Input.value, scan_inflow P y h, sub_eq_iff_eq_add]
  change _ ↔ _ = (y.1 : ℤ) + _
  rw [add_comm (y.1 : ℤ)]
  norm_cast

end BlockFlow.MaxFlow.Check
