import BlockFlow.MaxFlow.Check.Fold
import BlockFlow.MaxFlow.Check.Spec

/-!
# What the edge scan computes

Project the same array loop to four observations. The edge scan
computes vertex inflow and outflow totals, directed cut capacity,
and the number of edges carrying excessive flow.
-/

namespace BlockFlow.MaxFlow.Check

open Finset

variable (P : Input) (y : Candidate)

/-- The two accumulation buffers keep their initial lengths. -/
def Buffers (a : Stats) : Prop := a.1.length = P.n ∧ a.2.1.length = P.n

-- Sketch: Both writes preserve length, including for repeated endpoints.
theorem step_buffers (a : Stats) (ha : Buffers P a) (i : Fin P.m) :
    Buffers P (step (graph P, y) a i.val) := by
  simp only [Buffers, step, bump, List.length_set]
  exact ha

-- Sketch: The public table determines every read in the scan. The
-- candidate length check determines the allocation sizes.
theorem scan_sum (h : Sized P y) (obs : Stats → ℕ) (w : Fin P.m → ℕ)
    (ho : ∀ a, Buffers P a → ∀ e : Fin P.m,
      obs (step (graph P, y) a e.val) = obs a + w e)
    (hz : obs (initial P.n) = 0) :
    obs (scan (graph P, y)) = ∑ e, w e := by
  have hg : (graph P).2.2.2.length = P.m := by simp [graph]
  simp only [scan, hg, h.2]
  exact fold_sum _ obs _ w (step_buffers P y) ho _ (by simp [Buffers, initial]) hz

-- Sketch: Only edges whose head is v increase the incoming total.
theorem scan_in (h : Sized P y) (v : Fin P.n) :
    (scan (graph P, y)).1.getD v.val 0 =
      ∑ e, if P.G.head e = v then (decode P y).flow e else 0 := by
  refine scan_sum P y h (fun a => a.1.getD v.val 0) _ ?_ ?_
  · intro a ha e
    have hv : v.val < a.1.length := ha.1.symm ▸ v.isLt
    simp only [step, graph, read_ofFn, read_bump _ _ _ _ hv, Fin.val_inj, decode]
  · simp [initial, List.getD_eq_getElem?_getD, v.isLt]

-- Sketch: Use the other array and the tail endpoint. A loop increments both.
theorem scan_out (h : Sized P y) (v : Fin P.n) :
    (scan (graph P, y)).2.1.getD v.val 0 =
      ∑ e, if P.G.tail e = v then (decode P y).flow e else 0 := by
  refine scan_sum P y h (fun a => a.2.1.getD v.val 0) _ ?_ ?_
  · intro a ha e
    have hv : v.val < a.2.1.length := ha.2.symm ▸ v.isLt
    simp only [step, graph, read_ofFn, read_bump _ _ _ _ hv, Fin.val_inj, decode]
  · simp [initial, List.getD_eq_getElem?_getD, v.isLt]

-- Sketch: Subtract the two nonnegative totals only in the proof.
theorem scan_inflow (h : Sized P y) (v : Fin P.n) :
    P.G.inflow (fun e => ((decode P y).flow e : ℤ)) v =
      ((scan (graph P, y)).1.getD v.val 0 : ℤ) -
        (scan (graph P, y)).2.1.getD v.val 0 := by
  rw [scan_in P y h, scan_out P y h, Digraph.inflow, sum_sub_distrib]
  push_cast
  rfl

-- Sketch: Only a nonzero tail mark with a zero head mark contributes.
theorem scan_cut (h : Sized P y) :
    (scan (graph P, y)).2.2.1 = P.cutCapacity (decode P y).cut := by
  refine scan_sum P y h (fun a => a.2.2.1)
    (fun e => if P.G.tail e ∈ (decode P y).cut ∧ P.G.head e ∉ (decode P y).cut
      then P.cap e else 0) ?_ rfl
  intro a _ e
  simp only [step, graph, read_ofFn, mem_side, not_ne_iff]

-- Sketch: The count is a sum of natural indicators, so it vanishes
-- exactly when every capacity test succeeds.
theorem scan_caps (h : Sized P y) :
    (scan (graph P, y)).2.2.2 = 0 ↔ ∀ e, (decode P y).flow e ≤ P.cap e := by
  have hsum := scan_sum P y h (fun a => a.2.2.2)
    (fun e => if (decode P y).flow e ≤ P.cap e then 0 else 1)
    (by intros; simp only [step, graph, read_ofFn, decode]; rfl) rfl
  rw [hsum, sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  simp

end BlockFlow.MaxFlow.Check
