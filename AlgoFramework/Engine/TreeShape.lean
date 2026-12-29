import Engine.Iterate
import Engine.Tabulate
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Ring.Nat
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Minimal complete binary tree dimensions

Start with one leaf. Double until the capacity covers the requested
length, using a shared depth bound for all rows. The saturation limit
is redundant on every reachable state.
-/

namespace Engine.TreeShape

abbrev Shape := Nat × Nat

def step (m : Nat) (s : Shape) : Shape :=
  if s.2 < m then (s.1 + 1, min (2 * s.2) (2 * m)) else s

def shape (H m : Nat) : Shape := (step m)^[H] (0, 1)

theorem shape_eq (H m : Nat) :
    shape H m = (min H (Nat.clog 2 m), 2 ^ min H (Nat.clog 2 m)) := by
  induction H with
  | zero => simp [shape]
  | succ H ih =>
    rw [show shape (H + 1) m = step m (shape H m) from
      Function.iterate_succ_apply' _ _ _, ih, step]
    by_cases h : Nat.clog 2 m ≤ H
    · rw [Nat.min_eq_right h, Nat.min_eq_right (by omega : Nat.clog 2 m ≤ H + 1),
        if_neg (Nat.not_lt.mpr (Nat.le_pow_clog (by decide) m))]
    · have hm : 2 ^ H < m :=
        Nat.lt_of_not_ge fun he => h (Nat.clog_le_of_le_pow he)
      rw [Nat.min_eq_left (by omega : H ≤ Nat.clog 2 m),
        Nat.min_eq_left (by omega : H + 1 ≤ Nat.clog 2 m), if_pos hm,
        Nat.min_eq_left (by omega : 2 * 2 ^ H ≤ 2 * m), pow_succ, Nat.mul_comm]

abbrev Input := Nat × List Nat

def entry (x : Input) (i : Nat) : Shape := shape x.1 (x.2.getD i 0)

def table (x : Input) := (List.range x.2.length).map (entry x)

theorem table_eq (x : Input) : table x = x.2.map (shape x.1) := by
  apply List.ext_getElem
  · simp [table]
  · intro i hi _
    have h : i < x.2.length := by simpa [table] using hi
    simp [table, entry, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

def entryPlan : Algorithm (fun z : Input × Nat => entry z.1 z.2) :=
  (Algorithm.iterateWith step).prepare (fun z : Input × Nat =>
    (z.1.1, z.1.2.getD z.2 0, 0, 1))

def plan : Algorithm table :=
  Algorithm.tabulate (fun x : Input => x.2.length) entry entryPlan

theorem cost (x : Input) : plan.cost x =
    x.2.length * (1 + (2 * x.1 + 4) + 5) + x.2.length + 5 := by
  change ((List.range x.2.length).map (fun _ => 1 + (2 * x.1 + 4) + 5)).sum +
    x.2.length + 5 = _
  rw [List.map_const', List.sum_replicate, List.length_range, nsmul_eq_mul]
  rfl

end Engine.TreeShape
