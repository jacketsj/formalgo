import BlockFlow.Impl.Hierarchy.Input

/-!
# Actual refinement-layout work

A grouping step processes one integer pair-key record per vertex.
The charged comparison plan traverses lists in logarithmically
many levels. Its output has exactly n members and at most n rows.
Dense inverse indexing and the final family concatenation make
linear passes over these records. Thus one prefix's layout costs
its number of retained levels times a near-linear vertex charge.
-/

namespace BlockFlow.Impl.Hierarchy

open Engine BlockFlow.Approx.Level

variable {n : ℕ}

/-- One grouping and dense-index charge per refinement layer. -/
def layerBudget (n : ℕ) : ℕ := 64 * (Nat.clog 2 n + 1) * (n + 1)

-- Sketch: The supplied list contains exactly one record per vertex.
-- Merge sorting and grouping use the corresponding charged plans.
-- Projecting the actual run list and generating records are linear.
theorem rowPlan_cost_le (key : Fin n → ℕ) :
    (rowPlan key).cost ≤
      Method.sortLocalBudget n + n * Nat.clog 2 n + 8 * n + 3 := by
  have h := groupPlan_cost (keyRecords key)
  have hlen : (keyedGroups key).value.length ≤ n := by
    simpa only [rowPlan, Charged.thenDo_value, Charged.pay_value, List.length_map] using rowPlan_length key
  have h' : (groupPlan (keyRecords key)).cost ≤ Method.sortLocalBudget n +
      n * Nat.clog 2 n + 4 * n + 1 := by
    simpa only [keyRecords, List.length_map, List.length_finRange] using h
  unfold rowPlan keyedGroups
  simp only [Charged.thenDo_cost, Charged.pay_cost]
  unfold keyedGroups at hlen
  omega

-- Sketch: Add the row generation/sort charge, dense transpose, and
-- rank vector construction. Each row head charges at most one vertex.
theorem layerPlan_cost_le (key : Fin n → ℕ) :
    (layerPlan key).cost ≤ layerBudget n := by
  have h := rowPlan_cost_le key
  have hrow := rowPlan_length key
  let J := Nat.clog 2 n + 1
  have hJ : 1 ≤ J := by dsimp [J]; omega
  have hn : n ≤ J * n := by simpa using Nat.mul_le_mul_right n hJ
  have hnlog : n * Nat.clog 2 n ≤ J * n := calc
    _ ≤ n * J := Nat.mul_le_mul_left _ (by dsimp [J]; omega)
    _ = _ := by ring
  unfold layerPlan groupedPartitionPlan
  simp only [Charged.thenDo_cost, Charged.pay_cost]
  change (rowPlan key).cost + (16 * n + 4 * (rowPlan key).value.length + 8) ≤ _
  unfold Method.sortLocalBudget at h
  unfold layerBudget
  change _ ≤ 64 * J * (n + 1)
  rw [show 64 * J * (n + 1) = 64 * (J * n) + 64 * J by ring]
  have he : 12 * n * (Nat.clog 2 n + 1) = 12 * (J * n) := by dsimp [J]; ring
  rw [he] at h
  omega

variable (s : PrefixData n)

-- Sketch: The empty rank vector is one finite fill. Every additional
-- suffix layer incurs one grouping/dense-index charge and one cons.
theorem suffixPlan_cost_le (k : ℕ) :
    (suffixPlan s k).cost ≤ 2 * n + 1 + k * (layerBudget n + 3) := by
  induction k with
  | zero => simp [suffixPlan]
  | succ k ih =>
    unfold suffixPlan
    simp only [Charged.thenDo_cost, Charged.pay_cost]
    have h := layerPlan_cost_le
      (pairKey (Method.readVector (s.frame (s.length - (k + 1)))) (suffixPlan s k).value.ranks)
    rw [show (k + 1) * (layerBudget n + 3) = k * (layerBudget n + 3) + (layerBudget n + 3) by ring]
    omega

-- Sketch: The complete layout makes exactly s.length groupings
-- and one final selection of the retained layer list.
theorem refinementDataPlan_cost_le :
    (refinementDataPlan s).cost ≤ 2 * n + 2 + s.length * (layerBudget n + 3) := by
  have h := suffixPlan_cost_le s s.length
  unfold refinementDataPlan refinementPlan
  simp only [Charged.thenDo_cost, Charged.pay_cost]
  omega

namespace RefinementData

variable {s} (x : RefinementData s)

-- Sketch: Each layer has the original vertex permutation, so its
-- member records sum to n. Concatenating layers adds their sizes.
theorem rows_total : (x.rows.map List.length).sum = s.length * n := by
  have hsum (ds : List (LayerData n)) :
      (((ds.flatMap fun d => d.partition.rows).map List.length).sum) = ds.length * n := by
    induction ds with
    | nil => simp
    | cons d ds ih =>
      have h : (d.partition.rows.map List.length).sum = n := by
        simpa [List.length_flatten] using d.partition.perm.length_eq
      simp only [List.flatMap_cons, List.map_append, List.sum_append, h, ih, List.length_cons]
      ring
  exact (hsum x.layers).trans (by rw [x.length])

-- Sketch: Each partition has at most n nonempty rows. Sum this
-- over the retained list of layers.
theorem rows_length_le : x.rows.length ≤ s.length * n := by
  unfold rows
  rw [List.length_flatMap]
  calc
    _ ≤ (x.layers.map fun _ => n).sum := by
      apply List.sum_le_sum
      intro d hd
      exact d.partition.length_le
    _ = _ := by simp [List.map_const', List.sum_replicate, x.length]

/-- Layout assembly work after the grouping plans: concatenate row
heads, make one indexed table, and invert sparse memberships.
The final family uses the same allowance with the inverse omitted. -/
def assemblyBill : ℕ :=
  8 * x.rows.length + 8 * (x.rows.map List.length).sum + 4 * n + 4 * s.length + 8

-- Sketch: All row and membership visits are bounded by n times
-- the number of committed levels. Even empty graphs retain the
-- level headers and the fixed allocation overhead.
theorem assemblyBill_le :
    x.assemblyBill ≤ 24 * (s.length + 1) * (n + 1) := by
  unfold assemblyBill
  rw [x.rows_total]
  have h := x.rows_length_le
  rw [show 24 * (s.length + 1) * (n + 1) =
    24 * (s.length * n) + 24 * s.length + 24 * n + 24 by ring]
  omega

end RefinementData

/-- Complete deterministic layout allowance at one prefix. -/
def layoutBill : ℕ :=
  let d := refinementDataPlan s
  d.cost + d.value.assemblyBill

-- Sketch: Add the charged backward sorting/grouping plans and
-- all final row and transpose visits. Substitute the public vertex
-- logarithm into the grouping coefficient.
theorem layoutBill_le (B : ℕ) (hn : n ≤ B) :
    layoutBill s ≤ 96 * logCount B * (s.length + 1) * (n + 1) := by
  let J := logCount B
  have hJ : 1 ≤ J := logCount_pos B
  have hlog : Nat.clog 2 n + 1 ≤ J :=
    Nat.succ_le_succ (Nat.clog_mono_right _ (by omega))
  have hLayer : layerBudget n ≤ 64 * J * (n + 1) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hlog)
  have hp := refinementDataPlan_cost_le s
  have ha := (refinementDataPlan s).value.assemblyBill_le
  unfold layoutBill
  calc
    _ ≤ 2 * n + 2 + s.length * (layerBudget n + 3) +
        24 * (s.length + 1) * (n + 1) := Nat.add_le_add hp ha
    _ ≤ 2 * n + 2 + s.length * (64 * J * (n + 1) + 3) +
        24 * (s.length + 1) * (n + 1) := by gcongr
    _ ≤ _ := by
      have hA : n + 1 ≤ J * (n + 1) := by simpa using Nat.mul_le_mul_right (n + 1) hJ
      have hB : (s.length + 1) * (n + 1) ≤ J * ((s.length + 1) * (n + 1)) := by
        simpa using Nat.mul_le_mul_right ((s.length + 1) * (n + 1)) hJ
      have hC : s.length ≤ (s.length + 1) * (n + 1) := by
        exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (by omega))
      change _ ≤ 96 * J * (s.length + 1) * (n + 1)
      ring_nf at *
      nlinarith

end BlockFlow.Impl.Hierarchy
