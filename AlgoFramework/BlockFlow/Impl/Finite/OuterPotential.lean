import BlockFlow.Impl.Finite.OuterBoundary
import BlockFlow.Gen.CutOverlap

/-! Sparse fixed-grid potential aggregation. A cut coefficient is
rounded once; each listed vertex receives exactly that signed
integer, so all subsequent summation is exact. Overlap bounds the
error even when many distinct cuts are present. -/

namespace BlockFlow.Impl.Finite.Outer

open Engine Engine.FixedGrid Engine.Library BlockFlow.Impl BlockFlow.Gen Finset

/-- Exact signed integer accumulation on the supplied list. -/
def sumSignedPlan {A : Type} (q : A → Parts) : List A → Charged Parts
  | [] => Charged.free (0,0)
  | a::as => (sumSignedPlan q as).thenDo fun z => Charged.pay 5 (FixedGrid.add (q a) z)

/-- Decode the exact integer sum, with no accumulation rounding. -/
-- Sketch: The signed addition preserves scaled value.
theorem sumSignedPlan_value {A : Type} (q : A → Parts) (S : ℕ) (as : List A) :
    value S (sumSignedPlan q as).value = (as.map fun a => value S (q a)).sum := by
  induction as with
  | nil => simp [sumSignedPlan,Charged.free,value,raw]
  | cons a as ih => simp [sumSignedPlan,value_add,ih]

/-- Each listed summand incurs one indexed read and a bounded
number of signed addition operations. -/
-- Sketch: Sum the per-cell charges.
theorem sumSignedPlan_cost {A : Type} (q : A → Parts) (as : List A) :
    (sumSignedPlan q as).cost = 5*as.length := by
  induction as with
  | nil => rfl
  | cons a as ih => simp [sumSignedPlan,ih,Nat.mul_succ]

/-- Transpose the sparse cut membership lists and sum the actual
coefficient entries at each split vertex. -/
def potentialPlan {n L : ℕ} (rows : Fin L → List (Fin n)) (q : Fin L → Parts) :
    Charged (Vector Parts n) :=
  (Buckets.transposePlan rows).thenDo fun rs =>
    tabulatePlan (fun u => sumSignedPlan q (Buckets.row rs u))

/-- Each split potential is the exact sum of rounded coefficients
for all containing cuts, independent of their list ordering. -/
-- Sketch: The transposed list enumerates containing cut indices
-- exactly once, and the signed sum on that list is exact.
theorem potentialPlan_value {n : ℕ} (cuts : List (Finset (Fin n)))
    (rows : Fin cuts.length → List (Fin n))
    (hc : ∀ k, (rows k).toFinset=cuts.get k)
    (q : Fin cuts.length → Parts) (S : ℕ) (u : Fin n) :
    value S (potentialPlan rows q).value[u.val] =
      ∑ k ∈ univ.filter (fun k => u ∈ cuts.get k), value S (q k) := by
  simp only [potentialPlan,Charged.thenDo_value,Buckets.transposePlan_value,
    tabulatePlan_value,Vector.getElem_ofFn,sumSignedPlan_value,Buckets.row_transpose]
  rw [l3a_list_sum_toFinset _ ((List.nodup_finRange _).filter _) ]
  congr 1
  ext k
  simp only [List.mem_toFinset,List.mem_filter,List.mem_finRange,true_and,decide_eq_true_eq,
    mem_filter,mem_univ]
  rw [←hc k,List.mem_toFinset]

/-- The sparse transpose and sum visit each supplied cut entry
at most twice in addition to the index ranges. -/
-- Sketch: Transposition cannot increase total member count.
theorem potentialPlan_cost {n L : ℕ} (rows : Fin L → List (Fin n)) (q : Fin L → Parts) :
    (potentialPlan rows q).cost ≤ 5*n+3*L+11*(∑ k, (rows k).length)+2 := by
  simp only [potentialPlan,Charged.thenDo_cost,Buckets.transposePlan_value,
    tabulatePlan_cost,sumSignedPlan_cost,←Finset.mul_sum]
  have ht := Buckets.transposePlan_cost rows
  have hs := Buckets.size_transpose_le rows
  change (∑ k, (Buckets.row (Buckets.transpose rows) k).length) ≤ _ at hs
  omega

/-- Overlap bounds the total potential error by the local number
of rounded coefficients, each with one unit of grid error. -/
-- Sketch: Apply the finite sum triangle bound to the containing
-- cut positions and then the per-vertex overlap guarantee.
theorem potentialPlan_error {n D : ℕ} (cuts : List (Finset (Fin n)))
    (rows : Fin cuts.length → List (Fin n)) (hc : ∀ k, (rows k).toFinset=cuts.get k)
    (ho : CutCoords.Overlap cuts D) (q : Fin cuts.length → Parts)
    (a : Fin cuts.length → ℝ) (S : ℕ)
    (he : ∀ k, |a k-value S (q k)| ≤ 1/(S:ℝ)) (u : Fin n) :
    |(∑ k, if u ∈ cuts.get k then a k else 0) -
        value S (potentialPlan rows q).value[u.val]| ≤ (D:ℝ)/S := by
  rw [potentialPlan_value cuts rows hc q S u, ←Finset.sum_filter, ←Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ k ∈ univ.filter (fun k => u ∈ cuts.get k), |a k-value S (q k)| :=
      Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ _k ∈ univ.filter (fun k => u ∈ cuts.get k), 1/(S:ℝ) :=
      Finset.sum_le_sum fun k _ => he k
    _ ≤ (D:ℝ)/S := by
      rw [Finset.sum_const,nsmul_eq_mul]
      have h : ((univ.filter (fun k => u ∈ cuts.get k)).card : ℝ) ≤ D := by exact_mod_cast ho u
      simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_right h (show 0 ≤ 1/(S:ℝ) by positivity)

end BlockFlow.Impl.Finite.Outer
