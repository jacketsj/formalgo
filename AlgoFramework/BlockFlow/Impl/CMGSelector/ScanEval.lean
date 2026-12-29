import BlockFlow.Impl.CMGSelector.Scan
import BlockFlow.Spec.Eval
import BlockFlow.Approx.CMGSparseSplitChoice

/-!
# Exact evaluation of the opaque RST scans

After linking the arithmetic service, each scan has its elementary
weighted-sum and filtering interpretation. The output lists are interpreted
as finite sets only for the proof. Their construction uses cons at the
selected vertices.
-/

namespace BlockFlow.Impl.CMGSelector

open Engine BlockFlow.Spec BlockFlow.Approx Finset

variable {n : ℕ} (d p : Fin n → ℝ)

/-- Mathematical oriented centered coordinate. -/
def oriented (p : Fin n → ℝ) (μ : ℝ) (reflect : Bool) (v : Fin n) : ℝ :=
  if reflect then -(p v - μ) else p v - μ

-- Sketch: The exact requests perform two additions and a multiplication.
theorem momentStep_eval (acc : ℝ × ℝ) (v : Fin n) :
    evalExact (momentStep d p acc v) = (acc.1 + d v, acc.2 + d v * p v) := rfl

-- Sketch: Induct on the list. The two accumulated sums add independently.
theorem momentFold_eval (xs : List (Fin n)) (acc : ℝ × ℝ) :
    evalExact (xs.foldlM (momentStep d p) acc) =
      (acc.1 + (xs.map d).sum, acc.2 + (xs.map (fun v => d v * p v)).sum) := by
  induction xs generalizing acc with
  | nil => simp
  | cons v xs ih =>
    rw [List.foldlM_cons, evalExact_bind, momentStep_eval, ih]
    simp [add_assoc]

-- Sketch: The total adds the weighted square. The negative energy adds
-- the same term exactly when the nonnegative comparison is false.
theorem energyStep_eval (μ : ℝ) (acc : ℝ × ℝ) (v : Fin n) :
    evalExact (energyStep d p μ 0 acc v) =
      (acc.1 + d v * (p v - μ) ^ 2,
        acc.2 + if p v - μ < 0 then d v * (p v - μ) ^ 2 else 0) := by
  simp only [energyStep, evalExact_bind, evalExact_ask, evalOp, pow_two]
  by_cases h : 0 ≤ p v - μ
  · simp [h, not_lt_of_ge h]
  · simp [h, lt_of_not_ge h]
    rfl

-- Sketch: Apply the exact one-step interpretation, then add its two
-- contributions to the inductive sums.
theorem energyFold_eval (μ : ℝ) (xs : List (Fin n)) (acc : ℝ × ℝ) :
    evalExact (xs.foldlM (energyStep d p μ 0) acc) =
      (acc.1 + (xs.map (fun v => d v * (p v - μ) ^ 2)).sum,
        acc.2 + (xs.map (fun v => if p v - μ < 0 then d v * (p v - μ) ^ 2 else 0)).sum) := by
  induction xs generalizing acc with
  | nil => simp
  | cons v xs ih =>
    rw [List.foldlM_cons, evalExact_bind, energyStep_eval, ih]
    simp [add_assoc]

-- Sketch: Centering computes p-μ and optional reflection subtracts it from zero.
theorem centered_eval (μ : ℝ) (reflect : Bool) (v : Fin n) :
    evalExact (centered p μ 0 reflect v) = oriented p μ reflect v := by
  cases reflect
  · rfl
  · change 0 - (p v - μ) = -(p v - μ)
    ring

-- Sketch: The near update's two Boolean comparisons are exactly the
-- disjunction defining the squared threshold.
theorem nearStep_eval (μ radius : ℝ) (reflect : Bool) (acc : ℝ × List (Fin n))
    (v : Fin n) :
    evalExact (nearStep d p μ 0 radius reflect acc v) =
      if rstNear radius (oriented p μ reflect v) then (acc.1 + d v, v :: acc.2) else acc := by
  simp only [nearStep, evalExact_bind, centered_eval, evalExact_ask, evalOp]
  unfold rstNear
  by_cases h₁ : 0 ≤ oriented p μ reflect v <;>
    by_cases h₂ : oriented p μ reflect v ^ 2 ≤ radius <;> simp [h₁, h₂, ← pow_two]
  all_goals rfl

-- Sketch: With each near vertex, update the mass and cons it to the
-- selected list. Induction on the traversal gives the filtered sum and set.
theorem nearFold_eval (μ radius : ℝ) (reflect : Bool) (xs : List (Fin n))
    (acc : ℝ × List (Fin n)) :
    let out := evalExact (xs.foldlM (nearStep d p μ 0 radius reflect) acc)
    out.1 = acc.1 + ((xs.filter fun v => decide (rstNear radius (oriented p μ reflect v))).map d).sum ∧
      out.2.toFinset = acc.2.toFinset ∪ (xs.toFinset.filter fun v => rstNear radius (oriented p μ reflect v)) := by
  induction xs generalizing acc with
  | nil => simp
  | cons v xs ih =>
    simp only [List.foldlM_cons, evalExact_bind, nearStep_eval]
    by_cases h : rstNear radius (oriented p μ reflect v)
    · simp only [h, if_true]
      have hh := ih (acc.1 + d v, v :: acc.2)
      constructor
      · simpa [h, add_assoc] using hh.1
      · rw [hh.2]
        ext w
        by_cases hw : w = v
        · subst w; simp [h]
        · simp [hw]
    · simp only [h, if_false]
      have hh := ih acc
      constructor
      · simpa [h] using hh.1
      · rw [hh.2]
        ext w
        by_cases hw : w = v
        · subst w; simp [h]
        · simp [hw]

-- Sketch: Negating the nonnegative test gives negativity. Together with
-- the large-square test this selects exactly the far tail.
theorem farStep_eval (μ threshold : ℝ) (reflect : Bool) (acc : List (Fin n)) (v : Fin n) :
    evalExact (farStep p μ 0 threshold reflect acc v) =
      if oriented p μ reflect v < 0 ∧ threshold ≤ oriented p μ reflect v ^ 2
      then v :: acc else acc := by
  simp only [farStep, evalExact_bind, centered_eval, evalExact_ask, evalOp]
  by_cases h₁ : 0 ≤ oriented p μ reflect v <;>
    by_cases h₂ : threshold ≤ oriented p μ reflect v ^ 2 <;>
    simp [h₁, h₂, not_lt_of_ge, lt_of_not_ge, ← pow_two]

-- Sketch: The filtered cons traversal selects each and only far vertex.
theorem farFold_eval (μ threshold : ℝ) (reflect : Bool) (xs acc : List (Fin n)) :
    (evalExact (xs.foldlM (farStep p μ 0 threshold reflect) acc)).toFinset =
      acc.toFinset ∪ xs.toFinset.filter
        (fun v => oriented p μ reflect v < 0 ∧ threshold ≤ oriented p μ reflect v ^ 2) := by
  induction xs generalizing acc with
  | nil => simp
  | cons v xs ih =>
    rw [List.foldlM_cons, evalExact_bind, farStep_eval]
    split
    · rename_i h
      rw [ih]
      ext w
      by_cases hw : w = v
      · subst w; simp [h]
      · simp [hw]
    · rename_i h
      rw [ih]
      ext w
      by_cases hw : w = v
      · subst w; simp [h]
      · simp [hw]

-- Sketch: The sign branch compares to zero and puts the vertex on its
-- corresponding list.
theorem signStep_eval (μ : ℝ) (reflect : Bool) (acc : CutLists n) (v : Fin n) :
    evalExact (signStep p μ 0 reflect acc v) =
      if oriented p μ reflect v ≤ 0 then ⟨acc.left, v :: acc.right⟩
      else ⟨v :: acc.left, acc.right⟩ := by
  simp only [signStep, evalExact_bind, centered_eval, evalExact_ask, evalOp]
  by_cases h : oriented p μ reflect v ≤ 0 <;> simp [h]

-- Sketch: The selected positive and nonpositive lists are defined by
-- disjoint scalar predicates. Induct over the traversal.
theorem signFold_eval (μ : ℝ) (reflect : Bool) (xs : List (Fin n)) (acc : CutLists n) :
    let out := evalExact (xs.foldlM (signStep p μ 0 reflect) acc)
    out.left.toFinset = acc.left.toFinset ∪ xs.toFinset.filter (fun v => 0 < oriented p μ reflect v) ∧
      out.right.toFinset = acc.right.toFinset ∪ xs.toFinset.filter (fun v => oriented p μ reflect v ≤ 0) := by
  induction xs generalizing acc with
  | nil => simp
  | cons v xs ih =>
    simp only [List.foldlM_cons, evalExact_bind, signStep_eval]
    split
    · rename_i hv
      obtain ⟨hL, hR⟩ := ih ⟨acc.left, v :: acc.right⟩
      constructor
      · rw [hL]
        ext w
        by_cases hw : w = v
        · subst w; simp [not_lt_of_ge hv]
        · simp [hw]
      · rw [hR]
        ext w
        by_cases hw : w = v
        · subst w; simp [hv]
        · simp [hw]
    · rename_i hv
      obtain ⟨hL, hR⟩ := ih ⟨v :: acc.left, acc.right⟩
      constructor
      · rw [hL]
        ext w
        by_cases hw : w = v
        · subst w; simp [lt_of_not_ge hv]
        · simp [hw]
      · rw [hR]
        ext w
        by_cases hw : w = v
        · subst w; simp [hv]
        · simp [hw]

end BlockFlow.Impl.CMGSelector
