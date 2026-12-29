import BlockFlow.Impl.CMGPrep.Weights
import BlockFlow.Spec.EvalGather

/-!
# Prepared game weights and balance tests

The weighted degree scan is done once per parent. Its positive-weight
flags and the fixed balance threshold are computed once by scalar
requests. Later active-set enumeration uses only structural bits.
The removed-set mass is evaluated by a single local vertex scan.
-/

namespace BlockFlow.Impl.CMGGame

open Engine BlockFlow.Spec BlockFlow.Approx BlockFlow.Gen.CutCoords Finset

variable {V : Type} {n m : ℕ} (G : Digraph n m)

/-- Scalar data shared by all rounds on this parent. -/
structure Prepared (V : Type) (n : ℕ) where
  weights : CMGPrep.Weights V n
  zero : V
  threshold : V
  positive : Fin n → Bool

/-- Cache actual/padded weights, threshold, and positive-degree bits. -/
def prepareWeights [Inhabited V] (c : Fin m → V) (P : Fin n → ℕ)
    (parent : Fin n → Bool) (T : ℕ) : Method (OpRet V) (Prepared V n) := do
  let w ← CMGPrep.weightsM G c P parent
  let zero ← Method.ask (R := OpRet V) (.const 0)
  let denom ← Method.ask (R := OpRet V) (.const (6 * T))
  let threshold ← Method.ask (R := OpRet V) (.div w.total denom)
  let positive ← Method.gather (fun v => do
    let nonpos : Bool ← Method.ask (R := OpRet V) (.le (w.actual v) zero)
    pure !nonpos)
  pure ⟨w, zero, threshold, positive⟩

-- Sketch: The degree preparation, three shared scalar requests and
-- one positivity comparison per vertex pay the entire setup.
theorem prepareWeights_within [Inhabited V] (c : Fin m → V) (P : Fin n → ℕ)
    (parent : Fin n → Bool) (T hCost : ℕ) :
    (prepareWeights G c P parent T).Within (opFee hCost) (2 * m + 3 * n + 6) := by
  unfold prepareWeights
  refine ((CMGPrep.weightsM_within G c P parent hCost).bind
    (m := 1 + (1 + (1 + n * 1))) ?_).mono (by omega)
  intro w
  refine (Method.within_ask _ _).bind (fun zero => ?_)
  refine (Method.within_ask _ _).bind (fun denom => ?_)
  refine (Method.within_ask _ _).bind (fun threshold => ?_)
  have h : ∀ v, (do
    let nonpos : Bool ← Method.ask (R := OpRet V) (.le (w.actual v) zero)
    pure !nonpos).Within (opFee hCost) 1 := fun _ _ => Nat.le_refl _
  exact (gather_within h).bind (m := 0) (fun _ => Method.within_pure _ _)

variable {G} {c : Fin m → ℝ}

/-- Exact mathematical interpretation of the prepared game values. -/
structure Prepared.Rep (C : CMGContext G c) (p : Prepared ℝ n) : Prop where
  actual : p.weights.actual = C.weight
  padded : p.weights.padded = C.padded
  total : p.weights.total = C.volume C.A
  zero : p.zero = 0
  threshold : p.threshold = C.volume C.A / (6 * C.T)
  positive : ∀ v, p.positive v = decide (0 < C.weight v)

-- Sketch: Evaluate the degree preparation and threshold arithmetic.
-- The complement of the nonpositive test is exactly the positive bit.
theorem prepareWeights_correct (C : CMGContext G c) (parent : Fin n → Bool)
    (hp : ∀ v, parent v = decide (v ∈ C.A)) :
    Prepared.Rep C (evalExact (prepareWeights G c C.Ptop parent C.T)) := by
  unfold prepareWeights
  simp only [evalExact_bind, CMGPrep.weightsM_eval G c C.Ptop C.A parent hp,
    evalExact_ask, evalOp, Rat.cast_zero, eval_gather, evalExact_pure]
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩
  · simp [CMGContext.volume, cutDemand, CMGContext.weight]
  · intro v
    change (!decide (C.weight v ≤ 0)) = decide (0 < C.weight v)
    by_cases hv : 0 < C.weight v
    · simp [hv, not_le.mpr hv]
    · simp [hv, le_of_not_gt hv]

variable {V : Type}

/-- Current positive-degree active bit, computed from three table reads. -/
def activeBit (p : Prepared V n) (parent removed : Fin n → Bool) (v : Fin n) : Bool :=
  parent v && !removed v && p.positive v

/-- Enumerate active compact vertices in index order. -/
def activeList (p : Prepared V n) (parent removed : Fin n → Bool) : List (Fin n) :=
  (List.finRange n).filter (activeBit p parent removed)

-- Sketch: Filtering the increasing finite range preserves distinct indices.
theorem activeList_nodup (p : Prepared V n) (parent removed : Fin n → Bool) :
    (activeList p parent removed).Nodup :=
  (List.nodup_finRange n).filter _

-- Sketch: Filtering only removes vertices, so the scan length is at most n.
theorem activeList_length (p : Prepared V n) (parent removed : Fin n → Bool) :
    (activeList p parent removed).length ≤ n := by
  simpa [activeList] using List.length_filter_le (activeBit p parent removed) (List.finRange n)

/-- Removed volume and fixed threshold comparison. -/
def balancedM (p : Prepared V n) (removed : Fin n → Bool) : Method (OpRet V) Bool := do
  let mass ← (List.finRange n).foldlM
    (fun acc v => Method.ask (R := OpRet V) (.add acc (if removed v then p.weights.actual v else p.zero))) p.zero
  Method.ask (R := OpRet V) (.le p.threshold mass)

-- Sketch: At most one addition per compact vertex and one comparison.
theorem balancedM_within (p : Prepared V n) (removed : Fin n → Bool) (hCost : ℕ) :
    (balancedM p removed).Within (opFee hCost) (n + 1) := by
  unfold balancedM
  have hstep (acc : V) (v : Fin n) :
      (Method.ask (R := OpRet V) (OpQ.add acc (if removed v then p.weights.actual v else p.zero))).Within
        (opFee hCost) 1 := fun _ => Nat.le_refl _
  have hs := Method.Within.foldlM (fun _ => 1) hstep p.zero (List.finRange n)
  simp only [opFee, List.map_const', List.sum_replicate, smul_eq_mul, List.length_finRange, mul_one] at hs
  exact hs.bind (fun _ => Method.within_ask _ _)

-- Sketch: The three active predicates are exactly the reference
-- active-set condition.
theorem activeBit_eq {C : CMGContext G c} {p : Prepared ℝ n} (h : p.Rep C)
    (R : Finset (Fin n)) (parent removed : Fin n → Bool)
    (hp : ∀ v, parent v = decide (v ∈ C.A)) (hr : ∀ v, removed v = decide (v ∈ R)) :
    ∀ v, activeBit p parent removed v = decide (v ∈ C.active R) := by
  intro v
  simp only [activeBit, hp, hr, h.positive, C.mem_active]
  by_cases ha : v ∈ C.A <;> by_cases hR : v ∈ R <;> simp [ha, hR]

-- Sketch: The active-list membership is exactly its active bit.
theorem activeList_eq {C : CMGContext G c} {p : Prepared ℝ n} (h : p.Rep C)
    (R : Finset (Fin n)) (parent removed : Fin n → Bool)
    (hp : ∀ v, parent v = decide (v ∈ C.A)) (hr : ∀ v, removed v = decide (v ∈ R)) :
    (activeList p parent removed).toFinset = C.active R := by
  ext v
  simp [activeList, activeBit_eq h R parent removed hp hr]

-- Sketch: Sum exactly the removed weights by a masked vertex scan,
-- compare to the same prepared threshold, and use the balance definition.
theorem balancedM_eval {C : CMGContext G c} {p : Prepared ℝ n} (h : p.Rep C)
    (R : Finset (Fin n)) (removed : Fin n → Bool)
    (hr : ∀ v, removed v = decide (v ∈ R)) :
    evalExact (balancedM p removed) = (by classical exact decide (C.balanced R)) := by
  classical
  unfold balancedM
  rw [evalExact_bind, CMGPrep.sumFold_eval, h.zero, h.threshold, h.actual, zero_add]
  simp only [evalExact_ask, evalOp, CMGContext.balanced, CMGContext.volume]
  have hs : ((List.finRange n).map
      (fun v => if removed v then C.weight v else 0)).sum = cutDemand C.weight R := by
    rw [← List.sum_toFinset _ (List.nodup_finRange n), List.toFinset_finRange]
    simp only [hr, decide_eq_true_eq, ← sum_filter]
    simp [cutDemand]
  rw [hs]
  rfl

end BlockFlow.Impl.CMGGame
