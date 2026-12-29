import BlockFlow.Ipm.Nonlinear.Execution.Hierarchy.RunReplay
import BlockFlow.Impl.Repair.RoundedSplit

/-!
# Pointwise exact replay of a complete local split

The actual weight preparation is a masked degree sum. With bounded
nonnegative capacities it supplies actual nonnegative degrees at
most m times the capacity bound and padded degrees at least one.
The local split theorem uses only this elementary envelope, hence
applies even when a prior hierarchy level gave a poor partition.
-/
namespace BlockFlow.Ipm.Nonlinear.Execution.Hierarchy
open Engine BlockFlow.Spec BlockFlow.Approx BlockFlow.Impl.CMGGame
open BlockFlow.Impl.CMGPrep BlockFlow.Impl.Repair Finset

variable {n m : ℕ}

-- Sketch: The degree is a sum over a subset of m edges, each
-- individually between zero and the capacity bound.
theorem dW_range (G : Digraph n m) (c : Fin m → ℝ) (P : Fin n → ℕ)
    (U : Finset (Fin n)) (C : ℝ) (hC : 0 ≤ C) (hc : ∀ e, 0 ≤ c e ∧ c e ≤ C) :
    ∀ v, 0 ≤ dW G c P U v ∧ dW G c P U v ≤ m*C := by
  intro v
  unfold dW
  split_ifs
  · unfold degIn
    refine ⟨sum_nonneg fun e _ => (hc e).1,?_⟩
    calc
      _ ≤ ∑ e with (CrossP G P e ∨ CrossS G U e) ∧
        ((G.tail e = v ∧ G.head e ≠ v) ∨ (G.head e = v ∧ G.tail e ≠ v)), C :=
        sum_le_sum fun e _ => (hc e).2
      _ ≤ ∑ e : Fin m, C := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => hC)
      _ = _ := by simp
  · exact ⟨le_rfl,by positivity⟩

-- Sketch: Exact weight preparation agrees with the masked real
-- degree formula for the finite set defined by any parent mask.
theorem prepared_range (G : Digraph n m) (c : Fin m → ℝ) (P : Fin n → ℕ)
    (parent : Fin n → Bool) (T : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hc : ∀ e, 0 ≤ c e ∧ c e ≤ C) :
    let p := evalExact (prepareWeights G c P parent T)
    (∀ v, 0 ≤ p.weights.actual v ∧ p.weights.actual v ≤ m*C) ∧
      ∀ v, 1 ≤ p.weights.padded v := by
  classical
  let U := Finset.univ.filter fun v => parent v = true
  have hparent (v : Fin n) : parent v = decide (v ∈ U) := by
    cases h : parent v <;> simp [U,h]
  have h1 := weightsM_eval G c P U parent hparent
  have hr := dW_range G c P U C hC hc
  dsimp only
  unfold prepareWeights
  simp only [evalExact_bind,h1,evalExact_pure]
  constructor
  · exact hr
  · intro v
    exact le_max_left _ _

-- Sketch: Exact running states are coupled by the range theorem.
-- Identical output states make the same final balance and repair
-- calls, including optional failure.
theorem roundedSplitM_roundM (G : Digraph n m) (c : Fin m → ℝ) (P : Fin n → ℕ)
    (parent : Fin n → Bool) (φ ε : ℝ) (T b D : ℕ) (game repair : FairCall ℝ n m)
    (tape : List (Fin n → Bool)) (C : ℝ) (hC : 0 ≤ C) (hc : ∀ e, 0 ≤ c e ∧ c e ≤ C)
    (hD : 0 < D) (hb : (D:ℝ)*(2+2*((m+2*n:ℕ):ℝ)*(m*C))^T ≤ 2^b) :
    evalExact (roundedSplitM G c P parent φ ε T (roundM b D) game repair tape) =
      evalExact (roundedSplitM G c P parent φ ε T (fun x => pure (gridFloorReal D x)) game repair tape) := by
  let p := evalExact (prepareWeights G c P parent T)
  obtain ⟨hdeg,hpad⟩ := prepared_range G c P parent T C hC hc
  have hrun := roundedRunM_roundM G c parent φ ε p game T tape (State.initial ℝ n m)
    T b D (m*C) hD (by positivity) (recordRange_initial _) (by simp [State.count,State.initial]) hdeg hpad hb
  unfold roundedSplitM
  simp only [evalExact_bind]
  dsimp only [p] at hrun
  rw [hrun]

end BlockFlow.Ipm.Nonlinear.Execution.Hierarchy
