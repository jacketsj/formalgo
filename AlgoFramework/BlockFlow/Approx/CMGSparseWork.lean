import BlockFlow.Approx.CMGSparseProcess
import BlockFlow.Approx.CMGSparseProjectionPlan

/-!
# Whole-game sparse work envelopes

The history contains exactly one bounded sparse matching per completed
round, including on unsuccessful tapes. Sum its structural operation
counters over the history. A separate tape charge folds the fees of
all non-stopped game transitions, bounding the total projection/selector
scalar requests and structural replay steps by the T-round envelope.
Fees of fair-cut calls and concrete storage operations remain separate.
-/

namespace BlockFlow.Approx

open BlockFlow.Gen.Shortcut Engine Engine.Stochastic Finset

variable {n m : ℕ} {G : Digraph n m} {c : Fin m → ℝ} {C : CMGContext G c}

namespace CMGSparseState

/-- Structural budgets for one round, with M=m+2n live input records. -/
def pairBudget (n m : ℕ) : ℕ := 2 * (m + 2 * n) * (Nat.clog 2 n + 1)

def queueBudget (n m : ℕ) : ℕ := n + 2 * pairBudget n m

def comparisonBudget (n m : ℕ) : ℕ :=
  (1 + 3 * (queueBudget n m + 1).log2) * queueBudget n m

/-- Sum a per-matching quantity over the actual stored history. -/
def historySum (s : CMGSparseState C) (f : CMGIndexedResult n → ℕ) : ℕ := (s.history.map f).sum

-- Sketch: Each stored matching obeys the same bound on the quantity.
-- Replace its term by the common bound and count history occurrences.
theorem historySum_le (s : CMGSparseState C) (f : CMGIndexedResult n → ℕ) (B : ℕ)
    (h : ∀ r, CMGIndexedBound m r → f r ≤ B) : s.historySum f ≤ s.count * B := by
  unfold historySum
  calc
    _ ≤ (s.history.map fun _ => B).sum := List.sum_le_sum (fun r hr => h r (s.bounded r hr))
    _ = _ := by simp [List.sum_replicate, s.count_eq]

/-- Aggregated matching storage, surgeries and queue operations. -/
structure HistoryWork (s : CMGSparseState C) : Prop where
  records : s.historySum (fun r => r.records.length) ≤ s.count * (m + 2 * n)
  pairs : s.historySum CMGIndexedResult.pairs ≤ s.count * pairBudget n m
  handles : s.historySum CMGIndexedResult.handles ≤ s.count * (m + 2 * n + 2 * pairBudget n m)
  skipped : s.historySum CMGIndexedResult.skipped ≤ s.count * (2 * (m + 2 * n) + 4 * pairBudget n m)
  pushes : s.historySum CMGIndexedResult.pushes ≤ s.count * queueBudget n m
  pops : s.historySum CMGIndexedResult.pops ≤ s.count * queueBudget n m
  comparisons : s.historySum CMGIndexedResult.comparisons ≤ s.count * comparisonBudget n m

-- Sketch: Apply the history sum bound to the respective per-round counters.
-- Queue comparisons increase monotonically with the total insertion cap.
theorem historyWork (s : CMGSparseState C) : HistoryWork s := by
  have hp (r : CMGIndexedResult n) (h : CMGIndexedBound m r) : r.pushes ≤ queueBudget n m :=
    h.pushes.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 h.pairs) n)
  refine ⟨s.historySum_le _ _ (fun _ h => h.size), s.historySum_le _ _ (fun _ h => h.pairs),
    s.historySum_le _ _ (fun _ h => h.handles.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 h.pairs) _)),
    s.historySum_le _ _ (fun _ h => h.skipped.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 4 h.pairs) _)),
    s.historySum_le _ _ hp, s.historySum_le _ _ (fun r h => h.pops.trans (hp r h)), ?_⟩
  apply s.historySum_le
  intro r h
  exact h.comparisons.trans (Nat.mul_le_mul (Nat.add_le_add_left
    (Nat.mul_le_mul_left 3 (Engine.Priority.Queue.log2_succ_le (hp r h))) 1) (hp r h))

/-- The exact scalar allowance of opaque projection replay plus selection,
using the active-list representation once per distinct active vertex. -/
noncomputable def replaySelectFee (p : CMGPrepared C) (s : CMGSparseState C) : ℕ :=
  3 * n + s.historySum (fun r => 8 * r.records.length) + (20 * (p.active s.removed).card + 13)

-- Sketch: Replay pays eight scalar requests per stored record and three per
-- vertex. The active set has at most n elements and the selector pays
-- twenty per active occurrence plus thirteen.
theorem replaySelectFee_le (p : CMGPrepared C) (s : CMGSparseState C) :
    s.replaySelectFee p ≤ 23 * n + s.count * (8 * (m + 2 * n)) + 13 := by
  have h := s.historySum_le (fun r => 8 * r.records.length) (8 * (m + 2 * n))
    (fun _ h => Nat.mul_le_mul_left 8 h.size)
  have ha : (p.active s.removed).card ≤ n := (card_le_univ _).trans_eq (Fintype.card_fin _)
  unfold replaySelectFee
  omega

/-- Structural allowance of the Engine replay plan, which counts fold and
call-range steps. The starting scalar vector does not affect this fee. -/
noncomputable def replayPlanFee (s : CMGSparseState C) : ℕ :=
  (projectionReplayPlan C.padded).cost (s.records, fun _ => 0)

-- Sketch: Every stored matching has at most M records. Apply the cost
-- theorem of the separately constructed structural replay plan.
theorem replayPlanFee_le (s : CMGSparseState C) :
    s.replayPlanFee ≤ s.count * (2 * n + 24 * (m + 2 * n) + 11) + 4 := by
  have h := projectionReplayPlan_cost C.padded (fun _ => 0) s.records s.records_bounded
  rw [s.records_length] at h
  exact h

end CMGSparseState

-- Sketch: Both processes agree on stop tests. The reference non-stopped
-- step increments the round count, so the observed sparse count does too.
theorem cmgSparseStep_count (p : CMGPrepared C) (oracle : CMGFairOracle C)
    (s : CMGSparseState C) (σ : Fin n → Bool)
    (h : (cmgSparseProcess C p oracle).stop s = false) :
    s.count < C.T ∧ (cmgSparseStep C p oracle s σ).count = s.count + 1 := by
  rw [cmgSparseProcess_stop_eq] at h
  obtain ⟨ht, hb⟩ := (cmgProcess_running C (cmgIndexedPolicy C p oracle) s.logical).mp h
  refine ⟨ht, ?_⟩
  have he := congrArg CMGState.count (cmgSparseStep_logical C p oracle s σ)
  rw [cmgStep_eq C (cmgIndexedPolicy C p oracle) _ _ hb] at he
  exact he

/-- Ghost accumulated fee of all non-stopped transitions on a fixed tape.
The function does not affect the game or add scalar requests. -/
noncomputable def cmgSparseBill (p : CMGPrepared C) (oracle : CMGFairOracle C)
    (fee : CMGSparseState C → ℕ) : List (Fin n → Bool) → CMGSparseState C → ℕ
  | [], _ => 0
  | σ :: xs, s =>
    if (cmgSparseProcess C p oracle).stop s then 0
    else fee s + cmgSparseBill p oracle fee xs (cmgSparseStep C p oracle s σ)

-- Sketch: At every charged transition one unit of the remaining round
-- budget is consumed. Induct over the tape; stopped states pay zero.
theorem cmgSparseBill_le (p : CMGPrepared C) (oracle : CMGFairOracle C)
    (fee : CMGSparseState C → ℕ) (unit : ℕ) (hfee : ∀ s, s.count < C.T → fee s ≤ unit)
    (xs : List (Fin n → Bool)) (s : CMGSparseState C) :
    cmgSparseBill p oracle fee xs s ≤ (C.T - s.count) * unit := by
  induction xs generalizing s with
  | nil => simp [cmgSparseBill]
  | cons σ xs ih =>
    cases hstop : (cmgSparseProcess C p oracle).stop s
    · obtain ⟨ht, hs⟩ := cmgSparseStep_count p oracle s σ hstop
      simp only [cmgSparseBill, hstop, Bool.false_eq_true, if_false]
      have hout := ih (cmgSparseStep C p oracle s σ)
      have hpay := hfee s ht
      have he : C.T - s.count = (C.T - (cmgSparseStep C p oracle s σ).count) + 1 := by omega
      rw [he, Nat.succ_mul]
      omega
    · simp [cmgSparseBill, hstop]

-- Sketch: Every charged prefix has fewer than T rounds, so the per-call
-- scalar price is bounded by the common T-history price. Multiply by
-- the remaining-round allowance for the initial state.
theorem cmgSparseReplaySelect_bill (p : CMGPrepared C) (oracle : CMGFairOracle C)
    (xs : List (Fin n → Bool)) :
    cmgSparseBill p oracle (CMGSparseState.replaySelectFee p) xs (CMGSparseState.initial C) ≤
      C.T * (23 * n + C.T * (8 * (m + 2 * n)) + 13) := by
  refine cmgSparseBill_le p oracle _ _ (fun s hs => (s.replaySelectFee_le p).trans ?_) xs _
  exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ hs.le) _) _

-- Sketch: The projection replay plan has a linear structural bound in the
-- prefix count; every executed prefix is at most T. Sum the common allowance.
theorem cmgSparseReplayPlan_bill (p : CMGPrepared C) (oracle : CMGFairOracle C)
    (xs : List (Fin n → Bool)) :
    cmgSparseBill p oracle CMGSparseState.replayPlanFee xs (CMGSparseState.initial C) ≤
      C.T * (C.T * (2 * n + 24 * (m + 2 * n) + 11) + 4) := by
  refine cmgSparseBill_le p oracle _ _ (fun s hs => s.replayPlanFee_le.trans ?_) xs _
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hs.le) _

-- Sketch: The tape refinement transfers the bounded reference count and
-- its invariant. The retained actual matching history then obeys all
-- accumulated structural bounds.
theorem cmgSparseProcess_work (p : CMGPrepared C) (oracle : CMGFairOracle C)
    (xs : List (Fin n → Bool)) :
    let out := (cmgSparseProcess C p oracle).run xs (CMGSparseState.initial C)
    out.count ≤ C.T ∧ out.HistoryWork := by
  have he := cmgSparseProcess_run_eq C p oracle xs (CMGSparseState.initial C)
  rw [CMGSparseState.initial_logical] at he
  have hc := congrArg CMGState.count he
  have hi := cmgProcess_run_inv C (cmgIndexedPolicy C p oracle) xs (CMGState.initial C)
    (CMGState.inv_initial C) (by simp [CMGState.initial])
  exact ⟨hc.trans_le hi.2, CMGSparseState.historyWork _⟩

end BlockFlow.Approx
