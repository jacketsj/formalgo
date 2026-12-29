import BlockFlow.Impl.Fair.TracePair

/-!
# All-path width contract for the hierarchy fair callback

Uniform input bounds cover the capacity grid, active graph sizes,
accuracy, quality and two directed loop counts. No condition is
placed on which cut or identity of the returned flow is selected.
-/

namespace BlockFlow.Impl.Fair.Trace

open Engine BlockFlow.Spec BlockFlow.Gen

variable {n m L D E w v d l W : ℕ}

open Engine.Library BlockFlow.Gen.BinaryRounding BlockFlow.Gen.ForestRoute
open BlockFlow.Gen.ForestRouting BlockFlow.Impl.CMGGame

variable {k j r : ℕ}

-- Sketch: The callback executes the counted fair pair and only
-- reorganizes its two output fields after success.
theorem reply (x : Euler.Input (k+3) (j+(k+(k+k))))
    (rows : RowData (k+3) (j+(k+(k+k))) L)
    (B a : ℕ) (ε q : ℚ) {c : Fin (j+(k+(k+k))) → ℚ}
    (hc : Cells D w c) (hd : GridSize w D) (he : RatWidth w ε) (hq : RatWidth w q)
    (hn : k+3 ≤ 2^w) (hm : j+(k+(k+k)) ≤ 2^w)
    (hk : (publicCounts B a).residual ≤ 2^w)
    (hj : (publicCounts B a).correction ≤ 2^w)
    (hs : ∀ S, Shape (rows.extend (storedGraph x) S) w r) :
    RatRun (fairBits w r (publicCounts B a)) (hierarchyFairCall x rows B a ε q c)
      (fun y => ∀ z, y = some z →
        Cells (Grid.outputGrid D (j+(k+(k+k))) (publicCounts B a) ε)
          (fairMassBits w (publicCounts B a)) z.f) := by
  unfold hierarchyFairCall fairReplyM hierarchyPairM
  refine (pair x rows (publicCounts B a) hc _ _ hd he hq hn hm hk hj hs).bind fun y hy => ?_
  rcases y with _ | ⟨S,f⟩
  · exact RatRun.pure (by simp)
  · refine RatRun.pure ?_
    intro z hz
    cases Option.some.inj hz
    rw [(fairDataPlan_value S f).2]
    exact hy S f rfl

end BlockFlow.Impl.Fair.Trace
