import BlockFlow.MaxFlow.Online.Threshold

/-!
# Online value search with an integral witness

Use a fresh threshold loop at each nonterminal interval. The
program has two bounded loops and keeps only the live controller
state and a lower-end witness.
-/

namespace BlockFlow.MaxFlow.Input

open Engine Engine.Library BlockFlow.Gen.BinaryRounding BlockFlow.Gen.ForestRoute

variable (P : Input)

open BlockFlow.Spec BlockFlow.Gen BlockFlow.Gen.Curvature
  BlockFlow.Impl BlockFlow.Impl.Stage BlockFlow.Impl.GridExit BlockFlow.Ipm.Driver
  BlockFlow.Ipm.Loop

open BlockFlow.Impl.Runtime BlockFlow.Impl.Online

variable {V : Type} [Inhabited V] (hCost k : ℕ)
    (orig : Euler.Input P.n P.m) (cap : Vector ℕ P.m)

/-- Advance the interval or report the cached integral answer. -/
def onlineMove (s : Cache P.m) : Method (Reply V) (Cache P.m ⊕ Option (Proposal P.m)) := do
  if s.lo < s.hi then
    let y ← P.onlineThreshold hCost k orig cap s.mid
    pure (P.record s y)
  else pure (.inr (some (s.lo, s.flow)))

/-- Bounded online binary search. -/
def onlineSearch : Method (Reply V) (Option (Proposal P.m)) :=
  let d := (P.searchInit cap).value
  StopTape.online (P.onlineMove hCost k orig cap) none d.1 d.2

variable (draw : Request ℝ → PMF (Option (Ticket ℝ)))

-- Sketch: The terminal step keeps the cache. At a strict interval
-- map the threshold law through the deterministic record update.
theorem onlineMove_law (s : Cache P.m) :
    (P.onlineMove hCost k orig cap s).interpret (provide draw) =
      (P.locateDraw orig cap (capped hCost k P) (P.onlineDraw draw) s).map
        (P.locateAction orig cap (capped hCost k P) s) := by
  by_cases h : s.lo < s.hi
  · simp only [onlineMove, if_pos h, Method.interpret_bind,
      P.onlineThreshold_law hCost k orig cap _ draw, locateDraw]
    simp only [bind, PMF.bind_map]
    rw [PMF.map]
    congr 1
    funext ts
    simp only [Function.comp_apply, locateAction, locateStep, if_pos h, evalExact_bind]
    rfl
  · simp only [onlineMove, if_neg h, locateDraw, PMF.map, PMF.pure_bind, Function.comp_apply,
      locateAction, locateStep]
    rfl

-- Sketch: The cap sum fixes the initial interval and query limit.
-- Apply the online loop theorem to the conditional step law.
theorem onlineSearch_law (hc : vectorFn cap = P.cap) :
    (P.onlineSearch hCost k orig cap).interpret (provide draw) =
      (P.searchTickets orig cap (capped hCost k P) (P.onlineDraw draw)).map
        fun ts => evalExact (P.locateM orig cap (capped hCost k P) ts) := by
  simp only [onlineSearch, P.searchInit_value cap hc, searchTickets]
  refine StopTape.online_map _ _ _ _ _ (P.onlineMove_law hCost k orig cap draw) _ _ _ ?_
  intro ts ht
  simp only [locateM, P.searchInit_value cap hc, List.take_of_length_le ht, P.locate_replay]

-- Sketch: At most one new threshold loop is run per interval.
theorem onlineSearch_within (c : ℕ) (ho : storedGraph orig = P.G) (hc : vectorFn cap = P.cap) :
    (P.onlineSearch (V := V) hCost k orig cap).Within (price hCost c)
      ((P.searchBudget + 1) * P.onlineThresholdFee k c (scaleBits P.decisionScale)) := by
  simp only [onlineSearch, P.searchInit_value cap hc]
  apply StopTape.online_within
  intro s
  unfold onlineMove
  split
  · exact (P.onlineThreshold_within hCost k orig cap s.mid c ho hc).bind (m := 0)
      fun _ => Method.within_pure _ _
  · exact Method.within_pure _ _

end BlockFlow.MaxFlow.Input
