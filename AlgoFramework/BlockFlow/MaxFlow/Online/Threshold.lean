import BlockFlow.MaxFlow.Online.StepFee
import Engine.StopTapeReplay

/-!
# Online threshold method

The numerical controller requests samples as needed without a
precomputed transcript. The law of the returned answer coincides
with the earlier replay model for any conditional service.
-/

namespace BlockFlow.MaxFlow.Input

open Engine Engine.Library BlockFlow.Gen.BinaryRounding BlockFlow.Gen.ForestRoute

variable (P : Input)

open BlockFlow.Spec BlockFlow.Gen BlockFlow.Gen.Curvature
  BlockFlow.Impl BlockFlow.Impl.Stage BlockFlow.Impl.GridExit BlockFlow.Ipm.Driver
  BlockFlow.Ipm.Loop

open BlockFlow.Impl.Runtime BlockFlow.Impl.Online

variable {V : Type} [Inhabited V] (hCost k : ℕ)
    (orig : Euler.Input P.n P.m) (cap : Vector ℕ P.m) (F : ℕ)

/-- Compute the setup once and run to a decision or the schedule cap. -/
def onlineThreshold : Method (Reply V) (Option P.Answer) := do
  let b := (P.setupPlan orig cap F).value
  let l := loopLimits b.ell
  let f ← (P.initialM orig cap F b.data).link scalar
  StopTape.online (P.onlineStep hCost k orig F b) none l.fuel (first l f)

-- Sketch: Strip off the deterministic initialization and use the
-- local law at each cursor. Supported transcripts fit the step cap.
theorem onlineThreshold_law (draw : Request ℝ → PMF (Option (Ticket ℝ))) :
    (P.onlineThreshold hCost k orig cap F).interpret (provide draw) =
      (P.thresholdTickets orig cap F (capped hCost k P F) (P.onlineDraw draw F)).map
        fun ts => evalExact (P.thresholdM orig cap F (capped hCost k P F) ts) := by
  simp only [onlineThreshold, Method.interpret_bind, scalar_law,
    thresholdTickets, thresholdM, fromSetup, evalExact_bind, setupTickets]
  simp only [bind, PMF.pure_bind]
  refine StopTape.online_map _ _ _ _ _ (P.onlineStep_law hCost k orig F _ draw) _ _ _ ?_
  intro ts ht
  rw [Stage.run, List.take_of_length_le ht, eval_stop]

/-- Threshold fee with an arbitrary per-request price. -/
def onlineThresholdFee (k c ell : ℕ) :=
  P.thresholdFee ell (P.cappedFee k ell) + (loopLimits ell).fuel * c

-- Sketch: The loop pays the uniform action price at most once per
-- fuel unit. The calls themselves have no initial charge.
theorem onlineThreshold_within (c : ℕ) (ho : storedGraph orig = P.G) (hc : vectorFn cap = P.cap) :
    (P.onlineThreshold (V := V) hCost k orig cap F).Within (price hCost c)
      (P.onlineThresholdFee k c (scaleBits P.decisionScale)) := by
  let b := (P.setupPlan orig cap F).value
  have hb : Setup.Rep P F b := P.setupPlan_rep orig cap F ho hc
  rw [← hb.bits, onlineThresholdFee, thresholdFee, Nat.add_assoc, ← Nat.mul_add]
  unfold onlineThreshold
  refine (scalar_within c (P.initialM_within orig cap F b.data hCost)).bind fun f => ?_
  exact StopTape.online_within _ _ (P.onlineStep_within hCost k c orig F b hb) _ _

end BlockFlow.MaxFlow.Input
