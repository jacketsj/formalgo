import BlockFlow.Impl.Sampling.Interface

/-!
# Cost of the fair-bit implementation of numerical sampling

A ticket costs at most one hierarchy call, one settings lookup and
the prepaid number of bits. The bound covers every possible reply
to both services, including adversarial sizes.
-/

namespace BlockFlow.Impl.Sampling

open Engine BlockFlow.Spec BlockFlow.Impl.Runtime BlockFlow.Impl.Online

variable {V : Type} (hCost c u : ℕ)

-- Sketch: If the budget comparison succeeds the table generator
-- fits that exact count. If it fails no binary questions are asked.
theorem generate_within {v : ℕ} (limit t : ℕ) (f : Family v) (d : Settings V) :
    (generate limit t f d).Within (fee hCost c u) limit := by
  unfold generate
  split
  · rename_i h
    refine Method.Within.mono ?_ h
    have hb : (Method.ask (R := Answer V) .bit).Within (fee hCost c u) 1 :=
      Method.within_ask _ _
    exact (Gen.repeatDraw_within _ (Coin.pairs_within _ hb _ _) _).bind (m := 0)
      fun _ => Method.within_pure _ _
  · exact Method.within_pure _ _

-- Sketch: Add the two service charges before beginning the trial draws.
theorem supply_within (a limit : ℕ) (r : Request V) :
    (supply a limit r).Within (fee hCost c u) (c + (u + limit)) := by
  unfold supply
  refine (Method.within_ask _ _).bind fun f => ?_
  change Option (Family (r.n + r.m)) at f
  cases f with
  | none => exact Method.within_pure _ _
  | some rows =>
    exact (Method.within_ask _ _).bind fun d => generate_within hCost c u limit _ rows d

-- Sketch: Only a request on the sampling channel expands.
theorem lower_within (a limit : ℕ) (q : Query V) :
    (lower a limit q).Within (fee hCost c u) (price hCost (c + (u + limit)) q) := by
  cases q with
  | inl q => exact Method.within_ask _ _
  | inr r => exact supply_within hCost c u a limit r

end BlockFlow.Impl.Sampling
