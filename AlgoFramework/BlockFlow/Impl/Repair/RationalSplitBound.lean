import BlockFlow.Impl.Repair.RationalCapsBound
import BlockFlow.Impl.Repair.RoundedSplit
import BlockFlow.Impl.CMGGame.RationalRunBound

/-!
# Width of the complete local rounded split

Construct the prepared weights, run the checked rounded game,
and evaluate the last balance test. The repair branch constructs
the checked auxiliary capacities and invokes its bounded fair
callback. Its returned cut is consumed structurally.
-/

namespace BlockFlow.Impl.CMGGame

/-- Uniform width of the complete node split arithmetic. -/
def GameWidth.splitBits (w : GameWidth) (n m repairBits : ℕ) (φ ε : ℚ) : ℕ :=
  preparedBits w.capGrid n m w.capMass w.rounds + w.runBits n m φ ε +
    auxBits w.capGrid w.capMass (w.weights m) w.parameterBits φ ε + repairBits

end BlockFlow.Impl.CMGGame

namespace BlockFlow.Impl.Repair

open Engine BlockFlow.Spec BlockFlow.Gen BlockFlow.Approx
open BlockFlow.Impl.CMGGame BlockFlow.Impl.CMGPrep

variable {n m : ℕ}

-- Sketch: The checked prepared data remains fixed throughout the
-- game and final balance/repair branches. Both fair callbacks
-- are applied only to the proved capacity grid and magnitude.
theorem roundedSplit_trace (G : Digraph n m) (c : Fin m → ℚ) (P : Fin n → ℕ)
    (parent : Fin n → Bool) (φ ε : ℚ) (game repair : FairCall ℚ n m) (w : GameWidth)
    (repairBits : ℕ) (tape : List (Fin n → Bool))
    (hc : ∀ e, GridBound w.capGrid w.capMass (c e))
    (hφ : RatWidth w.parameterBits φ) (hε : RatWidth w.parameterBits ε)
    (hg : game.Bound (auxGrid w.capGrid φ ε)
      (auxMass w.parameterBits w.capMass (w.weights m)) w.fair)
    (hr : ∀ caps, (∀ e, AuxBound w.capGrid w.capMass (w.weights m) w.parameterBits φ ε
      (caps e)) → RatWidthTrace repairBits (repair caps))
    (hD : 0 < w.capGrid) (hF : 0 < w.projectionGrid) (hfair : 0 < w.fair.grid) :
    RatWidthTrace (w.splitBits n m repairBits φ ε)
      (roundedSplitM G c P parent φ ε w.rounds
        (fun a => pure (gridFloorRat w.projectionGrid a)) game repair tape) := by
  unfold roundedSplitM
  have h := prepareWeights_bound G c P parent w.rounds hc hD
  refine (ratWidthTrace_mono h.1 (by unfold GameWidth.splitBits; omega)).bind h.2 fun p hp => ?_
  have hrun := roundedRun_bound G c parent φ ε p game w hc hφ hε hp hg hD hF hfair
    w.rounds tape (State.initial ℚ n m) State.initial_bound (by simp [State.count, State.initial])
  refine (ratWidthTrace_mono hrun.1 (by unfold GameWidth.splitBits; omega)).bind
    hrun.2 fun out _ => ?_
  cases out with
  | none => exact RatTrace.pure _
  | some s =>
    refine (ratWidthTrace_mono (balancedM_trace p s.removedBit hp hD)
      (by unfold GameWidth.splitBits; omega)).bind (post := fun _ => True)
      (fun _ _ => trivial) fun bal _ => ?_
    cases bal <;> simp only [Bool.false_eq_true,if_false,if_true]
    · have hcaps := repairCaps_bound G c parent s.removedBit p.weights.actual hc hp.weights.actual hφ hε hD
      have hle : auxBits w.capGrid w.capMass (w.weights m) w.parameterBits φ ε ≤
          w.splitBits n m repairBits φ ε := by unfold GameWidth.splitBits; omega
      refine (ratWidthTrace_mono hcaps.1 hle).bind hcaps.2 fun caps hcap => ?_
      exact (ratWidthTrace_mono (hr caps hcap) (by unfold GameWidth.splitBits; omega)).bind
        (post := fun _ => True) (fun _ _ => trivial) fun _ _ => RatTrace.pure _
    · exact RatTrace.pure _

end BlockFlow.Impl.Repair
