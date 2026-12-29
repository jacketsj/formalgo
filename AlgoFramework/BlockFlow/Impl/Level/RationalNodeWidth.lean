import BlockFlow.Impl.Level.RationalLevelTrace
import BlockFlow.Impl.Level.RoundedNode
import BlockFlow.Impl.Repair.RationalSplitBound

/-!
# Width of a represented hierarchy node

The zero-volume test makes bounded scalar requests. The only
non-deterministic step is a fresh local sign tape, and every tape
runs the checked local split with the same public scalar width.
-/

namespace BlockFlow.Impl.Level

open Engine BlockFlow.Spec BlockFlow.Gen BlockFlow.Approx
open BlockFlow.Impl.CMGGame BlockFlow.Impl.CMGPrep

variable {n m : ℕ}

/-- Full local scalar width including the preliminary weight test. -/
def nodeBits (w : GameWidth) (n m repairBits : ℕ) (φ ε : ℚ) : ℕ :=
  gridWidth w.capGrid (weightsMass n m w.capMass) + w.splitBits n m repairBits φ ε

-- Sketch: Both outcomes of the preliminary arithmetic test
-- have the same bound. The recursive case consumes a sign tape
-- and then executes the checked split on that tape.
theorem roundedNodeCore_trace (G : Digraph n m) (c : Fin m → ℚ) (P : Fin n → ℕ)
    (parent : Fin n → Bool) (φ ε : ℚ) (game repair : FairCall ℚ n m)
    (w : GameWidth) (repairBits : ℕ)
    (hc : ∀ e, GridBound w.capGrid w.capMass (c e))
    (hφ : RatWidth w.parameterBits φ) (hε : RatWidth w.parameterBits ε)
    (hg : game.Bound (auxGrid w.capGrid φ ε)
      (auxMass w.parameterBits w.capMass (w.weights m)) w.fair)
    (hr : ∀ caps, (∀ e, AuxBound w.capGrid w.capMass (w.weights m) w.parameterBits φ ε
      (caps e)) → RatWidthTrace repairBits (repair caps))
    (hD : 0 < w.capGrid) (hF : 0 < w.projectionGrid) (hfair : 0 < w.fair.grid) :
    WidthTrace (nodeBits w n m repairBits φ ε)
      (roundedNodeCore G c P parent φ ε w.rounds (fun a => pure (gridFloorRat w.projectionGrid a))
        game repair) := by
  unfold roundedNodeCore nodeBits
  refine (WidthTrace.lift (ratWidthTrace_mono (zeroWeightM_trace G c P parent hc hD)
    (Nat.le_add_right _ _))).next fun done => ?_
  cases done
  · refine (WidthTrace.signs n w.rounds).next fun tape => ?_
    exact WidthTrace.lift (ratWidthTrace_mono
      (BlockFlow.Impl.Repair.roundedSplit_trace G c P parent φ ε game repair w repairBits tape
        hc hφ hε hg hr hD hF hfair) (Nat.le_add_left _ _))
  · exact WidthTrace.pure _

end BlockFlow.Impl.Level
