import BlockFlow.Impl.CMGGame.RationalPreparedBound
import BlockFlow.Impl.CMGGame.RationalStateBound
import BlockFlow.Impl.CMGGame.RationalAuxCapsBound

/-!
# Width of an actual cut-matching round

An abstract fair callback supplies a deterministic output
denominator, magnitude and query width on a specified bounded
capacity grid. The raw/matching preparation and every later replay
then have deterministic grids independent of the returned cut.
-/

namespace BlockFlow.Impl.CMGGame

open Engine BlockFlow.Spec BlockFlow.Gen BlockFlow.Approx BlockFlow.Impl.CMGPrep
open BlockFlow.Impl.Projection

variable {n m : ℕ}

/-- A uniform numerical envelope for a fair callback. -/
structure FairWidth where
  grid : ℕ
  mass : ℕ
  bits : ℕ

/-- The callback's checked trace and every successful flow's
common denominator and magnitude. -/
def FairCall.Bound (call : FairCall ℚ n m) (D M : ℕ) (w : FairWidth) : Prop :=
  ∀ caps, (∀ e, GridBound D M (caps e)) →
    WidthBounded w.bits (call caps) (fun out => ∀ f, out = some f →
      ∀ e, GridBound w.grid w.mass (f.f e))

/-- Numerical bounds shared by all rounds on a node. -/
structure GameWidth where
  capGrid : ℕ
  capMass : ℕ
  parameterBits : ℕ
  projectionGrid : ℕ
  fair : FairWidth
  rounds : ℕ

namespace GameWidth

-- The following deterministic quantities do not depend on returned
-- signs or cuts.
def weights (w : GameWidth) (m : ℕ) : ℕ := degreeMass m w.capMass

def recordGrid (w : GameWidth) (φ : ℚ) : ℕ :=
  matchingGrid w.fair.grid w.capGrid φ

def recordMass (w : GameWidth) (m : ℕ) : ℕ :=
  matchingMass m w.parameterBits w.fair.mass (w.weights m)

def selectBits (w : GameWidth) (n m : ℕ) (φ : ℚ) : ℕ :=
  roundSelectBits w.capGrid (w.recordGrid φ) w.projectionGrid
    (w.weights m) (w.recordMass m) (m+2*n) n w.rounds

def roundBits (w : GameWidth) (n m : ℕ) (φ ε : ℚ) : ℕ :=
  w.selectBits n m φ +
    auxBits w.capGrid w.capMass (w.weights m) w.parameterBits φ ε +
    w.fair.bits +
    matchingWidth w.fair.grid w.capGrid m w.parameterBits w.fair.mass (w.weights m) φ

-- Sketch: The record-grid factors are positive, including
-- the canonical denominator of the raw public scale.
theorem recordGrid_pos (w : GameWidth) (φ : ℚ) (hD : 0 < w.capGrid) (hf : 0 < w.fair.grid) :
    0 < w.recordGrid φ := by
  unfold recordGrid matchingGrid pruneGrid rawGrid
  positivity

end GameWidth

-- Sketch: The checked rounded selector obtains a cut. The
-- checked auxiliary-capacity gather gives exactly the input-grid
-- premise of the fair callback. A successful checked flow supplies
-- the matching bound; appending the matching retains the invariant.
set_option maxHeartbeats 500000 in
theorem roundedRound_bound (G : Digraph n m) (c : Fin m → ℚ) (parent : Fin n → Bool)
    (φ ε : ℚ) (p : Prepared ℚ n) (call : FairCall ℚ n m)
    (s : State ℚ n m) (σ : Fin n → Bool) (w : GameWidth)
    (hc : ∀ e, GridBound w.capGrid w.capMass (c e))
    (hφ : RatWidth w.parameterBits φ) (hε : RatWidth w.parameterBits ε)
    (hp : p.Bound w.capGrid w.capMass m w.rounds)
    (hcall : call.Bound (auxGrid w.capGrid φ ε)
      (auxMass w.parameterBits w.capMass (w.weights m)) w.fair)
    (hs : s.Bound (w.recordGrid φ) (w.recordMass m)) (hcount : s.count ≤ w.rounds)
    (hD : 0 < w.capGrid) (hF : 0 < w.projectionGrid) (hfair : 0 < w.fair.grid) :
    WidthBounded (w.roundBits n m φ ε)
      (roundedRoundM G c parent φ ε (fun a => pure (gridFloorRat w.projectionGrid a)) p call s σ)
      (fun out => ∀ t, out = some t → t.Bound (w.recordGrid φ) (w.recordMass m)) := by
  unfold roundedRoundM
  have hselect := roundedSelect_trace p s σ (activeList p parent s.removedBit)
    hp.weights.padded hs hcount (activeList_length p parent s.removedBit)
    hD (w.recordGrid_pos φ hD hfair) hF
  have hselect' : WidthBounded (w.selectBits n m φ)
      (roundedSelectM (fun a => pure (gridFloorRat w.projectionGrid a)) p s σ
        (activeList p parent s.removedBit)) (fun _ => True) := ⟨hselect,fun _ _ => trivial⟩
  refine (hselect'.widen (by unfold GameWidth.roundBits; omega)).bind fun cut _ => ?_
  let right := Method.readVector (RowMarks.paint true cut.right (Vector.replicate n false))
  have hcaps := roundCaps_bound G c parent (activeBit p parent s.removedBit) right
    p.weights.actual hc hp.weights.actual hφ hε hD
  refine (hcaps.widen (by unfold GameWidth.roundBits; change auxBits w.capGrid w.capMass (w.weights m) w.parameterBits φ ε ≤ _; omega)).bind fun caps hcap => ?_
  refine ((hcall caps hcap).widen (by unfold GameWidth.roundBits; omega)).bind fun fair hf => ?_
  cases fair with
  | none => exact RatBounded.pure (by simp)
  | some data =>
    let blocked := data.blocked parent
    have hmatch := greedyMatchingM_bound G φ hφ data.f blocked
      (survivingLeft (activeBit p parent s.removedBit) right blocked)
      p.weights.actual (hf data rfl) hp.weights.actual hfair hD
    refine (hmatch.widen (by unfold GameWidth.roundBits; change matchingWidth w.fair.grid w.capGrid m w.parameterBits w.fair.mass (w.weights m) φ ≤ _; omega)).bind fun rec hr => RatBounded.pure ?_
    cases rec with
    | none => simp
    | some r =>
      intro t ht
      obtain rfl := Option.some.inj ht
      exact State.advance_bound hs blocked r (hr r rfl)

end BlockFlow.Impl.CMGGame
