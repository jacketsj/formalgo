import BlockFlow.Impl.Level.RationalNodeWidth
import BlockFlow.Spec.GridWidthBounds

/-!
# Polynomial bit bounds for one node

All vector dimensions, incoming grids and magnitudes, public
parameter widths and fair output widths fit a common bit envelope.
The matching and selector phases have only constant-factor bit
growth. The rounded replay adds a number of bits proportional to
the public number of recorded rounds.
-/

namespace BlockFlow.Impl.CMGGame

open Engine BlockFlow.Spec BlockFlow.Gen
open BlockFlow.Impl.CMGPrep BlockFlow.Impl.Projection BlockFlow.Impl.CMGSelector

variable {w : GameWidth} {n m b repairBits : ℕ} {φ ε : ℚ}

/-- Common bit envelope at a node, including the fair callback. -/
structure GameWidth.Envelope (w : GameWidth) (n m repairBits b : ℕ) : Prop where
  positive : 1 ≤ b
  vertices : n ≤ 2^b
  edges : m ≤ 2^b
  capGrid : w.capGrid ≤ 2^b
  capMass : w.capMass ≤ 2^b
  parameter : w.parameterBits ≤ b
  projection : w.projectionGrid ≤ 2^b
  count : w.rounds ≤ 2^b
  fairGrid : w.fair.grid ≤ 2^b
  fairMass : w.fair.mass ≤ 2^b
  fairBits : w.fair.bits ≤ b
  repair : repairBits ≤ b

-- Sketch: Widen any already bounded natural quantity to a
-- greater power of two.
private theorem powerWiden {a p q : ℕ} (h : a ≤ 2^p) (hPQ : p ≤ q) : a ≤ 2^q :=
  h.trans (Nat.pow_le_pow_right (by decide) hPQ)

-- Sketch: Degree sums visit two endpoints per edge, and padding
-- adds at most one. Volume sums then visit the original vertices.
theorem GameWidth.Envelope.weight_bounds (h : w.Envelope n m repairBits b) :
    w.weights m ≤ 2^(4*b) ∧ weightsMass n m w.capMass ≤ 2^(8*b) := by
  have h1 : 1 ≤ (2:ℕ)^b := Nat.one_le_two_pow
  have h2 : 2 ≤ (2:ℕ)^b := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) h.positive
  have hd := bits_add_le (bits_mul_le h.edges (bits_mul_le h2 h.capMass)) h1
  have hdeg : w.weights m ≤ 2^(4*b) := by
    unfold GameWidth.weights degreeMass
    exact powerWiden hd (by have := h.positive; omega)
  have htot := bits_mul_le (bits_add_le h.vertices h1) hdeg
  exact ⟨hdeg,powerWiden htot (by have := h.positive; omega)⟩

-- Sketch: Auxiliary scales combine two parameter denominators
-- and two; their magnitude bound combines two parameter powers
-- and a constant. Both degree and original-edge blocks then fit
-- the resulting common capacity envelope.
theorem GameWidth.Envelope.aux_bounds (h : w.Envelope n m repairBits b)
    (hφ : RatWidth w.parameterBits φ) (hε : RatWidth w.parameterBits ε) :
    auxGrid w.capGrid φ ε ≤ 2^(4*b) ∧
      auxMass w.parameterBits w.capMass (w.weights m) ≤ 2^(20*b) := by
  have hb := h.positive
  have h2 : 2 ≤ (2:ℕ)^b := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hb
  have hS : coeffMass w.parameterBits ≤ 2^(8*b) := by
    have hp := Nat.pow_le_pow_right (by decide : 0 < 2) h.parameter
    unfold coeffMass
    exact powerWiden (bits_mul_le (bits_mul_le (by decide : 16 ≤ 2^4) hp) hp) (by omega)
  have hG : auxGrid w.capGrid φ ε ≤ 2^(4*b) := by
    unfold auxGrid coeffGrid
    exact powerWiden (bits_mul_le h.capGrid
      (bits_mul_le (bits_mul_le (powerWiden hφ.2.le h.parameter)
        (powerWiden hε.2.le h.parameter)) h2)) (by omega)
  have hJ := h.weight_bounds.1
  have hprod := bits_mul_le (bits_mul_le h2 hS) hJ
  have hM := bits_add_le (bits_add_le (bits_add_le (bits_add_le h.capMass hJ) hprod) hS)
    (show 16 ≤ 2^4 by decide)
  exact ⟨hG, powerWiden hM (by omega)⟩

-- Sketch: The raw scale has a fixed-depth width bound. The
-- raw incidence and greedy matching grids add only the fair
-- grid, original degree grid, and fixed integer divisor.
theorem GameWidth.Envelope.match_bounds (h : w.Envelope n m repairBits b)
    (hφ : RatWidth w.parameterBits φ) :
    w.recordGrid φ ≤ 2^(40*b) ∧ w.recordMass m ≤ 2^(40*b) ∧
    matchingWidth w.fair.grid w.capGrid m w.parameterBits w.fair.mass (w.weights m) φ ≤ 100*b := by
  have hb := h.positive
  have h2 : 2 ≤ (2:ℕ)^b := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hb
  have h1 : 1 ≤ (2:ℕ)^b := Nat.one_le_two_pow
  have hscaleBits : rawScaleBits w.parameterBits ≤ 28*b := by
    unfold rawScaleBits
    have := h.parameter
    omega
  have hrawGrid : rawGrid w.fair.grid φ ≤ 2^(29*b) := by
    unfold rawGrid
    exact powerWiden (bits_mul_le (powerWiden (rawScale_width hφ).2.le hscaleBits)
      h.fairGrid) (by omega)
  have hrawMass : rawMass w.parameterBits w.fair.mass ≤ 2^(29*b) := by
    unfold rawMass
    exact powerWiden (bits_mul_le (Nat.pow_le_pow_right (by decide) hscaleBits)
      h.fairMass) (by omega)
  have hrawInput : rawInputMass m w.parameterBits w.fair.mass ≤ 2^(32*b) := by
    unfold rawInputMass
    exact powerWiden (bits_mul_le (bits_add_le (bits_mul_le h2 h.edges) h1) hrawMass) (by omega)
  have hmG : w.recordGrid φ ≤ 2^(40*b) := by
    unfold GameWidth.recordGrid matchingGrid pruneGrid
    exact powerWiden (bits_mul_le (bits_mul_le (by decide : 24 ≤ 2^5) h.capGrid) hrawGrid) (by omega)
  have hmM : w.recordMass m ≤ 2^(40*b) := by
    unfold GameWidth.recordMass matchingMass
    exact max_le (powerWiden (by decide : 24 ≤ 2^5) (by omega))
      (max_le (powerWiden h.weight_bounds.1 (by omega)) (powerWiden hrawInput (by omega)))
  refine ⟨hmG,hmM,?_⟩
  unfold matchingWidth
  have hfair := gridWidth_le_bits h.fairGrid h.fairMass
  have hraw := gridWidth_le_bits hrawGrid hrawInput
  have hmatch := gridWidth_le_bits hmG hmM
  change max (max (rawScaleBits w.parameterBits) (gridWidth w.fair.grid w.fair.mass))
    (max (gridWidth (rawGrid w.fair.grid φ) (rawInputMass m w.parameterBits w.fair.mass))
      (gridWidth (w.recordGrid φ) (w.recordMass m))) ≤ _
  exact max_le (max_le (by omega) (by omega)) (max_le (by omega) (by omega))

-- Sketch: A common replay grid has a fixed product of node grids.
-- Each replay step multiplies the coordinate magnitude by a
-- checked power, so a T-round history adds O(bT) bits.
theorem GameWidth.Envelope.select_bound (h : w.Envelope n m repairBits b)
    (hφ : RatWidth w.parameterBits φ) :
    w.selectBits n m φ ≤ 3000000*b*(w.rounds+1) := by
  let R := m+2*n
  let J := w.weights m
  let E := w.recordGrid φ
  let M := w.recordMass m
  have hb := h.positive
  have hms := h.match_bounds hφ
  have h2 : 2 ≤ (2:ℕ)^b := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hb
  have h4 : 4 ≤ (2:ℕ)^(2*b) := by
    have h' := bits_mul_le h2 h2
    exact powerWiden h' (by omega)
  have hR : R ≤ 2^(3*b) := by
    unfold R
    exact powerWiden (bits_add_le h.edges (bits_mul_le h2 h.vertices)) (by omega)
  have hGrid : replayGrid w.capGrid E w.projectionGrid ≤ 2^(44*b) := by
    unfold replayGrid
    exact powerWiden (bits_mul_le (bits_mul_le (bits_mul_le hms.1 h2) h.projection)
      h.capGrid) (by omega)
  have hMass : replayMass J M R ≤ 2^(50*b) := by
    unfold replayMass
    exact powerWiden (bits_add_le (bits_add_le
      (bits_add_le h.weight_bounds.1 (bits_mul_le (bits_mul_le h4 hms.2.1) hR))
      hms.2.1) h2) (by omega)
  have hGrowth : replayGrowth w.capGrid J M R ≤ 2^(52*b) := by
    unfold replayGrowth
    exact powerWiden (bits_add_le (bits_mul_le hMass h.capGrid)
      (show 1 ≤ 2^b from Nat.one_le_two_pow)) (by omega)
  have hHist : historyMass w.capGrid J M R w.rounds ≤ 2^(52*b*w.rounds) := by
    unfold historyMass; rw [pow_mul]
    exact Nat.pow_le_pow_left hGrowth _
  have hWidth := gridWidth_le_bits hGrid (bits_mul_le hMass hHist)
  have hlog {x q : ℕ} (h : x ≤ 2^q) : Nat.clog 2 x ≤ q := Nat.clog_le_of_le_pow h
  have hi : selectInputBits w.capGrid w.projectionGrid J
      (historyMass w.capGrid J M R w.rounds) n ≤ 8*b+52*b*w.rounds := by
    unfold selectInputBits
    have hD := hlog h.capGrid
    have hF := hlog h.projection
    have hJ : Nat.clog 2 J ≤ 4*b := hlog h.weight_bounds.1
    have hH := hlog hHist
    have hn := hlog h.vertices
    omega
  unfold GameWidth.selectBits roundSelectBits historyWidth selectorBits
  change _ + 20000*(selectInputBits w.capGrid w.projectionGrid J _ n + 1) ≤ _
  change gridWidth (replayGrid w.capGrid E w.projectionGrid)
    (replayMass J M R * historyMass w.capGrid J M R w.rounds) +
    20000*(selectInputBits w.capGrid w.projectionGrid J
      (historyMass w.capGrid J M R w.rounds) n+1) ≤ _
  rw [show 3000000*b*(w.rounds+1) = 3000000*(b*w.rounds)+3000000*b by ring]
  have he : 52*b*w.rounds = 52*(b*w.rounds) := by ring
  rw [he] at hi hWidth
  omega

-- Sketch: All fixed-prefix and balance operations have a linear
-- width bound. Add the rounded selector history allowance and
-- the already supplied fair trace width.
theorem GameWidth.Envelope.node_bound (h : w.Envelope n m repairBits b)
    (hφ : RatWidth w.parameterBits φ) (hε : RatWidth w.parameterBits ε) :
    BlockFlow.Impl.Level.nodeBits w n m repairBits φ ε ≤ 4000000*b*(w.rounds+1) := by
  have hb := h.positive
  have htot := gridWidth_le_bits h.capGrid h.weight_bounds.2
  have hT : 6*w.rounds ≤ 2^(4*b) := powerWiden
    (bits_mul_le (by decide : 6 ≤ 2^3) h.count) (by omega)
  have hlog := Nat.clog_le_of_le_pow hT
  have hprep : preparedBits w.capGrid n m w.capMass w.rounds ≤ 80*b := by
    unfold preparedBits
    omega
  have haux := h.aux_bounds hφ hε
  have hauxBits : auxBits w.capGrid w.capMass (w.weights m) w.parameterBits φ ε ≤ 25*b := by
    unfold auxBits
    exact (gridWidth_le_bits haux.1 haux.2).trans (by omega)
  have hmatch := (h.match_bounds hφ).2.2
  have hselect := h.select_bound hφ
  have hf := h.fairBits
  have hr := h.repair
  unfold BlockFlow.Impl.Level.nodeBits GameWidth.splitBits GameWidth.runBits GameWidth.roundBits
  rw [show 4000000*b*(w.rounds+1) = 4000000*(b*w.rounds)+4000000*b by ring]
  rw [show 3000000*b*(w.rounds+1) = 3000000*(b*w.rounds)+3000000*b by ring] at hselect
  omega

end BlockFlow.Impl.CMGGame
