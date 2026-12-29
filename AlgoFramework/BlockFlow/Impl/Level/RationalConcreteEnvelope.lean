import BlockFlow.Impl.Level.RationalPublicEnvelope
import BlockFlow.Impl.Fair.TraceBudget

/-!
# Concrete public envelope including fair outputs

The D26 callback has a deterministic output grid and a uniform
magnitude-exponent bound. Combine those with the before-fair
envelope. This controls the subsequent decomposition and rounded
projection widths, regardless of the actual returned cut.
-/

namespace BlockFlow.Impl.Level

open Engine BlockFlow.Spec BlockFlow.Gen BlockFlow.Approx BlockFlow.Approx.Level
open BlockFlow.Impl.CMGGame BlockFlow.Impl.Fair BlockFlow.Impl.Hierarchy

variable {B r T D M q n m : ℕ} {φ ε : ℚ}

/-- All packed fair calls use this public overlap bound. -/
def fairOverlap (B : ℕ) : ℕ := levelCountBound B + 2

/-- Common uniform fair trace width. -/
def publicFairBits (B r q : ℕ) : ℕ :=
  Trace.fairBits (fairInputBits B r q) (fairOverlap B) (publicCounts B r)

/-- The public bound on the output grid's bit exponent. Replace
the actual auxiliary edge count logarithm by its fair input bound. -/
def publicFairOutputBits (B r q : ℕ) : ℕ :=
  let b := fairInputBits B r q
  let a := publicCounts B r
  b + (1+b)*a.outer + (b+5) + (1+b)*b + (4*b+26)

/-- Common complete node bit envelope before replay-history growth. -/
def publicNodeBits (B r q : ℕ) : ℕ :=
  fairInputBits B r q + publicFairBits B r q + publicFairOutputBits B r q +
    Trace.fairMassBits (fairInputBits B r q) (publicCounts B r)

/-- Uniform whole-node scalar width including replay history.
The same bound applies at every packed node of every level. -/
def hierarchyWidthPolynomial (B r q : ℕ) : ℕ :=
  4000000*publicNodeBits B r q*(roundBound B r+1)

/-- The actual local game envelope with its concrete fair output
denominator for the local auxiliary graph. -/
def concreteGameWidth (D M B r q T n m : ℕ) (φ ε : ℚ) : GameWidth :=
  ⟨D,M,beforeFairBits B r q,cmgGrid B r T,
    ⟨Grid.outputGrid (auxGrid D φ ε) (m+(n+(n+n))) (publicCounts B r) ε,
      2^(Trace.fairMassBits (fairInputBits B r q) (publicCounts B r)),
      publicFairBits B r q⟩,T⟩

-- Sketch: Its fair grid is positive, since every coefficient
-- denominator and every public averaging factor is positive.
theorem concreteFairGrid_pos (hD : 0 < D) :
    0 < (concreteGameWidth D M B r q T n m φ ε).fair.grid :=
  Grid.outputGrid_pos _ _ _ (auxGrid_pos hD)

-- Sketch: The original/capacity and public parameter fields are
-- covered by the preliminary envelope. The fair output grid's bit
-- bound and output mass exponent are then added to it.
set_option maxHeartbeats 700000 in
-- Enlarge the heartbeat limit for the explicit public polynomial substitutions.
theorem concreteEnvelope (hD : D ≤ 2^q) (hM : M ≤ 2^q) (hn : n ≤ B) (hm : m ≤ B)
    (hT : T ≤ roundBound B r)
    (hφ : RatWidth (beforeFairBits B r q) φ) (hε : RatWidth (beforeFairBits B r q) ε) :
    (concreteGameWidth D M B r q T n m φ ε).Envelope n m (publicFairBits B r q)
      (publicNodeBits B r q) := by
  let b := fairInputBits B r q
  let a := publicCounts B r
  let F := publicNodeBits B r q
  have hb : beforeFairBits B r q ≤ b := by unfold b fairInputBits; omega
  have hF : b ≤ F := by unfold b F publicNodeBits; omega
  have hp := preliminaryEnvelope (B := B) (r := r) hD hM hn hm hT
  have hpre := hb.trans hF
  have hcap := publicAuxGridMass (B := B) (r := r) hD hM hn hm hT hφ hε
  have hout := Grid.outputGrid_le (m+(n+(n+n))) a hcap.1 (hε.mono hb)
    (publicFairCounts_power B r q).1 (publicFairCounts_power B r q).2
  have hmaux := (publicAuxDims_le (B := B) (r := r) (q := q) hn hm).2.trans
    (Nat.pow_le_pow_right (by decide) hb)
  have hlog : Nat.clog 2 (m+(n+(n+n))) ≤ b := Nat.clog_le_of_le_pow hmaux
  have hOB : Grid.outputBits b (m+(n+(n+n))) a ≤ publicFairOutputBits B r q := by
    unfold Grid.outputBits publicFairOutputBits
    dsimp only
    change b+(1+b)*a.outer+(b+5)+(1+b)*Nat.clog 2 (m+(n+(n+n)))+(4*b+26) ≤
      b+(1+b)*a.outer+(b+5)+(1+b)*b+(4*b+26)
    have h := Nat.mul_le_mul_left (1+b) hlog
    omega
  have hOF : publicFairOutputBits B r q ≤ F := by unfold F publicNodeBits; omega
  have hmass : Trace.fairMassBits b a ≤ F := by unfold F b a publicNodeBits; omega
  have hfee : publicFairBits B r q ≤ F := by unfold F publicNodeBits; omega
  have widen : ∀ {x}, x ≤ 2^(beforeFairBits B r q) → x ≤ 2^F :=
    fun hx => hx.trans (Nat.pow_le_pow_right (by decide) hpre)
  exact ⟨hp.positive.trans hpre,widen hp.vertices,widen hp.edges,widen hp.capGrid,
    widen hp.capMass,hpre,widen hp.projection,widen hp.count,
    hout.trans (Nat.pow_le_pow_right (by decide) (hOB.trans hOF)),
    Nat.pow_le_pow_right (by decide) hmass,hfee,hfee⟩

-- Sketch: The node-width theorem enlarges the concrete checked
-- local scalar envelope using only the common public bit count
-- and round budget.
theorem concreteNodeBits_le (hD : D ≤ 2^q) (hM : M ≤ 2^q)
    (hn : n ≤ B) (hm : m ≤ B) (hT : T ≤ roundBound B r)
    (hφ : RatWidth (beforeFairBits B r q) φ) (hε : RatWidth (beforeFairBits B r q) ε) :
    nodeBits (concreteGameWidth D M B r q T n m φ ε) n m (publicFairBits B r q) φ ε ≤
      hierarchyWidthPolynomial B r q := by
  have he := concreteEnvelope hD hM hn hm hT hφ hε
  exact (he.node_bound hφ hε).trans
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right hT 1))

end BlockFlow.Impl.Level
