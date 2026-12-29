import BlockFlow.Impl.Level.RationalNodeWidthBounds
import BlockFlow.Impl.Level.RationalConstantsWidth
import BlockFlow.Impl.Hierarchy.RoundedGridPlan
import BlockFlow.Impl.Fair.GridWidth

/-!
# Public bit envelopes before the fair callback

The capacity input, public numerical constants, compact dimensions,
game grid and iteration counts all fit a common polynomial bit
bound. The auxiliary coefficients and degree preparation enlarge
this bound by only a fixed factor. Fair solver bounds then depend
only on this public envelope and the level's sparse overlap.
-/

namespace BlockFlow.Impl.Level

open Engine BlockFlow.Spec BlockFlow.Gen BlockFlow.Approx BlockFlow.Approx.Level
open BlockFlow.Impl.CMGGame BlockFlow.Impl.Fair BlockFlow.Impl.Hierarchy

variable {B r T depth L D M q n m : ℕ}

/-- Public constant width bound using the polynomial round, depth
and prefix sizes. -/
def publicConstantBits (B r : ℕ) : ℕ :=
  10000000*(roundBound B r + depthBound B r + levelCountBound B + 13)

/-- Common width envelope before the fair solver. The capacity
denominator and magnitude are supplied as power bounds with q bits. -/
def beforeFairBits (B r q : ℕ) : ℕ :=
  q + publicConstantBits B r + gridWidthPolynomial B r +
    roundBound B r + residualMWUBound B r + correctionMWUBound B r + logCount B + 4

/-- Width of the capacities supplied to the fair solver. -/
def fairInputBits (B r q : ℕ) : ℕ := 20*beforeFairBits B r q

-- Sketch: The log of each public natural is at most that natural.
theorem publicConstantBits_le (hT : T ≤ roundBound B r) (hd : depth ≤ depthBound B r)
    (hL : L ≤ levelCountBound B) : constantBits T depth L ≤ publicConstantBits B r := by
  have ht : Nat.clog 2 T ≤ T := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have hh : Nat.clog 2 depth ≤ depth := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have hl : Nat.clog 2 L ≤ L := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  unfold constantBits constantInputBits publicConstantBits
  omega

-- Sketch: Any packed original dimensions at most B have
-- auxiliary dimensions at most 4(B+1), dominated by the public
-- bit bound including the original-size ceiling logarithm.
theorem publicAuxDims_le (hn : n ≤ B) (hm : m ≤ B) :
    n+3 ≤ 2^(beforeFairBits B r q) ∧ m+(n+(n+n)) ≤ 2^(beforeFairBits B r q) := by
  let b := beforeFairBits B r q
  have hb : Nat.clog 2 (B+1)+2 ≤ b := by unfold b beforeFairBits logCount; omega
  have h := bits_mul_le (by decide : 4 ≤ 2^2) (Nat.le_pow_clog (by decide : 1 < 2) (B+1))
  have h' : 4*(B+1) ≤ 2^b := h.trans (Nat.pow_le_pow_right (by decide) (by omega))
  exact ⟨(show n+3 ≤ 4*(B+1) by omega).trans h',
    (show m+(n+(n+n)) ≤ 4*(B+1) by omega).trans h'⟩

-- Sketch: The fixed public constant expressions have the uniform
-- parameter width; each concrete level's actual four constants
-- therefore fit the before-fair envelope.
theorem publicConstants_bound (hT : T ≤ roundBound B r) (hd : depth ≤ depthBound B r)
    (hL : L ≤ levelCountBound B) :
    (rationalConstants T depth L).Bound (beforeFairBits B r q) := by
  have h := rationalConstants_width T depth L
  have hb := (publicConstantBits_le hT hd hL).trans
    (show publicConstantBits B r ≤ beforeFairBits B r q by unfold beforeFairBits; omega)
  exact ⟨h.phi.mono hb,h.eps.mono hb,h.roundQ.mono hb,h.repairQ.mono hb⟩

/-- The preliminary envelope uses a trivial placeholder for the fair
output, which has no relevance to the capacity preparation bound. -/
def preliminaryWidth (D M B r q T : ℕ) : GameWidth :=
  ⟨D,M,beforeFairBits B r q,cmgGrid B r T,⟨1,1,1⟩,T⟩

-- Sketch: Each stated field of the work envelope follows from
-- its explicit public bound. The placeholder fair fields are one,
-- while the capacity preparation precedes the actual fair reply.
theorem preliminaryEnvelope (hD : D ≤ 2^q) (hM : M ≤ 2^q) (hn : n ≤ B) (hm : m ≤ B)
    (hT : T ≤ roundBound B r) :
    (preliminaryWidth D M B r q T).Envelope n m 1 (beforeFairBits B r q) := by
  let b := beforeFairBits B r q
  have hb : 1 ≤ b := by unfold b beforeFairBits; omega
  have hq : q ≤ b := by unfold b beforeFairBits; omega
  have hgrid : cmgGrid B r T ≤ 2^b := by
    unfold cmgGrid
    exact Nat.pow_le_pow_right (by decide) ((cmgGridBits_le B r T hT).trans
      (by unfold b beforeFairBits; omega))
  have hcount : T ≤ b := hT.trans (by unfold b beforeFairBits; omega)
  have hdim := publicAuxDims_le (B := B) (r := r) (q := q) hn hm
  exact ⟨hb, (show n ≤ n+3 by omega).trans hdim.1,
    (show m ≤ m+(n+(n+n)) by omega).trans hdim.2,
    hD.trans (Nat.pow_le_pow_right (by decide) hq),
    hM.trans (Nat.pow_le_pow_right (by decide) hq),
    le_rfl,hgrid,hcount.trans Nat.lt_two_pow_self.le,
    Nat.one_le_two_pow,Nat.one_le_two_pow,hb,hb⟩

-- Sketch: Use the checked preliminary node envelope to bound
-- auxiliary input grids and magnitudes by the wider fair parameter.
theorem publicAuxGridMass (hD : D ≤ 2^q) (hM : M ≤ 2^q) (hn : n ≤ B) (hm : m ≤ B)
    (hT : T ≤ roundBound B r) {φ ε : ℚ}
    (hφ : RatWidth (beforeFairBits B r q) φ) (hε : RatWidth (beforeFairBits B r q) ε) :
    auxGrid D φ ε ≤ 2^(fairInputBits B r q) ∧
      auxMass (beforeFairBits B r q) M (BlockFlow.Impl.CMGPrep.degreeMass m M) ≤
        2^(fairInputBits B r q) := by
  have h := (preliminaryEnvelope hD hM hn hm hT).aux_bounds hφ hε
  exact ⟨h.1.trans (Nat.pow_le_pow_right (by decide) (by unfold fairInputBits; omega)),h.2⟩

-- Sketch: Both public MWU iteration counts themselves occur
-- as summands of the before-fair bit envelope.
theorem publicFairCounts_power (B r q : ℕ) :
    (publicCounts B r).residual ≤ 2^(fairInputBits B r q) ∧
    (publicCounts B r).correction ≤ 2^(fairInputBits B r q) := by
  refine ⟨?_,?_⟩
  · unfold publicCounts
    exact (show residualMWUBound B r ≤ fairInputBits B r q by
      unfold fairInputBits beforeFairBits; omega).trans Nat.lt_two_pow_self.le
  · unfold publicCounts
    exact (show correctionMWUBound B r ≤ fairInputBits B r q by
      unfold fairInputBits beforeFairBits; omega).trans Nat.lt_two_pow_self.le

end BlockFlow.Impl.Level
