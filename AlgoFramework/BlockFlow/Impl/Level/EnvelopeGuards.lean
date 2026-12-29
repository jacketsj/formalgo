import BlockFlow.Impl.Level.EnvelopeArithmetic
import BlockFlow.Impl.Projection.ReplayUpdateWidth

/-! The shared hierarchy guard covers the physical replay width,
including its final normalization and rounding, as well as the
previous selector width. The matching's raw mass allowance has
a separately materialized exact exponent. -/
namespace BlockFlow.Impl.CMGGame

open Engine BlockFlow.Spec BlockFlow.Gen
open BlockFlow.Impl.CMGPrep BlockFlow.Impl.Projection

private theorem widen {x p q : Nat} (h : x ≤ 2^p) (hp : p ≤ q) : x ≤ 2^q :=
  h.trans (Nat.pow_le_pow_right (by decide) hp)

private theorem replay_guard_le {D E F L M R T b : Nat} (hb : 1 ≤ b)
    (hD : D ≤ 2^b) (hE : E ≤ 2^(40*b)) (hF : F ≤ 2^b)
    (hL : L ≤ 2^(4*b)) (hM : M ≤ 2^(40*b)) (hR : R ≤ 2^(3*b)) :
    ReplayWords.guardWidth D E F L M R ((replayGrowth D L M R)^T) ≤
      500*b*(T+1) := by
  have h1 : 1 ≤ (2:Nat)^b := Nat.one_le_two_pow
  have h2 : 2 ≤ (2:Nat)^b := by simpa using Nat.pow_le_pow_right (by decide : 0<2) hb
  have h4 : 4 ≤ (2:Nat)^(2*b) := widen (bits_mul_le h2 h2) (by omega)
  have hGrid : replayGrid D E F ≤ 2^(44*b) := by
    unfold replayGrid
    exact widen (bits_mul_le (bits_mul_le (bits_mul_le hE h2) hF) hD) (by omega)
  have hRp : R+1 ≤ 2^(4*b) := widen (bits_add_le hR h1) (by omega)
  have hMass : replayMass L M (R+1) ≤ 2^(50*b) := by
    unfold replayMass
    exact widen (bits_add_le (bits_add_le
      (bits_add_le hL (bits_mul_le (bits_mul_le h4 hM) hRp)) hM) h2) (by omega)
  have hMass' : replayMass L M R ≤ 2^(50*b) := by
    unfold replayMass at *
    have hm := Nat.mul_le_mul_left (4*M) (show R ≤ R+1 by omega)
    omega
  have hGrowth : replayGrowth D L M R ≤ 2^(52*b) := by
    unfold replayGrowth
    exact widen (bits_add_le (bits_mul_le hMass' hD) h1) (by omega)
  have hZ : (replayGrowth D L M R)^T ≤ 2^(52*b*T) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left hGrowth _
  have hMZ : ReplayWords.mass L M R ((replayGrowth D L M R)^T) ≤ 2^(50*b+52*b*T) :=
    bits_mul_le hMass hZ
  have hbase := gridWidth_le_bits hGrid hMZ
  have hlog := Nat.clog_le_of_le_pow hGrid
  have hFlog := Nat.clog_le_of_le_pow hF
  have hw := ReplayWords.guardWidth_upper D E F L M R ((replayGrowth D L M R)^T)
  unfold ReplayWords.finalWidth ReplayWords.baseWidth at hw
  rw [show 52*b*T=52*(b*T) by ring] at hbase
  rw [show 500*b*(T+1)=500*(b*T)+500*b by ring]
  omega

/-- Every prefix of a local history is covered by the same
public bit allowance, including the physical guard's enlarged
accumulator and normalized rounded result. -/
theorem GameWidth.Envelope.replay_guard (w : GameWidth) {n m repairBits b : Nat}
    {φ : ℚ} (h : w.Envelope n m repairBits b) (hφ : RatWidth w.parameterBits φ) :
    ReplayWords.guardWidth w.capGrid (w.recordGrid φ) w.projectionGrid (w.weights m)
      (w.recordMass m) (m+2*n)
      ((replayGrowth w.capGrid (w.weights m) (w.recordMass m) (m+2*n))^w.rounds) ≤
        500*b*(w.rounds+1) := by
  have hm := h.match_bounds hφ
  have h2 : 2 ≤ (2:Nat)^b := by
    simpa using Nat.pow_le_pow_right (by decide : 0<2) h.positive
  have hR : m+2*n ≤ 2^(3*b) :=
    widen (bits_add_le h.edges (bits_mul_le h2 h.vertices)) (by have := h.positive; omega)
  exact replay_guard_le h.positive h.capGrid hm.1 h.projection h.weight_bounds.1 hm.2.1 hR

end BlockFlow.Impl.CMGGame

namespace BlockFlow.Impl.Level

open Engine BlockFlow.Spec BlockFlow.Gen
open BlockFlow.Impl.CMGGame BlockFlow.Impl.CMGPrep BlockFlow.Impl.Projection
open BlockFlow.Approx.Level BlockFlow.Impl.Fair

variable {D M B r q T n m : Nat} {φ ε : ℚ}

/-- The existing hierarchy exponent pays one shared guard for
the concrete physical replay, cut selector and restricted matching,
in addition to the exact physical fair-query exponent. -/
theorem concrete_shared_guard (hD : D ≤ 2^q) (hM : M ≤ 2^q)
    (hn : n ≤ B) (hm : m ≤ B) (hT : T ≤ roundBound B r)
    (hφ : RatWidth (beforeFairBits B r q) φ) (hε : RatWidth (beforeFairBits B r q) ε) :
    let w := concreteGameWidth D M B r q T n m φ ε
    let H := hierarchyWidthPolynomial B r q
    ReplayWords.guardWidth D (w.recordGrid φ) w.projectionGrid (w.weights m)
      (w.recordMass m) (m+2*n) ((replayGrowth D (w.weights m) (w.recordMass m) (m+2*n))^T) ≤ H ∧
    w.selectBits n m φ ≤ H ∧
    matchingWidth w.fair.grid w.capGrid m w.parameterBits w.fair.mass (w.weights m) φ ≤ H := by
  let w := concreteGameWidth D M B r q T n m φ ε
  let b := publicNodeBits B r q
  let H := hierarchyWidthPolynomial B r q
  have hw := concreteEnvelope hD hM hn hm hT hφ hε
  have h1 := hw.replay_guard w hφ
  have h2 := hw.select_bound hφ
  have h3 := (hw.match_bounds hφ).2.2
  change _ ≤ 500*b*(T+1) at h1
  change _ ≤ 3000000*b*(T+1) at h2
  change _ ≤ 100*b at h3
  have hcap : 3000000*b*(T+1) ≤ H := by
    unfold H hierarchyWidthPolynomial
    exact Nat.mul_le_mul (Nat.mul_le_mul_right b (by decide)) (by omega)
  refine ⟨h1.trans ((Nat.mul_le_mul_right (T+1) (Nat.mul_le_mul_right b (by decide))).trans hcap),
    h2.trans hcap,h3.trans ?_⟩
  exact (Nat.mul_le_mul_right b (by decide : 100 ≤ 3000000)).trans
    ((Nat.le_mul_of_pos_right _ (by omega : 0<T+1)).trans hcap)

end BlockFlow.Impl.Level
