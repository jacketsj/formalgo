import BlockFlow.Impl.CMGGame.LocalReplayData
import BlockFlow.Impl.Level.EnvelopeGuards

/-! Abstract the numerically large common replay guard proof before
instantiating the concrete public rational constants. This avoids
expanding those constants when transporting guard facts to a local
physical frame. -/

namespace BlockFlow.Impl.CMGGame.LocalReplayData
open Engine BlockFlow.Gen BlockFlow.Spec
open BlockFlow.Impl.Projection BlockFlow.Impl.CMGPrep
open BlockFlow.Impl.Level BlockFlow.Approx.Level

structure Guards (w : GameWidth) (φ : ℚ) (n m b : Nat) : Prop where
  select : w.selectBits n m φ ≤ b
  replay : ReplayWords.guardWidth w.capGrid (w.recordGrid φ) w.projectionGrid
    (w.weights m) (w.recordMass m) (m+2*n)
    ((replayGrowth w.capGrid (w.weights m) (w.recordMass m) (m+2*n))^w.rounds)≤b
  matching : matchingWidth w.fair.grid w.capGrid m w.parameterBits w.fair.mass
    (w.weights m) φ≤b

-- Sketch: The concrete public widths satisfy the three guard
-- inequalities simultaneously, with the ratios still abstract.
theorem guards_shared {D M B r q T n m : Nat} {φ ε : ℚ}
    (hD : D≤2^q) (hM : M≤2^q) (hn : n≤B) (hm : m≤B)
    (hT : T≤roundBound B r)
    (hf : RatWidth (beforeFairBits B r q) φ) (he : RatWidth (beforeFairBits B r q) ε) :
    Guards (concreteGameWidth D M B r q T n m φ ε) φ n m (hierarchyWidthPolynomial B r q) := by
  obtain ⟨hr,hs,hm⟩ := @concrete_shared_guard D M B r q T n m φ ε hD hM hn hm hT hf he
  exact ⟨hs,hr,hm⟩

-- Sketch: A transport between abstract width tuples retains every
-- checked field of the guard proof without normalizing the formulas.
theorem Guards.transfer {w v : GameWidth} {φ f : ℚ} {n m b a : Nat}
    (h : Guards w φ n m b) (hw : v=w) (hf : f=φ) (ha : a=b) :
    Guards v f n m a := by
  subst v f a
  exact h

end BlockFlow.Impl.CMGGame.LocalReplayData
