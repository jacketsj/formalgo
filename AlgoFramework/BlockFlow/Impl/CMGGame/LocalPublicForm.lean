import BlockFlow.Impl.CMGGame.LocalReplayData
import BlockFlow.Impl.Level.ConstantsWords
import BlockFlow.Impl.Level.RationalConcreteEnvelope
import BlockFlow.Impl.Fair.PairWords.ScheduleFormula

/-! Specialize the exact local replay data to the original public
level schedule. This proof uses only the prepared source arrays,
their shared capacity grid and the public numerical envelopes. -/

namespace BlockFlow.Impl.CMGGame.LocalReplayData
open Engine Engine.RationalWords BlockFlow.Spec BlockFlow.Gen BlockFlow.Approx
open BlockFlow.Approx.Level BlockFlow.Impl.Level BlockFlow.Impl.Fair
open BlockFlow.Impl.CMGPrep NaturalDegree
open LocalSetupWords BlockFlow.Impl.Projection

/-- Local controls after refreshing the current prefix constants. -/
def publicControl (D B r q T depth L : Nat) : Control :=
  let a := publicCounts B r
  let l := fairInputBits B r q
  (D,T,depth,cmgGrid B r T,2^(hierarchyWidthPolynomial B r q),
    ConstantsWords.encode (rationalConstants T depth L),
    (a.outer,a.residual,a.correction,2^(Trace.fairMassBits l a),2^(PairWords.ScheduleFormula.fairWidth l (fairOverlap B) a)))

variable {n m : Nat} (G : Digraph n m)

def publicData (D B r q T depth L : Nat) (u : Fin m → Nat) (P : Fin n → Nat) (on : Fin n → Bool)
    (sh : Shared) (p : Prepared ℚ n) : LocalReplayData n m :=
  let c := rationalConstants T depth L
  ⟨G,publicControl D B r q T depth L,u,P,on,sh,p,
    concreteGameWidth D (2^q) B r q T n m c.φ c.ε,hierarchyWidthPolynomial B r q,c.φ,c.ε⟩

end BlockFlow.Impl.CMGGame.LocalReplayData
