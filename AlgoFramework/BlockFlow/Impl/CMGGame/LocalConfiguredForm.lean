import BlockFlow.Impl.CMGGame.LocalPublicForm
import BlockFlow.Impl.CMGGame.LocalPreparedValid
import BlockFlow.Impl.Level.EnvelopeArithmetic

/-! Public validation of the local frame, using abstract width guard transport. -/
namespace BlockFlow.Impl.CMGGame.LocalReplayData
open Engine Engine.RationalWords BlockFlow.Spec BlockFlow.Gen BlockFlow.Approx
open BlockFlow.Approx.Level BlockFlow.Impl.Level BlockFlow.Impl.Fair
open BlockFlow.Impl.CMGPrep NaturalDegree
open LocalSetupWords BlockFlow.Impl.Projection
variable {n m : Nat} (G : Digraph n m)

/-- Public controls with abstract numerical ratios. -/
def configuredControl (D B r q T depth : Nat) (c : Constants ℚ) : Control :=
  let a := publicCounts B r
  let l := fairInputBits B r q
  (D,T,depth,cmgGrid B r T,2^(hierarchyWidthPolynomial B r q),ConstantsWords.encode c,
    (a.outer,a.residual,a.correction,2^(Trace.fairMassBits l a),2^(PairWords.ScheduleFormula.fairWidth l (fairOverlap B) a)))

def configuredData (D B r q T depth : Nat) (c : Constants ℚ) (u : Fin m → Nat)
    (P : Fin n → Nat) (on : Fin n → Bool) (sh : Shared) (p : Prepared ℚ n) : LocalReplayData n m :=
  ⟨G,configuredControl D B r q T depth c,u,P,on,sh,p,
    concreteGameWidth D (2^q) B r q T n m c.φ c.ε,hierarchyWidthPolynomial B r q,c.φ,c.ε⟩

end BlockFlow.Impl.CMGGame.LocalReplayData
