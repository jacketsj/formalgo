import BlockFlow.Ipm.Nonlinear.Words.Runtime.MountedFunding
import BlockFlow.Ipm.Nonlinear.Words.Runtime.ExactFundingBound

/-! # The exact F model needs only its supplied computation charge
The canonical F array has the required component accuracy on the
mounted grid. Its live-state magnitude allowance can be chosen as
the mathematical finite-box bound. No external magnitude premise
is needed for this source-level existence theorem. -/
namespace BlockFlow.Ipm.Nonlinear.Words.Runtime.CallSetup.Funding
open Engine Engine.FixedGrid Engine.FixedGrid.Storage
open BlockFlow.Spec BlockFlow.Rbcd SaddleSystem BlockFlow.Ipm.Saddle
open BlockFlow.Rbcd.Budget BlockFlow.Ipm.Nonlinear.Refine
open BlockFlow.Ipm.Nonlinear.Cap.Stored BlockFlow.Ipm.Nonlinear.Cache.Live
open BlockFlow.Ipm.Driver BlockFlow.Impl.Finite BlockFlow.Algo BlockFlow.Gen
open Engine.Independent Engine.Stochastic Finset

variable {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap k : ℕ}
    {c : Call d q overlap} {hk : BlockWidth I k}

/-- Canonical exact F estimate in the already fixed mounted grid. -/
noncomputable def exactEvaluation (c : Call d q overlap) (hk : BlockWidth I k) :
    FinalCheck.Provider :=
  Exact.evaluate c.saddle (denominator c hk)

noncomputable def exactMounted (resp : Response c.saddle)
    (h : GroupedImplementation c k (storedTolerance c k) resp) : Local c hk :=
  Transaction.mounted c hk resp (exactEvaluation c hk) h

theorem exactAccurate (resp : Response c.saddle)
    (h : GroupedImplementation c k (storedTolerance c k) resp) :
    let l := exactMounted (hk:=hk) resp h
    FinalCheck.FAccurate l.precision l.n l.layout (exactEvaluation c hk) := by
  intro l
  exact Exact.accurate l.trial (sample c hk) (residual c hk) l.layout

-- Sketch: the Exact provider satisfies its allocated error on the
-- common grid. The represented stopping norm places the current
-- primal in the finite decoded box used by evaluationBound.
theorem exactFunded (resp : Response c.saddle)
    (h : GroupedImplementation c k (storedTolerance c k) resp)
    (answerWork : Mutable → ℕ → ℕ) (fWork : Mutable → ℕ)
    (A F : ℕ)
    (hA : let l := exactMounted (hk:=hk) resp h
          ∀ z, Valid l.precision l.n l.layout (CacheRep l.precision l.n) z →
            z.1.2.2<l.layout.stop → ∀ i : Fin c.saddle.q, answerWork z i.val≤A)
    (hF : let l := exactMounted (hk:=hk) resp h
          ∀ z, Valid l.precision l.n l.layout (CacheRep l.precision l.n) z →
            z.1.2.2<l.layout.stop → fWork z≤F) :
    let l := exactMounted (hk:=hk) resp h
    Funded (installed resp (exactEvaluation c hk) h (exactAccurate (hk:=hk) resp h))
      (charges l answerWork fWork) (blockFee l A)
      (residualFee l F (Exact.evaluationBound l.trial l.n)) := by
  intro l
  apply funded (hk:=hk) resp (exactEvaluation c hk) h (exactAccurate (hk:=hk) resp h) answerWork fWork A F
    (Exact.evaluationBound l.trial l.n) hA hF
  intro l' z hz hl a
  have ha := Transaction.config l
  have hlive : (∑ u, |(observe c.saddle l.n z).1 u|)+∑ j, |(observe c.saddle l.n z).2 j|<
      cutoff l.trial.U := lt_of_not_ge fun he=>(not_le.mpr hl) ((ha.stopped hz.1.1).mpr he)
  exact Exact.evaluate_bound_live l.trial ha.positive z hlive a

-- Sketch: invoke the source guarantee with the two supplied
-- computation budgets and the canonical finite F magnitude bound.
theorem exactGuarantee (resp : Response c.saddle)
    (h : GroupedImplementation c k (storedTolerance c k) resp)
    (answerWork : Mutable → ℕ → ℕ) (fWork : Mutable → ℕ)
    (A F : ℕ)
    (hA : let l := exactMounted (hk:=hk) resp h
          ∀ z, Valid l.precision l.n l.layout (CacheRep l.precision l.n) z →
            z.1.2.2<l.layout.stop → ∀ i : Fin c.saddle.q, answerWork z i.val≤A)
    (hF : let l := exactMounted (hk:=hk) resp h
          ∀ z, Valid l.precision l.n l.layout (CacheRep l.precision l.n) z →
            z.1.2.2<l.layout.stop → fWork z≤F)
    (r : ℕ) :
    let l := exactMounted (hk:=hk) resp h
    let bill := (installed resp (exactEvaluation c hk) h (exactAccurate (hk:=hk) resp h)).attemptWork
      (blockFee l A) (residualFee l F (Exact.evaluationBound l.trial l.n))
    let ch := charges l answerWork fWork
    (∀ gs : List (Fin (callPlan c k).K → Draw (callPlan c k).D),
      (l.program.charged ch gs).2≤gs.length*bill+1 ∧
      ∀ y,(l.program.charged ch gs).1=some y → Passes c.saddle l.trial.η (observe c.saddle l.n y)) ∧
    Almost ((tapePMF (Law.uniform (Fin (callPlan c k).K → Draw (callPlan c k).D)) (2*r)).map
      (fun gs=>(l.program.charged ch gs).1)) (fun o=>o≠none)
      (ENNReal.ofReal ((1/4:ℝ)^r)) :=
  (exactFunded (hk:=hk) resp h answerWork fWork A F hA hF).guarantee r

end BlockFlow.Ipm.Nonlinear.Words.Runtime.CallSetup.Funding
