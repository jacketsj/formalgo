import BlockFlow.MaxFlow.Online.BinaryLaw

/-!
# Independent contracts for the two remaining numerical services

A hierarchy implementation may choose any order within a row. Its
success event supplies a sparse family for the actual split weights.
The settings contract applies conditionally to each such family.
Neither side depends on the distribution or internal code of the other.
-/

namespace BlockFlow.Impl.Sampling

open Engine BlockFlow.Spec BlockFlow.Gen BlockFlow.Gen.Curvature
  BlockFlow.Ipm.Driver BlockFlow.Ipm.Loop BlockFlow.Ipm.PriceRep
  BlockFlow.Approx.Level BlockFlow.Impl.Runtime BlockFlow.Impl.Stage
  BlockFlow.Impl.Online BlockFlow.MaxFlow
open scoped ENNReal

/-- The observed vector lists each vertex of its indexed cut once. -/
def GoodFamily (a : ℕ) (r : Request ℝ) (y : Option (Family (r.n + r.m))) : Prop :=
  ∃ (cuts : List (Finset (Fin (r.n + r.m))))
    (xs : Vector (List (Fin (r.n + r.m))) cuts.length),
    y = some ⟨cuts.length, xs⟩ ∧ Layout.Rows cuts xs ∧
      CutCoords.SparseGuarantee (splitGraph r.graph) r.weights cuts
        (qualityBound (Online.bound r.ell) (gameExponent (a + 1)))
        (levelCountBound (Online.bound r.ell))

/-- The graph provider is constrained only at live request sizes
and weights. A bad draw need not be identified at runtime. -/
def FamiliesOK (a : ℕ)
    (generateRows : ∀ r : Request ℝ, PMF (Option (Family (r.n + r.m)))) : Prop :=
  ∀ r, Envelope r.weights (r.n + r.m) (Online.bound r.ell) (((2 : ℝ) ^ r.ell) ^ 25) →
    Almost (generateRows r) (GoodFamily a r)
      (ENNReal.ofReal (1 / ((Online.bound r.ell : ℝ) + 1) ^ (a + 1)))

/-- The controlled solver succeeds on any well represented good
family. It may use any settings that fit both prepaid limits. -/
def SettingsOK (a : ℕ) (get : Shape → Settings ℝ) : Prop :=
  ∀ (P : Input) (F : ℕ) (hF : F ≤ P.capSum) (hcap : ∀ e, 0 < P.cap e),
    let I := P.reduced F hcap
    let d := P.thresholdProblem F hF hcap
    ∀ (hCost budget limit : ℕ), d.refinementAllowance a hCost ≤ (budget : ℝ) →
      budget * pairBits a (scaleBits d.R) ≤ limit →
    ∀ (p : Phase) (r : ℕ) (s : IpmState I),
      ActiveInv d.schedule (costGrad I.totalCost) d.ε p (r + 1) s →
    ∀ (cuts : List (Finset (Fin (I.n + I.m))))
      (xs : Vector (List (Fin (I.n + I.m))) cuts.length), Layout.Rows cuts xs →
      CutCoords.SparseGuarantee (splitGraph I.G)
        (splitWeights I (trimState s (d.multipliers s)).X) cuts (cutQuality d.R a)
        (cutOverlap d.R) →
      Almost (Kernel.guarded limit (chosenRetries d.R a) ⟨cuts.length, xs⟩
        (get ⟨I.m, scaleBits d.R, r + 1, cuts.length⟩))
        (fun u => d.Improved s (evalExact (limited d.context (view s) hCost budget d.depth u)))
        (ENNReal.ofReal ((1 / 4 : ℝ) ^ chosenRetries d.R a))

end BlockFlow.Impl.Sampling
