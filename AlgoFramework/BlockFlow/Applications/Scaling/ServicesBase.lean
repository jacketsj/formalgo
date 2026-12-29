import BlockFlow.Applications.Scaling.Services

/-! # Reuse an adaptive base-cost provider

A base family already has the closed-orthant cost obligations
needed to instantiate a block problem. A prepared adaptive
provider for that base problem can be reused in the high-power
service without rebuilding its sparse layout or changing its
arithmetic methods.
-/
namespace BlockFlow.Applications.Scaling.Services

open Engine BlockFlow.Spec
open Piecewise Piecewise.Arithmetic
open BlockFlow.Ipm.Nonlinear.CostTable BlockFlow.Ipm.Nonlinear.Adaptive

variable {n m J K : Nat} {P : Partition m J K} (F : BaseFamily P) (N : Network n m)

/-- The unscaled base instance, on the same graph and partition. -/
def baseProblem : BlockInstance :=
  P.problem N F.value F.local_cost F.nonneg F.convex F.continuous

/-- Retain an existing adaptive provider's actual layout, ranks
and callbacks. The two correctness contracts differ only in
the way they state the local gradient equality. -/
def BaseCosts.ofAdaptive (c : Costs (baseProblem F N)) : BaseCosts F where
  layout := c.layout
  valid := c.valid
  ranks := c.ranks
  ranked := c.ranked
  calls := c.calls
  correct := by
    intro B u hu
    obtain ⟨hv,hg⟩ := c.correct B u hu
    exact ⟨hv,funext hg⟩

theorem BaseCosts.ofAdaptive_priced (c : Costs (baseProblem F N)) (hCost T : Nat)
    (h : c.Priced hCost T) : (BaseCosts.ofAdaptive F N c).Priced hCost T := h

/-- Conversely the same base oracle can be passed to the
adaptive engine for the unscaled base problem. -/
def BaseCosts.toAdaptive (c : BaseCosts F) : Costs (baseProblem F N) where
  layout := c.layout
  valid := c.valid
  ranks := c.ranks
  ranked := c.ranked
  calls := c.calls
  correct := by
    intro B u hu
    obtain ⟨hv,hg⟩ := c.correct B u hu
    exact ⟨hv,fun l=>congrFun hg l⟩

theorem BaseCosts.toAdaptive_priced (c : BaseCosts F) (hCost T : Nat)
    (h : c.Priced hCost T) : (BaseCosts.toAdaptive F N c).Priced hCost T := h

end BlockFlow.Applications.Scaling.Services
