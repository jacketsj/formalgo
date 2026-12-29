import BlockFlow.Block.Components.Instance
import BlockFlow.Ipm.Nonlinear.Tape.Installed.Public

set_option linter.all false

/-! # Input and output of randomized block-convex flow

The edges of a directed graph carry real flows. A group load sums
positive multiples of the flows above their lower bounds. Each block
contributes a convex cost depending only on its groups.

See `BlockFlow.Core.Problem` for the conservation equations and
`BlockFlow.Block.Certificate` for the lower bound computed from prices.
-/
namespace Formalgo.Algorithms.BlockConvexFlow

open BlockFlow Ipm.Nonlinear.Tape.Installed

/-- The assumptions on a solve. The starting flow is supplied by the caller. -/
structure Valid (I : BlockInstance) (f₀ : Fin I.m → ℝ) (L ε δ : ℝ) : Prop where
  start : I.StrictlyFeasible f₀
  smooth : I.SmoothCosts L
  relative : 0 < ε ∧ ε ≤ 1
  additive : 0 < δ

variable {I : BlockInstance} {f₀ : Fin I.m → ℝ} {L ε δ : ℝ}

noncomputable def Valid.problem (h : Valid I f₀ L ε δ) (hm : 1 ≤ I.m) :
    Ipm.Nonlinear.Problem (I.join f₀) :=
  BlockInstance.joinProblem h.start h.smooth hm h.relative h.additive

/-- The output is a flow and vertex prices, or failure. The exponent
a controls both the number of retries and the cut sampler. The
solver checks numerical budgets and the final certificate. It uses
sampled cuts directly, without testing their approximation quality. -/
noncomputable def solve (h : Valid I f₀ L ε δ) (a : ℕ) :
    PMF (Option (Ipm.Driver.ExitResult I)) :=
  if hm : 1 ≤ I.m then
    (solveLaw (source (h.problem hm) a)).map (Option.map (I.restore f₀))
  else PMF.pure (some ⟨f₀, 0⟩)

theorem map_none {α β : Type} (p : PMF (Option α)) (g : α → β) :
    p.map (Option.map g) none = p none := by
  rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply,
    ← PMF.toOuterMeasure_apply_singleton p]
  congr 1
  ext x
  cases x <;> simp

theorem solve_none (h : Valid I f₀ L ε δ) (a : ℕ) :
    solve h a none ≤ ENNReal.ofReal (1 / max 2 (I.R f₀ L ε δ) ^ a) := by
  unfold solve
  split
  · rw [map_none]
    exact solveLaw_failure (source (h.problem ‹_›) a)
  · simp

-- Sketch: Restore a certificate on the original graph, or use
-- the unique edge vector directly when there are no edges.
theorem solve_certified (h : Valid I f₀ L ε δ) (a : ℕ)
    {out} (ho : some out ∈ (solve h a).support) :
    I.Certified ε δ out.flow out.price := by
  unfold solve at ho
  split at ho
  next hm =>
    rw [PMF.support_map] at ho
    obtain ⟨_ | r,hr,he⟩ := ho
    · contradiction
    cases Option.some.inj he
    let d := h.problem hm
    rw [← installedTape_boolLaw a d (installedBudget a d) le_rfl, PMF.support_map] at hr
    obtain ⟨xs,_,he⟩ := hr
    exact BlockInstance.restore_certified h.start (installedTape_certified a d _ _ he)
  next hm =>
    simp only [PMF.support_pure, Set.mem_singleton_iff, Option.some.injEq] at ho
    subst out
    exact BlockInstance.empty_certified h.start hm h.relative.1 h.additive

end Formalgo.Algorithms.BlockConvexFlow
