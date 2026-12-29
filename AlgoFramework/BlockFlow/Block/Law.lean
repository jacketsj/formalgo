import BlockFlow.Ipm.Nonlinear.Refine.Rounded
import BlockFlow.Ipm.Nonlinear.Certified
import BlockFlow.Rbcd.BlockSolver.Arithmetic.Service

/-! # The randomized block-flow law

The hierarchy is sampled at the weights of the current iterate. Each
saddle trial uses a bounded number of independent coordinate draws and
finite-precision ellipsoid updates for the selected blocks.
-/
namespace BlockFlow.Block

open Ipm.Nonlinear Ipm.Nonlinear.Refine Ipm.Driver
open Rbcd Rbcd.BlockSolver Rbcd.Ellipsoid.Solver.Dense

-- Sketch: The two auxiliary coordinates do not affect the width
-- used to sample the original blocks.
theorem width (I : BlockInstance) : BlockWidth I (max 1 I.arity) :=
  ⟨le_max_left _ _, fun b => le_trans
    (Finset.le_sup (f := fun B => (Finset.univ.filter fun j => I.block j = B).card)
      (Finset.mem_univ b)) (le_max_right _ _)⟩

/-- Mathematical evaluation of the block component of F. The
arithmetic service prices this oracle separately. -/
noncomputable def blockMap (S : SaddleSystem) (i : Fin S.q) : Arithmetic.BlockCall S i ℝ :=
  fun z => pure fun c => S.F (fun a => if h : S.blk a = i then z ⟨a,h⟩ else 0) c.val

theorem blockMap_spec (S : SaddleSystem) (i : Fin S.q) :
    Arithmetic.FSpec S i (blockMap S i) := by
  intro x
  rfl

/-- The domain scan and residual arithmetic use the same block numbering. -/
noncomputable def services (S : SaddleSystem) : Services S := fun r v i =>
  Arithmetic.implementation S i r v (blockMap S i) (blockMap_spec S i)

variable {I : BlockInstance} (d : Problem I) (a : ℕ)

/-- Allocate all error probabilities using the same input scale. -/
noncomputable def backend : d.Backend a :=
  roundedBackend d _ _ _ _ (width I) (fun c => services c.saddle)

noncomputable def law := d.solve (backend d a)

-- Sketch: Failure is contained in the complement of the certified event.
theorem failure : law d a none ≤ ENNReal.ofReal (1 / d.R ^ a) := by
  rw [← PMF.toOuterMeasure_apply_singleton]
  refine le_trans ((law d a).toOuterMeasure.mono ?_) (d.solve_certified_almost (backend d a))
  rintro x (rfl : x = none)
  simp

theorem certified {out : ExitResult I} (ho : some out ∈ (law d a).support) :
    I.Certified d.ε d.δ out.flow out.price :=
  d.solve_certified (backend d a) ho

end BlockFlow.Block
