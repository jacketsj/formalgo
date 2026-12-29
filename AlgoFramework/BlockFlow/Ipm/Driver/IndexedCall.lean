import BlockFlow.Algo.SparseRefine
import BlockFlow.Impl.Build.Size
import BlockFlow.Ipm.Driver.RefineWork

/-!
# The indexed refinement at a linear driver call

D29. Use indexed assembly and reconstruction on both sides of the
retrying solver. Scalar requests are unchanged. Bound separately
the actual row and column records that the solver receives.
-/

namespace BlockFlow.Ipm.Driver.LinearCallInput

open Engine BlockFlow.Spec BlockFlow.Impl BlockFlow.Algo BlockFlow.Ipm.Saddle
  BlockFlow.Ipm.Loop

variable {I : BlockInstance} {s : IpmState I} {w : Fin I.J → ℝ}
  {L ε : ℝ} {hτ : 0 ≤ s.st.tau} (c : LinearCallInput s w L ε hτ)
  (x : IpmIn ℝ I.n I.m I.J c.cuts.length I.K)

/-- Execute the two indexed transformations around the solver. -/
noncomputable def indexed (gs : List c.plan.Trial) : Method OpR (Option (IpmPoint ℝ I.n I.m I.J)) :=
  (sparseRefine c.saddle rfl rfl rfl x c.plan.η c.plan.B' c.plan.Bcut
    c.plan.D c.plan.nUp c.plan.nDown c.plan.nBis c.plan.K gs).link exact

-- Sketch: Both implementations refine the same sequence of requests.
theorem indexed_eq (gs : List c.plan.Trial) : c.indexed x gs = c.refine x gs := by
  rw [indexed, refine, sparseRefine_eq, indexedRefine_eq]

variable (hx : x.Rep I (trimState s c.lam).X s.y s.st w c.cuts
    c.params.alpha c.params.h c.params.mu)

include hx

-- Sketch: Reuse the scalar theorem at the actual retry tape.
theorem indexed_within (retries hCost : ℕ) {gs : List c.plan.Trial}
    (hgs : gs ∈ (c.plan.tape retries).support) :
    (c.indexed x gs).Within (opFee hCost) (c.refineCost retries hCost) := by
  rw [indexed_eq]
  exact c.refine_within x hx retries hCost hgs

-- Sketch: Charge payload by actual incidence volume, then use cut
-- overlap. Bound empty head slots separately via nonemptiness.
theorem indexed_size :
    (Build.data x).Ensures (fun out =>
      Build.records out.1 + c.cuts.length ≤
        c.overlap * (9 * I.n + 21 * I.m) + 2 * I.m + 2 * I.J) := by
  have hv := (Point.represented_sizes hx c.sparse.overlap).2.2
  have hl := c.sparse.overlap.length_le c.sparse.nonempty
  refine (Build.data_size x).weaken ?_
  intro out h
  unfold Build.capacity at h
  rw [show c.overlap * (9 * I.n + 21 * I.m) =
    4 * (c.overlap * (2 * I.n + 5 * I.m)) + c.overlap * (I.n + I.m) by ring]
  omega

end BlockFlow.Ipm.Driver.LinearCallInput
