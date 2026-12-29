import BlockFlow.Algo.IndexedRefine
import BlockFlow.Impl.BuildDataCost
import BlockFlow.Impl.Point.Volume
import BlockFlow.Spec.ExactFee
import BlockFlow.Ipm.Driver.LinearCallWork
import Engine.AllowancePost

/-!
# Charging the whole scalar refinement method

D12. The solver consumes the actual output of the builder. Its sparse
budget relies on the representation invariant, so the bound is proved
after linking to exact replies. All scalar fees originate in the
opaque methods, including unsuccessful retry tapes. Structural
traversals, the cut oracle and compilation are separate charges.
-/

namespace BlockFlow.Ipm.Driver

open Engine BlockFlow.Spec BlockFlow.Impl BlockFlow.Algo BlockFlow.Ipm.Saddle
  BlockFlow.Ipm.Loop BlockFlow.Gen.CutCoords

variable {I : BlockInstance}

/-- Common scalar allowance for either building or updating. -/
def frameCost (I : BlockInstance) (d : ℕ) : ℕ :=
  100 * (I.n + I.m + I.J + I.K + 1) + 20 * (d * (2 * I.n + 5 * I.m)) + 4 * I.m + I.J

-- Sketch: Apply the overlap theorem to the actual incidence volume
-- in the L3a and L3d charges.
theorem frame_within {X : I.Coord → ℝ} {y : I.Row → ℝ} {st : I.Stage} {w : Fin I.J → ℝ}
    {α h μ : ℝ} {cuts : List (Finset (Fin (I.n + I.m)))} {d : ℕ}
    {x : IpmIn ℝ I.n I.m I.J cuts.length I.K} (hx : x.Rep I X y st w cuts α h μ)
    (hd : Overlap cuts d) (hCost : ℕ) :
    (buildDataM x).Within (opFee hCost) (frameCost I d) ∧
      ∀ r v, (newPointM x r v).Within (opFee hCost) (frameCost I d) := by
  obtain ⟨hi, hm, hv⟩ := Point.represented_sizes hx hd
  unfold Point.volume at hv
  unfold frameCost
  constructor
  · exact (buildDataM_within x hCost).mono (by omega)
  · exact fun r v => (newPointM_within x r v hCost).mono (by omega)

namespace LinearCallInput

variable {s : IpmState I} {w : Fin I.J → ℝ} {L ε : ℝ} {hτ : 0 ≤ s.st.tau}
  (c : LinearCallInput s w L ε hτ)

/-- All scalar operations after the trim and oracle response. -/
noncomputable def refineCost (retries hCost : ℕ) : ℕ :=
  2 * frameCost I c.overlap + c.solveCost retries hCost

/-- Specialize to the actual chosen plan and explicit input layout. -/
noncomputable def refine (x : IpmIn ℝ I.n I.m I.J c.cuts.length I.K)
    (gs : List c.plan.Trial) : Method OpR (Option (IpmPoint ℝ I.n I.m I.J)) :=
  (indexedRefine c.saddle rfl rfl rfl x c.plan.η c.plan.B' c.plan.Bcut
    c.plan.D c.plan.nUp c.plan.nDown c.plan.nBis c.plan.K gs).link exact

-- Sketch: The builder's postcondition supplies the representation
-- needed for solveM_tape_within. Charge the final point update only
-- on the success branch, and reserve the same envelope on failure.
theorem refine_within (x : IpmIn ℝ I.n I.m I.J c.cuts.length I.K)
    (hx : x.Rep I (trimState s c.lam).X s.y s.st w c.cuts c.params.alpha c.params.h c.params.mu)
    (retries hCost : ℕ) {gs : List c.plan.Trial} (hgs : gs ∈ (c.plan.tape retries).support) :
    (c.refine x gs).Within (opFee hCost) (c.refineCost retries hCost) := by
  obtain ⟨hb, hp⟩ := frame_within hx c.sparse.overlap hCost
  have post := buildDataM_rep I (trimState s c.lam).X s.y s.st w c.cuts c.hyp hτ x hx
  have hs : c.saddle.RowSupport (2 * c.overlap + 1) :=
    (system_rowSupport s.y s.st c.hyp hτ c.sparse.overlap).reindexE
      ((Fintype.equivFin I.Coord).symm.trans (numC I))
      ((Fintype.equivFin (Fin c.cuts.length ⊕ Fin I.J)).symm.trans (numP I c.cuts.length))
      ((Fintype.equivFin (Fin I.m ⊕ Fin I.m ⊕ Fin I.K)).symm.trans (numB I))
  rw [refine, indexedRefine_eq, refineStepM, Method.link_bind]
  refine Method.Within.mono ((link_exact_within hb).bind_ensures post
    (m := c.solveCost retries hCost + frameCost I c.overlap) ?_) (by unfold refineCost; omega)
  intro out hout
  rw [Method.link_bind]
  have hw := solveM_tape_within c.saddle out.1 hout.1 hs out.2 x.h c.plan retries hCost hgs
  refine (link_exact_within hw).bind ?_
  rintro (_ | ⟨r, v⟩)
  · exact Method.within_pure _ _
  · rw [Method.link_bind]
    exact (link_exact_within (hp r v)).bind (m := 0) fun _ => Method.within_pure _ _

end LinearCallInput
end BlockFlow.Ipm.Driver
