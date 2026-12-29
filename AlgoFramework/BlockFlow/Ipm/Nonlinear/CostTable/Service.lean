import BlockFlow.Ipm.Nonlinear.CostTable.Observation
import BlockFlow.Ipm.Nonlinear.CostTable.Work

/-! # Exact full value and gradient provider

On positive local inputs each block service is required to return
its original local value and gradient. The sparse observation
and the local gradient identity then establish exact semantics
of the complete provider at every positive differentiable point.
The proof is independent of whether twice differentiability
holds at the recorded point. -/
namespace BlockFlow.Ipm.Nonlinear.CostTable
open Engine BlockFlow.Spec BlockFlow.Gen.BinaryRounding Gen.Curvature Finset

variable (I : BlockInstance) {L : Layout I.J I.K} (h : Valid L I.block)
  (ranks : Vector Nat I.J) (hr : RankRep L ranks) (calls : Calls L ℝ)

def LocalSpec : Prop :=
  ∀ B u,(∀ l,0 < u l) →
    let out := (evalExact (calls B u)).value
    out.1=localCost I h ranks hr B u ∧ ∀ l,vectorFn out.2 l=costGrad (localCost I h ranks hr B) u l

-- Sketch: The sparse traversal sums exactly one local value per
-- block and writes all selected gradient entries. Cost locality
-- identifies the values with the original summands. Local
-- differentiability and the coordinate-line theorem identify
-- each selected gradient entry with the total-cost gradient.
theorem fullM_correct (hc : LocalSpec I h ranks hr calls) (x : Fin I.J→ℝ)
    (hx : ∀ j,0 < x j) (hd : DifferentiableAt ℝ I.totalCost x) :
    evalExact (fullM L calls x)=(I.totalCost x,costGrad I.totalCost x) := by
  obtain ⟨hv,hg⟩ := fullM_observe h calls x
  have hlocal (B : Fin I.K) := hc B (extract L B x) (fun l=>hx (slot L B l))
  apply Prod.ext
  · rw [hv]
    unfold BlockInstance.totalCost
    apply sum_congr rfl
    intro B _
    exact (hlocal B).1.trans (localCost_extract I h ranks hr B x)
  · funext j
    obtain ⟨l,hl⟩ := h.covers j
    calc
      _ = (evalExact (fullM L calls x)).2 (slot L (I.block j) l) := congrArg _ hl.symm
      _ = vectorFn (observed calls x (I.block j)).2 l := hg (I.block j) l
      _ = costGrad (localCost I h ranks hr (I.block j)) (extract L (I.block j) x) l := (hlocal _).2 l
      _ = costGrad I.totalCost x (slot L (I.block j) l) := local_gradient I h ranks hr _ _ hd l
      _ = _ := congrArg _ hl

/-- Same callback on the actual curvature domain. Only first
order differentiability at positive points is used above. -/
theorem fullM_curvature (hc : LocalSpec I h ranks hr calls) {D : ℝ}
    (hcurv : CurvatureBound D I.totalCost) (x : Fin I.J→ℝ) (hx : ∀ j,0 < x j) :
    evalExact (fullM L calls x)=(I.totalCost x,costGrad I.totalCost x) :=
  fullM_correct I h ranks hr calls hc x hx (hasFDerivAt_of_mem_posOrthant hcurv hx).differentiableAt

end BlockFlow.Ipm.Nonlinear.CostTable
