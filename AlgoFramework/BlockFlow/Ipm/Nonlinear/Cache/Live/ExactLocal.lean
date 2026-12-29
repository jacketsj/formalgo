import BlockFlow.Gen.Curvature.Restrict
import BlockFlow.Block.Certificate
import BlockFlow.Ipm.Nonlinear.Cache.Live.Canonical
import BlockFlow.Ipm.Nonlinear.Words.Runtime.Answer

/-! # Exact local derivative observations for general stored trials
Load blocks inherit their input curvature under the oracle's local
indexing. The flow and slack branches do not use a derivative.
-/
namespace BlockFlow.Ipm.Nonlinear.Cache.Live
open Engine BlockFlow.Spec BlockFlow.Rbcd SaddleSystem BlockSolver
open BlockFlow.Rbcd.Budget BlockFlow.Ipm.Nonlinear.Refine Finset
open BlockFlow.Gen.Curvature

variable {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap : ℕ}
  (c : Call d q overlap) {L : ℝ}

theorem local_curvature (hc : I.SmoothCosts L)
    {l : ℕ} (i : Fin c.saddle.q) (index : Fiber c.saddle i ≃ Fin l)
    (hl : (src c i index).loads=true) :
    CurvatureBound L (localC c i index) := by
  change Oracle.isLoadKey I (Oracle.blockAt (y:=c.s.y) c.hyp c.active.ipm.1.tau_pos.le i)=true at hl
  unfold localC Oracle.localCost
  cases he : Oracle.blockAt (y:=c.s.y) c.hyp c.active.ipm.1.tau_pos.le i with
  | inl e => rw [he] at hl; contradiction
  | inr u =>
    cases u with
    | inl e => rw [he] at hl; contradiction
    | inr B =>
      apply (hc.2 B).restrictCoords
      intro j
      let a := Ipm.Saddle.coordNum I (.inr (.inr j))
      by_cases h : c.saddle.blk a=i
      · exact Or.inr ⟨index ⟨a,h⟩,fun x => dif_pos h⟩
      · exact Or.inl (fun x => dif_neg h)

noncomputable def exactCost {l : ℕ} (i : Fin c.saddle.q)
    (index : Fiber c.saddle i ≃ Fin l) : Oracle.CostCall ℝ l :=
  fun z => pure (costGrad (localC c i index) z)

noncomputable def exactLocal (k : ℕ) : Response c.saddle := fun r v i =>
  let idx := Oracle.fiberIndex c.saddle i
  observedAt c k i idx (storedTolerance c k) r (Data.canonical c.saddle)
    (State.canonical c.saddle r v) (exactCost c i idx)

theorem exactLocal_grouped (hc : I.SmoothCosts L) (k : ℕ) (hk : BlockWidth I k) :
    GroupedImplementation c k (storedTolerance c k) (exactLocal c k) := by
  intro r v _ _ i
  let idx := Oracle.fiberIndex c.saddle i
  refine ⟨_,idx,_,_,exactCost c i idx,Data.canonical_rep c.saddle,
    State.canonical_rep c.saddle r v,rfl,?_⟩
  intro hl _
  have hcurv := local_curvature c hc i idx hl
  refine ⟨⟨L,hcurv⟩,?_⟩
  intro x _ _ z j
  have hz : z ∈ posOrthant := Oracle.movedValues_pos _ _
    (Oracle.source_base_pos c.hyp c.active.ipm.1.tau_pos.le i idx)
  change |costGrad (localC c i idx) z j - costGrad (localC c i idx) z j| * z j ≤ _
  rw [sub_self,abs_zero,zero_mul]
  exact mul_nonneg (probeAccuracyAt_bounds c k i idx _ (storedTolerance_pos c k hk) r v).1.le
    (hcurv.2.2.1 z hz)

end BlockFlow.Ipm.Nonlinear.Cache.Live
