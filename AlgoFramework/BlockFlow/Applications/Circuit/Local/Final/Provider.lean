import BlockFlow.Applications.Circuit.Local.Final.Block
import BlockFlow.Ipm.Nonlinear.Words.Runtime.PrimalResidual

/-! # Assemble the absolute F estimates in saddle order

Evaluate each original local cost block once in the stored local
layout. The flow and slack entries use their derivative-free block
formula. The complete estimate is then truncated to the trial grid. -/
namespace BlockFlow.Applications.Circuit.Local.Final
open Engine Engine.FixedGrid Engine.FixedGrid.Storage BlockFlow.Spec
open BlockFlow.Ipm.Nonlinear BlockFlow.Ipm.Nonlinear.CostTable
open BlockFlow.Ipm.Nonlinear.Cache.Live BlockFlow.Ipm.Nonlinear.Words.Runtime
open Rbcd Rbcd.BlockSolver Rbcd.Budget BlockFlow.Ipm.Nonlinear.Refine
open BlockFlow.Ipm.Nonlinear.Cap.Stored

set_option maxHeartbeats 1000000
set_option maxRecDepth 2048

variable {n m J K : ℕ} (P : Partition m J K) (N : Network n m)
  (C : ∀ B,BlockCost P.block B) (p : Prepared P.block C)
  {d : Problem (problem P N C)} {q : ℝ} {overlap : ℕ} (c : Call d q overlap)

/-- The original block key determines the queried load fiber. -/
noncomputable def loadFiber (B : Fin K) (a : Fin c.saddle.N)
    (ha : Oracle.blockAt (y:=c.s.y) c.hyp c.active.ipm.1.tau_pos.le (c.saddle.blk a)=.inr (.inr B)) :
    Fiber c.saddle (liveBlock P N C c B) := ⟨a,by
  apply (Ipm.Saddle.blockNum _).symm.injective
  change Oracle.blockAt (y:=c.s.y) c.hyp c.active.ipm.1.tau_pos.le (c.saddle.blk a)=
    Oracle.blockAt (y:=c.s.y) c.hyp c.active.ipm.1.tau_pos.le
      (loadBlock (y:=c.s.y) c.hyp c.active.ipm.1.tau_pos.le B)
  rw [ha,loadBlock_at]⟩

/-- Each load block's output is a local list in the prepared row order. -/
noncomputable def loadTable (Q : Nat) (ε : ℝ) (r : Fin c.saddle.N→ℝ) : Vector (List ℝ) K :=
  Vector.ofFn (fun B=>List.ofFn (loadEstimate P N C p c Q ε B r))

noncomputable def linearEstimate (r : Fin c.saddle.N→ℝ) (a : Fin c.saddle.N) : ℝ :=
  let i := c.saddle.blk a
  let index := Oracle.fiberIndex c.saddle i
  blockEstimate c i index (fun _=>pure fun _=>0) r (index ⟨a,rfl⟩)

/-- Restore the original saddle-coordinate order using the indexed
load table and the singleton flow/slack formulas. -/
noncomputable def estimate (Q : Nat) (ε : ℝ) (r : Fin c.saddle.N→ℝ) : Fin c.saddle.N→ℝ :=
  let table := loadTable P N C p c Q ε r
  fun a => match ha : Oracle.blockAt (y:=c.s.y) c.hyp c.active.ipm.1.tau_pos.le (c.saddle.blk a) with
  | .inr (.inr B) =>
    let slot := liveIndex P N C p c B (loadFiber P N C c B a ha)
    table[B.val].getD slot.val 0
  | _ => linearEstimate P N C c r a

-- Sketch: the original flow/slack key has no selected load
-- derivative. Its block formula gives exactly the retained F component.
theorem linearEstimate_exact (r : Fin c.saddle.N→ℝ) (a : Fin c.saddle.N)
    (ha : Oracle.isLoadKey _ (Oracle.blockAt (y:=c.s.y) c.hyp c.active.ipm.1.tau_pos.le (c.saddle.blk a))=false) :
    linearEstimate P N C c r a=c.saddle.F r a := by
  exact blockEstimate_nonload c (c.saddle.blk a) _ ha r ⟨a,rfl⟩

-- Sketch: the original block key selects the prepared circuit and
-- its local slot. Reindex the local absolute error; the other two
-- constructors have exactly zero error.
theorem estimate_error (Q : Nat) (ε : ℝ) (r : Fin c.saddle.N→ℝ)
    (hQ : 1≤Q) (hn : ∀ B, (C B).circuit.size≤Q)
    (hdegree : ∀ B (j : Fin (C B).circuit.size), (C B).circuit.dag.degrees[j.val]≤Q)
    (hε : 0<ε) (a : Fin c.saddle.N) : |estimate P N C p c Q ε r a-c.saddle.F r a|≤ε := by
  unfold estimate
  dsimp only
  split
  · rename_i B ha
    let f := loadFiber P N C c B a ha
    let j := liveIndex P N C p c B f
    have he : (loadTable P N C p c Q ε r)[B.val].getD j.val 0 =
        loadEstimate P N C p c Q ε B r j := by
      have ht : (loadTable P N C p c Q ε r)[B.val] =
          List.ofFn (loadEstimate P N C p c Q ε B r) := by
        exact Vector.getElem_ofFn _
      calc
        _ = (List.ofFn (loadEstimate P N C p c Q ε B r)).getD j.val 0 :=
          congrArg (fun xs : List ℝ=>xs.getD j.val 0) ht
        _ = _ := by
          rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by simp),
            Option.getD_some,List.getElem_ofFn]
    change |(loadTable P N C p c Q ε r)[B.val].getD j.val 0-c.saddle.F r a|≤ε
    rw [he]
    exact loadEstimate_error P N C p c Q ε B r hQ (hn B) (hdegree B) hε f
  · rename_i hkey
    have ha : Oracle.isLoadKey _ (Oracle.blockAt (y:=c.s.y) c.hyp c.active.ipm.1.tau_pos.le
      (c.saddle.blk a))=false := by
      cases he : Oracle.blockAt (y:=c.s.y) c.hyp c.active.ipm.1.tau_pos.le (c.saddle.blk a) with
      | inl => rfl
      | inr key =>
        cases key with
        | inl => rfl
        | inr B => exact (hkey B he).elim
    rw [linearEstimate_exact P N C c r a ha,sub_self,abs_zero]
    exact hε.le

variable {D T : Nat} {t : Trial c.saddle D T}

/-- The ordinary-grid final F provider, with the approximation
tolerance selected independently of the grid truncation. -/
noncomputable def provider (Q grid : Nat) (ε : ℝ) : FinalCheck.Provider :=
  fun z=>List.ofFn (fun a=>truncateReal grid
    (estimate P N C p c Q ε (observe c.saddle grid z).1 a))

-- Sketch: combine the local derivative estimate with a single
-- ordinary-grid truncation. The proof requires no guard margin or
-- exact rational representation at arbitrary continuous probes.
theorem provider_accurate (Q grid : Nat) (ε : ℝ)
    {pr : Precision t} {layout : BlockFlow.Ipm.Nonlinear.Words.Runtime.Layout}
    (hQ : 1≤Q) (hn : ∀ B, (C B).circuit.size≤Q)
    (hdegree : ∀ B (j : Fin (C B).circuit.size), (C B).circuit.dag.degrees[j.val]≤Q)
    (hε : 0<ε) (hgrid : 0<grid)
    (hbudget : ε+1/(grid:ℝ)≤FinalCheck.toleranceHalf t/2) :
    FinalCheck.FAccurate pr grid layout (provider P N C p c Q grid ε) := by
  intro z _ _
  refine ⟨by simp [provider],fun a=>?_⟩
  let r := (observe c.saddle grid z).1
  let F := estimate P N C p c Q ε r a
  have he : Storage.read (provider P N C p c Q grid ε z) a.val=truncateReal grid F := by
    unfold provider Storage.read Engine.Coordinates.read
    rw [List.getElem?_eq_getElem (by simp),List.getElem_ofFn,Option.getD_some]
  rw [he]
  apply le_trans (abs_sub_le _ F _)
  exact (add_le_add (truncateReal_bound hgrid F).2.le
    (estimate_error P N C p c Q ε r hQ hn hdegree hε a)).trans (by linarith)

-- Sketch: the existing primal-grid requirement allocates much more
-- than one final grid unit. Reserve a quarter of the half-tolerance
-- for the adaptive circuit error and another quarter for truncation.
theorem provider_accurate_budget (Q grid : Nat) (ε : ℝ) (hε : 0<ε)
    (hsmall : ε≤FinalCheck.toleranceHalf t/4) (hs : 2^t.sampleBits≤grid)
    (hres : 2^t.primalResidualBits≤grid) {layout : BlockFlow.Ipm.Nonlinear.Words.Runtime.Layout}
    (hQ : 1≤Q) (hn : ∀ B, (C B).circuit.size≤Q)
    (hdegree : ∀ B (j : Fin (C B).circuit.size), (C B).circuit.dag.degrees[j.val]≤Q) :
    FinalCheck.FAccurate (t.grid grid hs) grid layout
      (provider P N C p c Q grid ε) := by
  have hM : 1≤(t.grid grid hs).M := by
    have h := (t.grid grid hs).cover
    unfold cutoff at h
    linarith [t.initial.one_le]
  have hgrid := Nat.one_le_two_pow.trans hs
  have hb := primal_residual_budget_grid t hs hres
  have hδ : 0≤1/(grid:ℝ) := by positivity
  have hδM : 1/(grid:ℝ)≤(t.grid grid hs).M*(1/(grid:ℝ)) := by
    simpa using mul_le_mul_of_nonneg_right hM hδ
  have htol : 0<FinalCheck.toleranceHalf t := by
    unfold FinalCheck.toleranceHalf slack
    have := t.budget.target
    have := t.region.lip_nonneg
    have := t.hs
    positivity
  apply provider_accurate P N C p c Q grid _ hQ hn hdegree hε hgrid
  linarith only [hδM,hb,htol,hsmall]


-- Sketch: specialize the budget theorem at the quarter tolerance.
theorem provider_accurate_grid (Q grid : Nat) (hs : 2^t.sampleBits≤grid)
    (hres : 2^t.primalResidualBits≤grid) {layout : BlockFlow.Ipm.Nonlinear.Words.Runtime.Layout}
    (hQ : 1≤Q) (hn : ∀ B, (C B).circuit.size≤Q)
    (hdegree : ∀ B (j : Fin (C B).circuit.size), (C B).circuit.dag.degrees[j.val]≤Q) :
    FinalCheck.FAccurate (t.grid grid hs) grid layout
      (provider P N C p c Q grid (FinalCheck.toleranceHalf t/4)) := by
  have htol : 0<FinalCheck.toleranceHalf t := by
    unfold FinalCheck.toleranceHalf slack
    have := t.budget.target
    have := t.region.lip_nonneg
    have := t.hs
    positivity
  exact provider_accurate_budget P N C p c Q grid _ (by positivity) le_rfl hs hres hQ hn hdegree

end BlockFlow.Applications.Circuit.Local.Final
