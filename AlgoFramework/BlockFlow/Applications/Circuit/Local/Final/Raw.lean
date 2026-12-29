import BlockFlow.Applications.Circuit.Local.Final.Provider
import BlockFlow.Ipm.Nonlinear.Raw.Budget

/-! # Final circuit estimates for raw saddle calls

The finite circuit evaluator requires only the numerical saddle data.
No cut-quality or active-state proof is needed to evaluate the estimate. -/
namespace BlockFlow.Applications.Circuit.Local.Final
open Engine Engine.FixedGrid Engine.FixedGrid.Storage BlockFlow.Spec
open BlockFlow.Ipm.Nonlinear BlockFlow.Ipm.Nonlinear.CostTable
open BlockFlow.Ipm.Nonlinear.Words.Runtime
open BlockFlow.Ipm.Loop
open Rbcd Rbcd.BlockSolver Rbcd.Budget BlockFlow.Ipm.Nonlinear.Refine

set_option maxHeartbeats 1000000
set_option maxRecDepth 2048

variable {n m J K : ℕ} (P : Partition m J K) (N : Network n m)
  (C : ∀ B, BlockCost P.block B)
  (d : Problem (problem P N C)) (a : ℕ)
  {s : IpmState (problem P N C)} (h : Raw.Ready d s) (cs : Raw.Cuts (problem P N C))

local notation "sys" => (Raw.saddle d a h cs)
local notation "hyp" => (Raw.safe d h (Raw.qualityCert d a) cs)

noncomputable def rawSource {l : Nat} (i : Fin (sys).q) (index : Fiber sys i ≃ Fin l) :
    Oracle.Data ℝ l :=
  Oracle.sourceData (y:=s.y) hyp h.scale i index

noncomputable def rawLoadBlock (B : Fin K) : Fin (sys).q :=
  loadBlock (y:=s.y) hyp h.scale B

variable (p : Prepared P.block C)

noncomputable def rawLoadIndex (B : Fin K) :
    Fiber sys (rawLoadBlock P N C d a h cs B) ≃ Fin (width p.layout B) :=
  loadFiberIndex (y:=s.y) hyp h.scale p.valid p.ranks p.rank_valid B

noncomputable def rawBlockEstimate {l : Nat} (i : Fin (sys).q) (index : Fiber sys i ≃ Fin l)
    (cost : Oracle.CostCall ℝ l) (r : Fin (sys).N→ℝ) : Fin l→ℝ :=
  evalExact (Oracle.blockM (rawSource P N C d a h cs i index) cost (fun j=>r (index.symm j).val))

noncomputable def rawLoadEstimate (Q : Nat) (ε : ℝ) (B : Fin K) (r : Fin (sys).N→ℝ) :
    Fin (width p.layout B)→ℝ :=
  let i := rawLoadBlock P N C d a h cs B
  let index := rawLoadIndex P N C d a h cs p B
  rawBlockEstimate P N C d a h cs i index
    (fun z=>pure (adaptiveGradient Q (rawSource P N C d a h cs i index) (p.table.get B) ε z)) r

noncomputable def rawLoadFiber (B : Fin K) (j : Fin (sys).N)
    (hj : Oracle.blockAt (y:=s.y) hyp h.scale ((sys).blk j)=.inr (.inr B)) :
    Fiber sys (rawLoadBlock P N C d a h cs B) :=
  ⟨j,by
    apply (Ipm.Saddle.blockNum _).symm.injective
    change Oracle.blockAt (y:=s.y) hyp h.scale ((sys).blk j)=
      Oracle.blockAt (y:=s.y) hyp h.scale (loadBlock (y:=s.y) hyp h.scale B)
    rw [hj,loadBlock_at]⟩

noncomputable def rawLoadTable (Q : Nat) (ε : ℝ) (r : Fin (sys).N→ℝ) : Vector (List ℝ) K :=
  Vector.ofFn (fun B=>List.ofFn (rawLoadEstimate P N C d a h cs p Q ε B r))

noncomputable def rawLinearEstimate (r : Fin (sys).N→ℝ) (j : Fin (sys).N) : ℝ :=
  let i := (sys).blk j
  let index := Oracle.fiberIndex sys i
  rawBlockEstimate P N C d a h cs i index (fun _=>pure fun _=>0) r (index ⟨j,rfl⟩)

noncomputable def rawEstimate (Q : Nat) (ε : ℝ) (r : Fin (sys).N→ℝ) : Fin (sys).N→ℝ :=
  let table := rawLoadTable P N C d a h cs p Q ε r
  fun j => match hj : Oracle.blockAt (y:=s.y) hyp h.scale ((sys).blk j) with
    | .inr (.inr B) =>
      let slot := rawLoadIndex P N C d a h cs p B (rawLoadFiber P N C d a h cs B j hj)
      table[B.val].getD slot.val 0
    | _ => rawLinearEstimate P N C d a h cs r j

/-- The ordinary-grid final estimate for an arbitrary numerically ready
call, using the same prepared circuit blocks and local coordinate order. -/
noncomputable def rawProvider (p : Prepared P.block C) (d : Problem (problem P N C)) (a : ℕ)
    {s : IpmState (problem P N C)} (h : Raw.Ready d s) (cs : Raw.Cuts (problem P N C))
    (Q grid : Nat) (ε : ℝ) : FinalCheck.Provider :=
  fun z=>List.ofFn (fun j=>truncateReal grid
    (rawEstimate P N C d a h cs p Q ε (observe (Raw.saddle d a h cs) grid z).1 j))

theorem rawProvider_eq (c : Work.ActiveJob d a) (Q grid : Nat) (ε : ℝ) :
    rawProvider P N C p d a (Raw.ready d c.active) c.cuts Q grid ε =
      provider P N C p c.toCall Q grid ε := by
  rfl

end BlockFlow.Applications.Circuit.Local.Final
