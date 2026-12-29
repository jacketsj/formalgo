import BlockFlow.Ipm.Nonlinear.Words.Runtime.Mount

/-! # Reference local response buffer
Order each block by the existing fiber equivalence. The response here
is a mathematical observation. Only its selected coordinates are
truncated, in exactly the order consumed by the sparse member table.
-/
namespace BlockFlow.Ipm.Nonlinear.Words.Runtime.CallSetup
open Engine Engine.FixedGrid Engine.FixedGrid.Storage
open BlockFlow.Rbcd BlockFlow.Rbcd.BlockSolver
open BlockFlow.Ipm.Nonlinear.Refine BlockFlow.Ipm.Nonlinear.Cache.Live
open BlockFlow.Impl.Finite

noncomputable def slots (S : SaddleSystem) : LocalBlock.Slots S := fun i a =>
  if h : S.blk a=i then (Oracle.fiberIndex S i ⟨a,h⟩).val else 0

noncomputable def answer (S : SaddleSystem) (n : ℕ) (response : Response S) :
    LocalBlock.Oracle := fun z b =>
  if h : b<S.q then
    let i : Fin S.q := ⟨b,h⟩
    let w := response (observe S n z).1 (observe S n z).2 i
    List.ofFn fun j => truncateReal n (w ((Oracle.fiberIndex S i).symm j).val)
  else []

variable {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap : ℕ}

theorem answer_read (c : Call d q overlap) (n : ℕ) (response : Response c.saddle)
    (z : Mutable) (i : Fin c.saddle.q) (a : Fin c.saddle.N) (ha : c.saddle.blk a=i) :
    value n (Storage.read (answer c.saddle n response z i.val) (slots c.saddle i a)) =
      storedResponse c n response (observe c.saddle n z).1 (observe c.saddle n z).2 i a := by
  simp [answer,slots,ha,i.isLt,Storage.read,Coordinates.read,storedResponse,GridResponse.rounded]

end BlockFlow.Ipm.Nonlinear.Words.Runtime.CallSetup
