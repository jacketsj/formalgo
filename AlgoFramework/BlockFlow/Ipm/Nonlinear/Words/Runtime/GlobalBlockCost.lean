import BlockFlow.Ipm.Nonlinear.Words.Runtime.GlobalBlockTransaction
import BlockFlow.Ipm.Nonlinear.Words.Runtime.TransactionCost

/-! # Sparse work of the retained global transaction

The block selector extracts one compact block's members, headers, local
row ends and incidence entries. The original matrix row-support bound
pays the copied entries, even when several members share a column. -/
namespace BlockFlow.Ipm.Nonlinear.Words.Runtime
open Engine Engine.FixedGrid Engine.FixedGrid.Storage
open BlockFlow.Spec BlockFlow.Rbcd SaddleSystem BlockFlow.Ipm.Saddle
open BlockFlow.Rbcd.Budget BlockFlow.Ipm.Nonlinear.Refine
open BlockFlow.Ipm.Nonlinear.Cap.Stored BlockFlow.Ipm.Nonlinear.Cache.Live
open BlockFlow.Ipm.Driver BlockFlow.Impl.Finite Finset

variable {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap : ℕ}

namespace GlobalBlockTable

/-- The selector copies at most the member count, two cells per
column in the array lengths, and the compact incidence row count. -/
theorem work_ofCall_bound (c : Call d q overlap) (k : ℕ) (hk : BlockWidth I k)
    (resp : Response c.saddle) (ha : CallApprox c k resp)
    (n : ℕ) (i : Fin c.saddle.q) (slot : LocalBlock.Slots c.saddle) :
    work (pack (LocalBlock.rows c.saddle n slot),i.val)≤
      3*(k+3*(ofCall c k hk resp ha).Lc)+25 := by
  have hi : i.val<(LocalBlock.rows c.saddle n slot).length := by
    simp [LocalBlock.rows,i.isLt]
  have he : (LocalBlock.rows c.saddle n slot)[i.val] =
      (Members.table c.saddle n i (slot i),Incident.columns c.saddle n i (slot i)) := by
    simp [LocalBlock.rows]
  rw [work_of _ hi,he]
  have hm : (Members.table c.saddle n i (slot i)).length ≤ k := by
    rw [Members.table_length]
    exact system_blockDim_with (eC := Ipm.Saddle.coordNum I) (eP := Ipm.Saddle.cutNum I c.cuts.length)
      (eB := Ipm.Saddle.blockNum I) c.s.y c.s.st c.hyp c.active.ipm.1.tau_pos.le hk i
  have hc := Incident.columns_count (ofCall c k hk resp ha) n i (slot i)
  have hv := IncidentWords.volume_ofCall_le c k hk resp ha n i (slot i) default []
  rw [IncidentWords.volume_of] at hv
  dsimp only at *
  omega

namespace Transaction

/-- The global slice extracts the precise input of the existing
local transaction without changing the row or member order. -/
theorem input_of (S : SaddleSystem) (n : ℕ) (slot : LocalBlock.Slots S)
    (i : Fin S.q) (pt : PriceTable) (a : Shape) (z : Mutable) (ans : List Parts) :
    transactionInput ((pack (LocalBlock.rows S n slot),i.val),pt,n,a,z,ans)=
      ((pt,n,z,ans,Members.table S n i (slot i),
        IncidentWords.tableOf (Incident.columns S n i (slot i))),a,i.val) := by
  have hi : i.val<(LocalBlock.rows S n slot).length := by simp [LocalBlock.rows,i.isLt]
  have he : (LocalBlock.rows S n slot)[i.val] =
      (Members.table S n i (slot i),Incident.columns S n i (slot i)) := by simp [LocalBlock.rows]
  rw [input_eq,GlobalBlockTable.output_of _ hi,he]

theorem work_ofCall_bound (c : Call d q overlap) (k : ℕ) (hk : BlockWidth I k)
    (resp : Response c.saddle) (ha : CallApprox c k resp)
    {n : ℕ} (hn : 0<n) (a : Layout) (i : Fin c.saddle.q) (slot : LocalBlock.Slots c.saddle)
    (z : Mutable) (ans : List Parts)
    (hd : c.saddle.Dom (observe c.saddle n z).1)
    (hl : (∑ u, |(observe c.saddle n z).1 u|)+∑ j, |(observe c.saddle n z).2 j|<
      cutoff (ofCall c k hk resp ha).U)
    (hresp : (fun u=>value n (Members.updated c.saddle i (slot i) z ans u))=
      (ofCall c k hk resp ha).approx (observe c.saddle n z).1 (observe c.saddle n z).2 i) :
    let t := ofCall c k hk resp ha
    work ((pack (LocalBlock.rows c.saddle n slot),i.val),PriceTable.ofGrid t n,
      n,a.shape c.saddle.p c.saddle.q,z,ans)≤
        TransactionWords.fee t n k a+3*(k+3*t.Lc)+27 := by
  intro t
  have hs := GlobalBlockTable.work_ofCall_bound c k hk resp ha n i slot
  have ht := TransactionWords.work_ofCall_bound c k hk resp ha hn a i (slot i) z ans hd hl hresp
  change GlobalBlockTable.work (pack (LocalBlock.rows c.saddle n slot),i.val)+
    TransactionWords.work (transactionInput ((pack (LocalBlock.rows c.saddle n slot),i.val),
      PriceTable.ofGrid t n,n,a.shape c.saddle.p c.saddle.q,z,ans))+2≤_
  rw [input_of]
  dsimp only [t] at ht ⊢
  omega

end Transaction
end GlobalBlockTable

namespace CallSetup.Transaction

variable {k : ℕ} {c : Call d q overlap} {hk : BlockWidth I k}

/-- The retained global block tables use the same canonical slot
order as the local response in the mounted call. -/
noncomputable def globalInput (l : Local c hk) (z : Mutable) (i : Fin c.saddle.q) :
    GlobalBlockTable.Transaction.Input :=
  ((GlobalBlockTable.pack (LocalBlock.rows c.saddle l.n (slots c.saddle)),i.val),
    PriceTable.ofGrid l.trial l.n,l.n,l.layout.shape c.saddle.p c.saddle.q,z,
    answer c.saddle l.n l.response z i.val)

theorem globalInput_local (l : Local c hk) (z : Mutable) (i : Fin c.saddle.q) :
    GlobalBlockTable.Transaction.transactionInput (globalInput l z i)=input l z i := by
  unfold globalInput input
  exact GlobalBlockTable.Transaction.input_of _ _ _ _ _ _ _ _

theorem global_work_live (l : Local c hk) {z : Mutable}
    (hz : Retained l.precision l.n l.layout (CacheRep l.precision l.n) z)
    (hl : Live c.saddle l.n l.layout z) (i : Fin c.saddle.q) :
    GlobalBlockTable.Transaction.work (globalInput l z i)≤
      TransactionWords.fee l.trial l.n k l.layout+3*(k+3*l.trial.Lc)+27 := by
  have hs := GlobalBlockTable.work_ofCall_bound c k hk (storedResponse c l.n l.response)
    l.approximate l.n i (slots c.saddle)
  have ht := work_live l hz hl i
  unfold GlobalBlockTable.Transaction.work
  rw [globalInput_local]
  change GlobalBlockTable.work (GlobalBlockTable.pack (LocalBlock.rows c.saddle l.n
    (slots c.saddle)),i.val)+TransactionWords.work (input l z i)+2≤_
  change GlobalBlockTable.work (GlobalBlockTable.pack (LocalBlock.rows c.saddle l.n
    (slots c.saddle)),i.val)≤3*(k+3*l.trial.Lc)+25 at hs
  omega

theorem global_state (l : Local c hk) (z : Mutable) (i : Fin c.saddle.q) :
    (GlobalBlockTable.Transaction.output (globalInput l z i)).1=
      (TransactionWords.output (input l z i)).1 := by
  unfold GlobalBlockTable.Transaction.output
  rw [globalInput_local]

end CallSetup.Transaction
end BlockFlow.Ipm.Nonlinear.Words.Runtime
