import BlockFlow.Ipm.Nonlinear.Words.Runtime.TransactionWords
import BlockFlow.Ipm.Nonlinear.Words.Runtime.LocalEmitCost
import BlockFlow.Ipm.Nonlinear.Words.Runtime.Answer

/-! # Cost and exact transition of a mounted canonical block transaction
Compose the actual sparse emit region with the existing vector/heap
scatter. The mounted call fixes the grid and the response's fiber
order, so every scalar width and visited row originates in the call's
certified numerical parameters and original sparse system. -/
namespace BlockFlow.Ipm.Nonlinear.Words.Runtime
open Engine Engine.FixedGrid Engine.FixedGrid.Storage
open BlockFlow.Spec BlockFlow.Rbcd SaddleSystem BlockFlow.Ipm.Saddle
open BlockFlow.Rbcd.Budget BlockFlow.Ipm.Nonlinear.Refine
open BlockFlow.Ipm.Nonlinear.Cap.Stored BlockFlow.Ipm.Nonlinear.Cache.Live
open BlockFlow.Ipm.Driver BlockFlow.Impl.Finite Finset

namespace TransactionWords

variable {S : SaddleSystem} {D K : ℕ}

/-- Whole local emit and sparse apply allowance at the public
block width and selected tree shape. -/
noncomputable def fee (t : Trial S D K) (n k : ℕ) (a : Layout) : ℕ :=
  t.Lc*(LocalEmitWords.Packed.batchUnit t n+priceWriteWork (a.shape S.p S.q)+22)+
    6*k+2*(a.h+1)+56

-- Sketch: the source work counts the emit region, one primal
-- overwrite per member, two-leaf updates per affected column,
-- the block-base replacement and fixed frame charges.
theorem work_split (x : Input) :
    work x=LocalEmitWords.Packed.work x.1+x.1.2.2.2.2.1.length+
      IncidentWords.count (LocalEmitWords.Packed.incidentInput x.1)*(priceWriteWork x.2.1+4)+
      2*(x.2.1.2.2.1+1)+21 := by
  rw [work_eq,LocalEmitWords.Packed.work_eq]
  omega

variable {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap : ℕ}

-- Sketch: the concrete row sparsity and block width pay the entire
-- sparse emit; the same support and member bounds also pay the
-- actual scatter's column and primal writes.
theorem work_ofCall_bound (c : Call d q overlap) (k : ℕ) (hk : BlockWidth I k)
    (resp : Response c.saddle) (ha : CallApprox c k resp)
    {n : ℕ} (hn : 0<n) (a : Layout) (i : Fin c.saddle.q) (slot : Fin c.saddle.N → ℕ)
    (z : Mutable) (ans : List Parts)
    (hd : c.saddle.Dom (observe c.saddle n z).1)
    (hl : (∑ u, |(observe c.saddle n z).1 u|)+∑ j, |(observe c.saddle n z).2 j|<
      cutoff (ofCall c k hk resp ha).U)
    (hresp : (fun u=>value n (Members.updated c.saddle i slot z ans u))=
      (ofCall c k hk resp ha).approx (observe c.saddle n z).1 (observe c.saddle n z).2 i) :
    let t := ofCall c k hk resp ha
    work ((PriceTable.ofGrid t n,n,z,ans,Members.table c.saddle n i slot,
      IncidentWords.tableOf (Incident.columns c.saddle n i slot)),a.shape c.saddle.p c.saddle.q,i.val)≤
      fee t n k a := by
  intro t
  let x : LocalEmitWords.Packed.Input :=
    (PriceTable.ofGrid t n,n,z,ans,Members.table c.saddle n i slot,
      IncidentWords.tableOf (Incident.columns c.saddle n i slot))
  have he : LocalEmitWords.Packed.work x≤t.Lc*(LocalEmitWords.Packed.batchUnit t n+18)+5*k+35 :=
    LocalEmitWords.Packed.work_ofCall_bound c k hk resp ha hn i slot z ans hd hl hresp
  have hm : x.2.2.2.2.1.length≤k := by
    change (Members.table c.saddle n i slot).length≤k
    rw [Members.table_length]
    exact system_blockDim_with (eC := Ipm.Saddle.coordNum I) (eP := Ipm.Saddle.cutNum I c.cuts.length)
      (eB := Ipm.Saddle.blockNum I) c.s.y c.s.st c.hyp c.active.ipm.1.tau_pos.le hk i
  have hc : IncidentWords.count (LocalEmitWords.Packed.incidentInput x)≤t.Lc :=
    IncidentWords.count_le_trial t n i slot z ans
  have hc' := Nat.mul_le_mul_right (priceWriteWork (a.shape c.saddle.p c.saddle.q)+4) hc
  change work (x,a.shape c.saddle.p c.saddle.q,i.val)≤fee t n k a
  rw [work_split]
  change LocalEmitWords.Packed.work x+x.2.2.2.2.1.length+
    IncidentWords.count (LocalEmitWords.Packed.incidentInput x)*(priceWriteWork (a.shape c.saddle.p c.saddle.q)+4)+
    2*(a.h+1)+21≤_
  unfold fee
  simp only [Nat.mul_add] at he hc' ⊢
  omega

end TransactionWords

namespace CallSetup.Transaction

variable {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap k : ℕ}
    (c : Call d q overlap) (hk : BlockWidth I k)

/-- Mount the reference local response in its existing fiber order.
The independent F provider is irrelevant to a single block transaction. -/
noncomputable def mounted (resp : Response c.saddle) (g : FinalCheck.Provider)
    (h : GroupedImplementation c k (storedTolerance c k) resp) : Local c hk :=
  mount c hk resp (slots c.saddle) (answer c.saddle (denominator c hk) resp) g h

variable {c hk}

/-- The actual packed transaction call, with the local answer and
canonical sparse member/incidence arrays in the same fiber order. -/
noncomputable def input (l : Local c hk) (z : Mutable) (i : Fin c.saddle.q) :
    TransactionWords.Input :=
  ((PriceTable.ofGrid l.trial l.n,l.n,z,answer c.saddle l.n l.response z i.val,
    Members.table c.saddle l.n i (slots c.saddle i),
    IncidentWords.tableOf (Incident.columns c.saddle l.n i (slots c.saddle i))),
    l.layout.shape c.saddle.p c.saddle.q,i.val)

theorem config (l : Local c hk) : Config l.precision l.n l.layout :=
  Setup.config (Setup.sample_grid l.grid)

-- Sketch: the answer's represented member rank yields exactly
-- the selected coordinate of the stored response, with no
-- hypothesis about an additional response provider.
theorem answer_accurate (l : Local c hk) :
    LocalBlock.Accurate l.precision l.n l.layout (slots c.saddle) (answer c.saddle l.n l.response) := by
  intro z _ _ i a ha
  exact answer_read c l.n l.response z i a ha

-- Sketch: the live guard determines the true norm bound. The
-- canonical answer reads the stored response on the selected
-- block and retains the original primal outside it.
theorem actual_response (l : Local c hk) {z : Mutable}
    (hz : Retained l.precision l.n l.layout (CacheRep l.precision l.n) z)
    (hl : Live c.saddle l.n l.layout z) (i : Fin c.saddle.q) :
    (fun u=>value l.n (Members.updated c.saddle i (slots c.saddle i) z
      (answer c.saddle l.n l.response z i.val) u)) =
        l.trial.approx (observe c.saddle l.n z).1 (observe c.saddle l.n z).2 i := by
  have hlive : (∑ u, |(observe c.saddle l.n z).1 u|)+∑ j, |(observe c.saddle l.n z).2 j|<
      cutoff l.trial.U :=
    lt_of_not_ge fun h=>(not_le.mpr hl.2) (((config l).stopped hz.1).mpr h)
  funext u
  by_cases hu : c.saddle.blk u=i
  · rw [Members.updated_on i _ _ _ u hu]
    exact answer_accurate l z hz hl i u hu
  · rw [Members.updated_off i _ _ _ u hu,
      l.trial.region.off _ _ hl.1 hlive i u hu]
    rfl

theorem work_live (l : Local c hk) {z : Mutable}
    (hz : Retained l.precision l.n l.layout (CacheRep l.precision l.n) z)
    (hl : Live c.saddle l.n l.layout z) (i : Fin c.saddle.q) :
    TransactionWords.work (input l z i)≤TransactionWords.fee l.trial l.n k l.layout := by
  have hn : 0<l.n := (config l).positive
  have hlive : (∑ u, |(observe c.saddle l.n z).1 u|)+∑ j, |(observe c.saddle l.n z).2 j|<
      cutoff l.trial.U :=
    lt_of_not_ge fun h=>(not_le.mpr hl.2) (((config l).stopped hz.1).mpr h)
  exact TransactionWords.work_ofCall_bound c k hk (storedResponse c l.n l.response) l.approximate
    hn l.layout i (slots c.saddle i) z (answer c.saddle l.n l.response z i.val)
    hl.1 hlive (actual_response l hz hl i)

-- Sketch: mounting pays both the stored-response and correction
-- precision requirements at the common denominator. The actual
-- transaction preserves the retained sampler/cache state and
-- provides the two observation laws, with its source work bounded
-- by the same packed transaction fee above.
theorem live (resp : Response c.saddle) (g : FinalCheck.Provider)
    (h : GroupedImplementation c k (storedTolerance c k) resp)
    {z : Mutable}
    (hz : let l := mounted c hk resp g h
          Retained l.precision l.n l.layout (CacheRep l.precision l.n) z)
    (hl : let l := mounted c hk resp g h; Live c.saddle l.n l.layout z)
    (i : Fin c.saddle.q) :
    let l := mounted c hk resp g h
    let y := (TransactionWords.output (input l z i)).1
    Retained l.precision l.n l.layout (CacheRep l.precision l.n) y ∧
    (observe c.saddle l.n y).1=l.trial.approx (observe c.saddle l.n z).1 (observe c.saddle l.n z).2 i ∧
    (∑ j, |(observe c.saddle l.n y).2 j-(c.saddle.blockStep
      (observe c.saddle l.n z).1 (observe c.saddle l.n z).2 i
      (l.trial.approx (observe c.saddle l.n z).1 (observe c.saddle l.n z).2 i)).2 j|)≤l.precision.p ∧
    TransactionWords.work (input l z i)≤TransactionWords.fee l.trial l.n k l.layout := by
  intro l y
  have hs := Setup.sample_grid l.grid
  have hc : 2^Correction.bits l.trial≤l.n := by
    change 2^Correction.bits (reference c hk)≤denominator c hk
    exact Nat.pow_le_pow_right (by decide) (le_max_right (bits c hk) (Correction.bits (reference c hk)))
  have hstep := TransactionWords.live_of l.trial hs hc (config l) (PriceTable.ofGrid_rep l.trial l.n)
    (answer_accurate l) hz hl i
  exact ⟨hstep.1,hstep.2.1,hstep.2.2,work_live l hz hl i⟩

end CallSetup.Transaction
end BlockFlow.Ipm.Nonlinear.Words.Runtime
