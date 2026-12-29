import BlockFlow.Ipm.Nonlinear.Words.Runtime.TransactionCost
import BlockFlow.Ipm.Nonlinear.Words.Runtime.ResidualFunding

/-! # Source funding of the mounted canonical call
Charge the supplied local answer provider, the actual packed emit
and its frame, then the existing source clock charges the scatter
once. The F provider pays its own work and the verified residual
scan. The trial law and all-tape work follow from Funded.guarantee. -/
namespace BlockFlow.Ipm.Nonlinear.Words.Runtime.CallSetup.Funding
open Engine Engine.FixedGrid Engine.FixedGrid.Storage
open BlockFlow.Spec BlockFlow.Rbcd SaddleSystem BlockFlow.Ipm.Saddle
open BlockFlow.Rbcd.Budget BlockFlow.Ipm.Nonlinear.Refine
open BlockFlow.Ipm.Nonlinear.Cap.Stored BlockFlow.Ipm.Nonlinear.Cache.Live
open BlockFlow.Ipm.Driver BlockFlow.Impl.Finite BlockFlow.Algo BlockFlow.Gen
open Engine.Independent Engine.Stochastic Finset

variable {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap k : ℕ}
    {c : Call d q overlap} {hk : BlockWidth I k}

/-- The source handler fee includes its answer call, the actual
emit, and the one frame action. The scatter is paid by chargedAct. -/
noncomputable def blockWork (l : Local c hk) (answerWork : Mutable → ℕ → ℕ)
    (z : Mutable) (b : ℕ) : ℕ :=
  if h : b<c.saddle.q then
    answerWork z b+LocalEmitWords.Packed.work (Transaction.input l z ⟨b,h⟩).1+1
  else 0

noncomputable def charges (l : Local c hk) (answerWork : Mutable → ℕ → ℕ)
    (fWork : Mutable → ℕ) : Charges :=
  Setup.charges l.trial l.n l.evaluate (blockWork l answerWork) fWork

noncomputable def blockFee (l : Local c hk) (A : ℕ) : ℕ :=
  A+TransactionWords.fee l.trial l.n k l.layout

/-- The compact residual row volume is bounded by the concrete
call's original row support. Its two dyadic scans use the actual
grid and the supplied F-coordinate bound. -/
noncomputable def residualFee (l : Local c hk) (F : ℕ) (M : ℝ) : ℕ :=
  F+CombinedWords.sparseFee c.saddle (c.saddle.N*(2*overlap+1))
    (ResidualWords.LiveCost.levelBits l.precision)
    (PrimalWords.LiveCost.rawBits l.precision l.n M)
    (ResidualWords.LiveCost.rawBits l.precision l.n)+2

theorem canonical_nnz_bound (c : Call d q overlap) (n : ℕ) :
    (PrimalTable.canonical c.saddle n).2.length≤c.saddle.N*(2*overlap+1) := by
  rw [PrimalTable.canonical_count]
  have hr : c.saddle.RowSupport (2*overlap+1) := (system_rowSupport_with c.reply.property.overlap :
      c.saddle.RowSupport _)
  calc
    _ ≤ ∑ _ : Fin c.saddle.N, (2*overlap+1) := sum_le_sum fun x _=>hr x
    _ = _ := by simp

/-- Installed source program from its mounted response grouped proof
and its F estimate accuracy. No separate block-provider contract. -/
noncomputable def installed (resp : Response c.saddle) (g : FinalCheck.Provider)
    (h : GroupedImplementation c k (storedTolerance c k) resp)
    (hg : let l := Transaction.mounted c hk resp g h
          FinalCheck.FAccurate l.precision l.n l.layout g) :
    let l := Transaction.mounted c hk resp g h
    Installed l.trial l.program := by
  intro l
  have hr : l.Ready := mount_ready c hk resp (slots c.saddle)
    (answer c.saddle (denominator c hk) resp) g h
    (fun z i a ha=>answer_read c _ resp z i a ha) hg
  exact (l.service hr).installed

-- Sketch: the mounted block function is exactly the sparse emit on
-- its selected canonical static rows, which is the same output
-- computed by the packed word emit region.
theorem mounted_block_eq (resp : Response c.saddle) (g : FinalCheck.Provider)
    (h : GroupedImplementation c k (storedTolerance c k) resp)
    (z : Mutable) (i : Fin c.saddle.q) :
    let l := Transaction.mounted c hk resp g h
    l.block z i.val = LocalEmitWords.Packed.output (Transaction.input l z i).1 := by
  intro l
  have hr : Storage.read (LocalBlock.rows c.saddle l.n (slots c.saddle)) i.val=
      (Members.table c.saddle l.n i (slots c.saddle i),
        Incident.columns c.saddle l.n i (slots c.saddle i)) := by
    simp [LocalBlock.rows,Storage.read,Coordinates.read,i.isLt]
  change LocalBlock.emit (PriceTable.ofGrid l.trial l.n) l.n
     (Storage.read (LocalBlock.rows c.saddle l.n (slots c.saddle)) i.val) z
     (answer c.saddle l.n resp z i.val)=_
  rw [hr]
  exact (LocalEmitWords.Packed.output_of (PriceTable.ofGrid l.trial l.n) l.n z
    (answer c.saddle l.n resp z i.val) (Members.table c.saddle l.n i (slots c.saddle i))
    (Incident.columns c.saddle l.n i (slots c.saddle i))).symm

-- Sketch: chargedAct uses the answer+emit+frame fee, then the actual
-- existing vector scatter. The latter's checked cost is bounded by
-- the scatter work in TransactionWords.work, exactly once.
theorem block_clock (resp : Response c.saddle) (g : FinalCheck.Provider)
    (h : GroupedImplementation c k (storedTolerance c k) resp)
    (answerWork : Mutable → ℕ → ℕ) {A : ℕ} {z : Mutable}
    (hz : let l := Transaction.mounted c hk resp g h;
      Retained l.precision l.n l.layout (CacheRep l.precision l.n) z)
    (hl : let l := Transaction.mounted c hk resp g h; Live c.saddle l.n l.layout z)
    (i : Fin c.saddle.q) (hf : answerWork z i.val≤A) :
    let l := Transaction.mounted c hk resp g h
    ((handlers l.program.table l.n l.block).chargedAct
      (installedFees l.program.table l.n (blockWork l answerWork)) l.layout
      c.saddle.p c.saddle.q z (Fin.natAdd c.saddle.p i)).2≤blockFee l A := by
  intro l
  let x := Transaction.input l z i
  have he : l.block z i.val=LocalEmitWords.Packed.output x.1 := mounted_block_eq resp g h z i
  have ht := Transaction.work_live l hz hl i
  have hu := Update.plan_cost (TransactionWords.updateInput x)
  change Update.plan.cost (l.layout.shape c.saddle.p c.saddle.q,i.val,
    (LocalEmitWords.Packed.output x.1).1,(LocalEmitWords.Packed.output x.1).2,z)≤_ at hu
  unfold Handlers.chargedAct
  rw [Fin.addCases_right]
  change blockWork l answerWork z i.val+
    Update.plan.cost (l.layout.shape c.saddle.p c.saddle.q,i.val,(l.block z i.val).1,(l.block z i.val).2,z)≤_
  rw [he]
  unfold blockWork
  rw [dif_pos i.isLt]
  change answerWork z i.val+LocalEmitWords.Packed.work x.1+1+
      Update.plan.cost (l.layout.shape c.saddle.p c.saddle.q,i.val,
        (LocalEmitWords.Packed.output x.1).1,(LocalEmitWords.Packed.output x.1).2,z)≤_
  change LocalEmitWords.Packed.work x.1+Update.work (TransactionWords.updateInput x)+1≤_ at ht
  unfold blockFee
  omega

-- Sketch: every recognized block draw has the bounded canonical
-- transaction fee. The independent F evaluation has a supplied
-- price and coordinate bound, and the sparse residual funding
-- theorem prices its complete final scan on the same retained state.
theorem funded (resp : Response c.saddle) (g : FinalCheck.Provider)
    (h : GroupedImplementation c k (storedTolerance c k) resp)
    (hg : let l := Transaction.mounted c hk resp g h
          FinalCheck.FAccurate l.precision l.n l.layout g)
    (answerWork : Mutable → ℕ → ℕ) (fWork : Mutable → ℕ)
    (A F : ℕ) (M : ℝ)
    (hA : let l := Transaction.mounted c hk resp g h
          ∀ z, Valid l.precision l.n l.layout (CacheRep l.precision l.n) z →
            z.1.2.2<l.layout.stop → ∀ i : Fin c.saddle.q, answerWork z i.val≤A)
    (hF : let l := Transaction.mounted c hk resp g h
          ∀ z, Valid l.precision l.n l.layout (CacheRep l.precision l.n) z →
            z.1.2.2<l.layout.stop → fWork z≤F)
    (hM : let l := Transaction.mounted c hk resp g h
          ∀ z, Valid l.precision l.n l.layout (CacheRep l.precision l.n) z →
            z.1.2.2<l.layout.stop → ∀ a : Fin c.saddle.N, |value l.n (Storage.read (g z) a.val)|≤M) :
    let l := Transaction.mounted c hk resp g h
    Funded (installed resp g h hg) (charges l answerWork fWork) (blockFee l A) (residualFee l F M) := by
  intro l
  let hi := installed resp g h hg
  have hn := canonical_nnz_bound c l.n
  change Funded hi (Setup.charges l.trial l.n g (blockWork l answerWork) fWork)
    (blockFee l A) (residualFee l F M)
  apply Setup.funded (hi:=hi) hn (le_refl _) (le_refl _) (le_refl _) hM hF
  intro z hz hl j hj
  induction j using Fin.addCases with
  | left u =>
    simp only [Fin.val_castAdd] at hj
    omega
  | right i =>
    exact block_clock resp g h answerWork hz.1 ⟨hz.2,hl⟩ i (hA z hz hl i)

open scoped ENNReal

-- Sketch: the generic funded guarantee gives the exact all-tape
-- charge and accepted residual predicate, plus the amplified
-- probability of returning an accepted state.
theorem guarantee (resp : Response c.saddle) (g : FinalCheck.Provider)
    (h : GroupedImplementation c k (storedTolerance c k) resp)
    (hg : let l := Transaction.mounted c hk resp g h
          FinalCheck.FAccurate l.precision l.n l.layout g)
    (answerWork : Mutable → ℕ → ℕ) (fWork : Mutable → ℕ)
    (A F : ℕ) (M : ℝ)
    (hA : let l := Transaction.mounted c hk resp g h
          ∀ z, Valid l.precision l.n l.layout (CacheRep l.precision l.n) z →
            z.1.2.2<l.layout.stop → ∀ i : Fin c.saddle.q, answerWork z i.val≤A)
    (hF : let l := Transaction.mounted c hk resp g h
          ∀ z, Valid l.precision l.n l.layout (CacheRep l.precision l.n) z →
            z.1.2.2<l.layout.stop → fWork z≤F)
    (hM : let l := Transaction.mounted c hk resp g h
          ∀ z, Valid l.precision l.n l.layout (CacheRep l.precision l.n) z →
            z.1.2.2<l.layout.stop → ∀ a : Fin c.saddle.N, |value l.n (Storage.read (g z) a.val)|≤M)
    (r : ℕ) :
    let l := Transaction.mounted c hk resp g h
    let bill := (installed resp g h hg).attemptWork (blockFee l A) (residualFee l F M)
    let ch := charges l answerWork fWork
    (∀ gs : List (Fin (callPlan c k).K → Draw (callPlan c k).D),
      (l.program.charged ch gs).2≤gs.length*bill+1 ∧
      ∀ y,(l.program.charged ch gs).1=some y → Passes c.saddle l.trial.η (observe c.saddle l.n y)) ∧
    Almost ((tapePMF (Law.uniform (Fin (callPlan c k).K → Draw (callPlan c k).D)) (2*r)).map
      (fun gs=>(l.program.charged ch gs).1)) (fun o=>o≠none)
      (ENNReal.ofReal ((1/4:ℝ)^r)) :=
  (funded resp g h hg answerWork fWork A F M hA hF hM).guarantee r

end BlockFlow.Ipm.Nonlinear.Words.Runtime.CallSetup.Funding
