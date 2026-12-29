import BlockFlow.Applications.Circuit.Precision.Ratio.Packet

/-! # Guarded circuit responses with rational input leaves -/
namespace BlockFlow.Applications.Circuit.Local
open Engine BlockFlow.Spec BlockFlow.Gen.Curvature
open BlockFlow.Ipm.Nonlinear BlockFlow.Ipm.Nonlinear.CostTable
open BlockFlow.Ipm.Nonlinear.Cache.Live
open Rbcd Rbcd.BlockSolver Rbcd.Budget BlockFlow.Ipm.Nonlinear.Refine
open Precision Precision.FloatWords Precision.FloatWords.Ratio
open Precision.Rational

set_option maxHeartbeats 1000000
set_option maxRecDepth 2048

variable {n m J K : ℕ} (P : Partition m J K) (N : Network n m)
  (C : ∀ B,BlockCost P.block B) (p : Prepared P.block C)
  {d : Problem (problem P N C)} {q : ℝ} {overlap : ℕ} (c : Call d q overlap)

/-- Mathematical method observation of the executed rational word
service. The finite controller calls the corresponding packet
program; this observation is used only in response correctness. -/
noncomputable def rationalCost (k : ℕ) (B : Fin K) (W Q : Nat)
    (r : Fin c.saddle.N→ℝ) (v : Fin c.saddle.p→ℝ)
    (rs : List RatRow) (leaves : Oracle.Vec ℝ (width p.layout B) → Fin (width p.layout B)→SignedRatio.Ratio) :
    Oracle.CostCall ℝ (width p.layout B) :=
  fun z=>pure (Rational.gradient (liveBits P N C p c k B Q r v) W Q (p.table.get B) rs (leaves z))

-- Sketch: the original local rational row table supplies
-- literal widths, and the represented moved input supplies leaf
-- widths. The output theorem of the finite word evaluator gives
-- hword directly at every guarded probe.
theorem rational_live (k : ℕ) (B₀ : Fin K) (W Q : ℕ) (hQ : 1≤Q)
    (hn : (C B₀).circuit.size≤Q)
    (hdegree : ∀ j : Fin (C B₀).circuit.size, (C B₀).circuit.dag.degrees[j.val]≤Q)
    {r : Fin c.saddle.N→ℝ} {v : Fin c.saddle.p→ℝ}
    (hk : BlockWidth (problem P N C) k) (hr : c.saddle.Dom r)
    (hlive : (∑ c, |r c|) + ∑ j, |v j| < cutoff (initialBound c))
    (rs : List RatRow) (hrows : RowsRep W (p.table.get B₀).dag rs)
    (leaves : Oracle.Vec ℝ (width p.layout B₀) → Fin (width p.layout B₀)→SignedRatio.Ratio)
    (hleaves : ∀ x : Space c.saddle (liveBlock P N C c B₀), ‖x‖≤R c →
      Inexact.Inside (margin c k) x →
      let z := Oracle.movedValues (src c (liveBlock P N C c B₀) (liveIndex P N C p c B₀))
        (fun j=>x (.inr ((liveIndex P N C p c B₀).symm j)))
      ∀ j, SignedRatio.model (leaves z j)=z j ∧ SignedRatio.Fits (leaves z j) W)
    {data : Cache.Data ℝ c.saddle.N c.saddle.p c.saddle.q}
    {st : Cache.State ℝ c.saddle.N c.saddle.p c.saddle.q}
    (hd : data.Rep c.saddle) (hst : st.Rep c.saddle r v) :
    let i := liveBlock P N C c B₀
    let index := liveIndex P N C p c B₀
    let cost := rationalCost P N C p c k B₀ W Q r v rs leaves
    ∃ w', evalExact (Cache.responseM (data.guarded (margin c k)) st (axisIndex c.saddle i)
      (Oracle.blockMapM index (src c i index) cost) (R c) (tolerance c k/2) (B c k i) (B c k i+B c k i)) =
        some (st,w') ∧ c.saddle.IsApproxBlockResponse r v i (tolerance c k) w' ∧
          ∀ j, |w' j|≤R c := by
  let b := liveBits P N C p c k B₀ Q r v
  refine circuit_live P N C p c k B₀ Q hQ hn hdegree hk hr hlive
    (rationalCost P N C p c k B₀ W Q r v rs leaves) (literalRound b)
    (fun z=>roundedInputs b (leaves z)) ?_ hd hst
  intro x hx hdom
  let z := Oracle.movedValues (src c (liveBlock P N C c B₀) (liveIndex P N C p c B₀))
    (fun j=>x (.inr ((liveIndex P N C p c B₀).symm j)))
  have hp : z∈posOrthant := Oracle.movedValues_pos _ _
    (Oracle.source_base_pos c.hyp c.active.ipm.1.tau_pos.le _ _)
  have he : ∀ j, SignedRatio.model (leaves z j)=z j := fun j=>(hleaves x hx hdom j).1
  have hf : ∀ j, SignedRatio.Fits (leaves z j) W := fun j=>(hleaves x hx hdom j).2
  have hη := (probeAccuracy_bounds c k (liveBlock P N C c B₀) (liveIndex P N C p c B₀) r v).1
  have hb : 1≤b := (precisionBits_enough (Q:=Q) hη).1
  have hs : (p.table.get B₀).SafeAtZero := by
    rw [p.table_valid B₀]
    exact localize_safe p.valid p.ranks p.rank_valid B₀ (C B₀)
  obtain ⟨hsize,hdeg⟩ := prepared_bounds P C p B₀ Q hn hdegree
  refine ⟨rounded_rep b (leaves z) z he hp,fun j=>?_⟩
  change Rational.gradient b W Q (p.table.get B₀) rs (leaves z) j=_
  exact gradient_exact b Q _ rs hrows (leaves z) z he hf hp hs hb hQ hsize hdeg j
end BlockFlow.Applications.Circuit.Local
