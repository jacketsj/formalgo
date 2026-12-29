import BlockFlow.Applications.Circuit.Local.Guarded
/-! # Guarded circuit probes at a caller-selected response tolerance -/
namespace BlockFlow.Applications.Circuit.Local
open Engine BlockFlow.Spec BlockFlow.Gen.Curvature BlockFlow.Gen
open BlockFlow.Ipm.Nonlinear BlockFlow.Ipm.Nonlinear.CostTable
open BlockFlow.Ipm.Nonlinear.Cache.Live
open Rbcd Rbcd.BlockSolver Rbcd.Budget BlockFlow.Ipm.Nonlinear.Refine
open Precision Precision.FloatWords

set_option maxHeartbeats 1000000
set_option maxRecDepth 2048

variable {J K : ℕ} {key : Fin J→Fin K} {L : Layout J K}
variable {n m : ℕ} (P : Partition m J K) (N : Network n m) (C : ∀ B,BlockCost P.block B)
  (p : Prepared P.block C)

variable {d : Problem (problem P N C)} {q : ℝ} {overlap : ℕ} (c : Call d q overlap)

/-- Circuit precision at a caller-selected positive response tolerance. -/
noncomputable def liveBitsAt (k : ℕ) (B : Fin K) (Q : ℕ) (ω : ℝ)
    (r : Fin c.saddle.N→ℝ) (v : Fin c.saddle.p→ℝ) :=
  precisionBits Q (probeAccuracyAt c k (liveBlock P N C c B) (liveIndex P N C p c B) ω r v)

-- Sketch: the finite evaluator error applies at each positive moved
-- point with a represented input; its accuracy uses the live tolerance.
theorem circuit_errorAt (k : ℕ) (B₀ : Fin K) (Q : ℕ) (hQ : 1≤Q)
    (ω : ℝ) (hω : 0 < ω)
    (hn : (C B₀).circuit.size ≤ Q)
    (hdegree : ∀ j : Fin (C B₀).circuit.size, (C B₀).circuit.dag.degrees[j.val] ≤ Q)
    (r : Fin c.saddle.N→ℝ) (v : Fin c.saddle.p→ℝ)
    (cost : Oracle.CostCall ℝ (width p.layout B₀))
    (z : Fin (width p.layout B₀) → ℝ) (hz : z ∈ posOrthant)
    (literal : ℝ→Words) (input : Fin (width p.layout B₀)→Words)
    (hword : let b := liveBitsAt P N C p c k B₀ Q ω r v
      LeafRep b literal input z ∧
        ∀ j, evalExact (cost z) j =
          signedReal b (finiteService b (p.table.get B₀) literal input).gradient[j.val]) :
    let i := liveBlock P N C c B₀
    let index := liveIndex P N C p c B₀
    ∀ j, |evalExact (cost z) j - costGrad (localC c i index) z j| * z j ≤
      probeAccuracyAt c k i index ω r v * localC c i index z := by
  let i := liveBlock P N C c B₀
  let index := liveIndex P N C p c B₀
  let η := probeAccuracyAt c k i index ω r v
  let b := liveBitsAt P N C p c k B₀ Q ω r v
  have hη : 0 < η := (probeAccuracyAt_bounds c k i index ω hω r v).1
  have hs : (p.table.get B₀).SafeAtZero := by
    rw [p.table_valid B₀]
    exact localize_safe p.valid p.ranks p.rank_valid B₀ (C B₀)
  have ⟨hsize,hdeg⟩ := prepared_bounds P C p B₀ Q hn hdegree
  have ⟨hb,hbits⟩ := precisionBits_enough (Q:=Q) hη
  have ⟨hrep,hvalue⟩ := hword
  have he := weighted_finite (p.table.get B₀) hs z hz Q hQ hsize hdeg hη b hb hbits literal input hrep
  dsimp only
  intro j
  have hv : evalExact (cost z) j =
      signedReal b (finiteService b (p.table.get B₀) literal input).gradient[j.val] := hvalue j
  change |evalExact (cost z) j-costGrad (localC c i index) z j| * z j ≤ η*localC c i index z
  rw [hv, liveCost_eq P N C p c B₀]
  exact he j

-- Sketch: evaluate the local circuit on the actual moved positive
-- loads. Use the finite service's cost-relative derivative error
-- at the accuracy selected for this live block. Empty fibers use
-- the exact padding-only response proof.
theorem circuit_liveAt (k : ℕ) (B₀ : Fin K) (Q : ℕ) (hQ : 1≤Q)
    (ω : ℝ) (hω : 0 < ω)
    (hn : (C B₀).circuit.size ≤ Q)
    (hdegree : ∀ j : Fin (C B₀).circuit.size, (C B₀).circuit.dag.degrees[j.val] ≤ Q)
    {r : Fin c.saddle.N→ℝ} {v : Fin c.saddle.p→ℝ}
    (hk : BlockWidth (problem P N C) k) (hr : c.saddle.Dom r)
    (hlive : (∑ c, |r c|) + ∑ j, |v j| < cutoff (initialBound c))
    (cost : Oracle.CostCall ℝ (width p.layout B₀))
    (literal : ℝ→Words) (input : Oracle.Vec ℝ (width p.layout B₀)→Fin (width p.layout B₀)→Words)
    (hword : ∀ x : Space c.saddle (liveBlock P N C c B₀), ‖x‖ ≤ R c →
      Inexact.Inside (margin c k) x →
      let z := Oracle.movedValues (src c (liveBlock P N C c B₀) (liveIndex P N C p c B₀))
        (fun j=>x (.inr ((liveIndex P N C p c B₀).symm j)))
      let b := liveBitsAt P N C p c k B₀ Q ω r v
      LeafRep b literal (input z) z ∧
        ∀ j, evalExact (cost z) j =
          signedReal b (finiteService b (p.table.get B₀) literal (input z)).gradient[j.val])
    {data : Cache.Data ℝ c.saddle.N c.saddle.p c.saddle.q} {st : Cache.State ℝ c.saddle.N c.saddle.p c.saddle.q}
    (hd : data.Rep c.saddle) (hst : st.Rep c.saddle r v) :
    let i := liveBlock P N C c B₀
    let index := liveIndex P N C p c B₀
    ∃ w', evalExact (Cache.responseM (data.guarded (margin c k)) st (axisIndex c.saddle i)
      (Oracle.blockMapM index (src c i index) cost) (R c) (ω/2) (bitsAt c k i ω) (bitsAt c k i ω+bitsAt c k i ω)) =
        some (st,w') ∧ c.saddle.IsApproxBlockResponse r v i (ω) w' ∧
          ∀ j, |w' j| ≤ R c := by
  let i := liveBlock P N C c B₀
  let index := liveIndex P N C p c B₀
  have hload : (src c i index).loads=true := by
    change Oracle.isLoadKey _ (Oracle.blockAt (y:=c.s.y) c.hyp c.active.ipm.1.tau_pos.le
      (loadBlock (y:=c.s.y) c.hyp c.active.ipm.1.tau_pos.le B₀))=true
    rw [loadBlock_at]
    rfl
  by_cases hl : 0 < width p.layout B₀
  · refine grouped_liveAt c k i index ω hω hl hload hk hr hlive cost (liveCurvature P N C p c B₀) ?_ hd hst
    intro x hx hdom
    let z := Oracle.movedValues (src c i index) (fun j=>x (.inr (index.symm j)))
    have hz : z ∈ posOrthant := Oracle.movedValues_pos _ _
      (Oracle.source_base_pos c.hyp c.active.ipm.1.tau_pos.le i index)
    exact circuit_errorAt P N C p c k B₀ Q hQ ω hω hn hdegree r v cost z hz literal (input z)
      (hword x hx hdom)
  · exact exact_liveAt c k i index ω hω (Or.inr (by omega)) hk hr hlive cost hd hst

end BlockFlow.Applications.Circuit.Local
