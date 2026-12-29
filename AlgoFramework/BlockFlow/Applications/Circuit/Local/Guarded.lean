import BlockFlow.Applications.Circuit.Local.Degrees
import BlockFlow.Applications.Circuit.Local.Weighted

/-! # A guarded response from a prepared local circuit -/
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

noncomputable def liveBlock (B : Fin K) : Fin c.saddle.q :=
  loadBlock (y:=c.s.y) c.hyp c.active.ipm.1.tau_pos.le B

noncomputable def liveIndex (B : Fin K) :
    Fiber c.saddle (liveBlock P N C c B) ≃ Fin (width p.layout B) :=
  loadFiberIndex (y:=c.s.y) c.hyp c.active.ipm.1.tau_pos.le p.valid p.ranks p.rank_valid B

-- Sketch: the exact layout equivalence and circuit localization
-- both identify the same local value function.
theorem liveCost_eq (B : Fin K) :
    localC c (liveBlock P N C c B) (liveIndex P N C p c B) = (p.table.get B).cost := by
  funext z
  calc
    _ = BlockFlow.Ipm.Nonlinear.CostTable.localCost (problem P N C) p.valid p.ranks p.rank_valid B z :=
      congrFun (saddle_localCost_eq (y:=c.s.y) c.hyp c.active.ipm.1.tau_pos.le p.valid p.ranks p.rank_valid B) z
    _ = _ := by
      rw [p.table_valid B,localize_value]
      rfl

theorem liveCurvature (B : Fin K) :
    CurvatureBound (2*((C B).circuit.formalDegree:ℝ))
      (localC c (liveBlock P N C c B) (liveIndex P N C p c B)) := by
  rw [liveCost_eq,← prepared_degree P C p B]
  exact prepared_curvature P C p B


noncomputable def liveBits (k : ℕ) (B : Fin K) (Q : ℕ)
    (r : Fin c.saddle.N→ℝ) (v : Fin c.saddle.p→ℝ) :=
  precisionBits Q (probeAccuracy c k (liveBlock P N C c B) (liveIndex P N C p c B) r v)

-- Sketch: localization preserves both the number of gates and
-- every gate degree, so the original gate budget is sufficient.
theorem prepared_bounds (B : Fin K) (Q : ℕ) (hn : (C B).circuit.size ≤ Q)
    (hd : ∀ j : Fin (C B).circuit.size, (C B).circuit.dag.degrees[j.val] ≤ Q) :
    (p.table.get B).size ≤ Q ∧ ∀ j : Fin (p.table.get B).size,
      (p.table.get B).dag.degrees[j.val] ≤ Q := by
  let Good (c : Circuit (width p.layout B)) : Prop :=
    c.size ≤ Q ∧ ∀ j : Fin c.size, c.dag.degrees[j.val] ≤ Q
  change Good (p.table.get B)
  rw [p.table_valid B]
  refine ⟨hn,fun j=>?_⟩
  have he := localize_degrees p.valid p.ranks p.rank_valid B (C B)
  change ((localize p.valid p.ranks p.rank_valid B (C B)).value.dag.degrees)[j.val] ≤ Q
  rw [he]
  exact hd j

-- Sketch: evaluate the local circuit on the actual moved positive
-- loads. Use the finite service's cost-relative derivative error
-- at the accuracy selected for this live block. Empty fibers use
-- the exact padding-only response proof.
theorem circuit_live (k : ℕ) (B₀ : Fin K) (Q : ℕ) (hQ : 1≤Q)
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
      let b := liveBits P N C p c k B₀ Q r v
      LeafRep b literal (input z) z ∧
        ∀ j, evalExact (cost z) j =
          signedReal b (finiteService b (p.table.get B₀) literal (input z)).gradient[j.val])
    {data : Cache.Data ℝ c.saddle.N c.saddle.p c.saddle.q} {st : Cache.State ℝ c.saddle.N c.saddle.p c.saddle.q}
    (hd : data.Rep c.saddle) (hst : st.Rep c.saddle r v) :
    let i := liveBlock P N C c B₀
    let index := liveIndex P N C p c B₀
    ∃ w', evalExact (Cache.responseM (data.guarded (margin c k)) st (axisIndex c.saddle i)
      (Oracle.blockMapM index (src c i index) cost) (R c) (tolerance c k/2) (B c k i) (B c k i+B c k i)) =
        some (st,w') ∧ c.saddle.IsApproxBlockResponse r v i (tolerance c k) w' ∧
          ∀ j, |w' j| ≤ R c := by
  let i := liveBlock P N C c B₀
  let index := liveIndex P N C p c B₀
  have hload : (src c i index).loads=true := by
    change Oracle.isLoadKey _ (Oracle.blockAt (y:=c.s.y) c.hyp c.active.ipm.1.tau_pos.le
      (loadBlock (y:=c.s.y) c.hyp c.active.ipm.1.tau_pos.le B₀))=true
    rw [loadBlock_at]
    rfl
  by_cases hl : 0 < width p.layout B₀
  · refine grouped_live c k i index hl hload hk hr hlive cost (liveCurvature P N C p c B₀) ?_ hd hst
    intro x hx hdom
    let z := Oracle.movedValues (src c i index) (fun j=>x (.inr (index.symm j)))
    let η := probeAccuracy c k i index r v
    let b := liveBits P N C p c k B₀ Q r v
    have hη : 0<η := (probeAccuracy_bounds c k i index r v).1
    have hz : z ∈ posOrthant := Oracle.movedValues_pos _ _
      (Oracle.source_base_pos c.hyp c.active.ipm.1.tau_pos.le i index)
    have hs : (p.table.get B₀).SafeAtZero := by
      rw [p.table_valid B₀]
      exact localize_safe p.valid p.ranks p.rank_valid B₀ (C B₀)
    have ⟨hsize,hdeg⟩ := prepared_bounds P C p B₀ Q hn hdegree
    have ⟨hb,hbits⟩ := precisionBits_enough (Q:=Q) hη
    have ⟨hrep,hvalue⟩ := hword x hx hdom
    have he := weighted_finite (p.table.get B₀) hs z hz Q hQ hsize hdeg hη b hb hbits literal (input z) hrep
    dsimp only
    intro j
    have hv : evalExact (cost z) j =
        signedReal b (finiteService b (p.table.get B₀) literal (input z)).gradient[j.val] := hvalue j
    change |evalExact (cost z) j - costGrad (localC c i index) z j| * z j ≤ η*localC c i index z
    rw [hv, liveCost_eq P N C p c B₀]
    exact he j
  · exact exact_live c k i index (Or.inr (by omega)) hk hr hlive cost hd hst

end BlockFlow.Applications.Circuit.Local
