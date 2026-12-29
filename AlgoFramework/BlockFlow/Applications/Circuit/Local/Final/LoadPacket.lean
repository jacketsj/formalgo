import BlockFlow.Applications.Circuit.Local.Final.Block
import BlockFlow.Applications.Circuit.Local.Final.Rational

/-! # Represented local packet at the final F check -/
namespace BlockFlow.Applications.Circuit.Local.Final
open Engine BlockFlow.Spec BlockFlow.Gen.Curvature
open BlockFlow.Ipm.Nonlinear BlockFlow.Ipm.Nonlinear.CostTable
open BlockFlow.Ipm.Nonlinear.Cache.Live
open Rbcd Rbcd.BlockSolver Rbcd.Budget BlockFlow.Ipm.Nonlinear.Refine
open Precision Precision.Rational

set_option maxHeartbeats 1000000
set_option maxRecDepth 2048

variable {n m J K : ℕ} (P : Partition m J K) (N : Network n m)
  (C : ∀ B,BlockCost P.block B) (p : Prepared P.block C)
  {d : Problem (problem P N C)} {q : ℝ} {overlap : ℕ} (c : Call d q overlap)

/-- The packet provides exactly one local gradient request at the
moved point. Its scaled result has the common F-check interpretation. -/
noncomputable def packetLoadEstimate (W Q : Nat) (ε : ℝ) (B : Fin K) (r : Fin c.saddle.N→ℝ)
    (rs : List RatRow) (input : Fin (width p.layout B)→SignedRatio.Ratio) :
    Fin (width p.layout B)→ℝ :=
  let i := liveBlock P N C c B
  let index := liveIndex P N C p c B
  let s := src c i index
  blockEstimate c i index (fun _=>pure (packetGradient W Q s (p.table.get B) ε rs input)) r

-- Sketch: the block arithmetic makes just one possible cost call.
-- At its moved input the two finite packets agree with the adaptive
-- service, so the resulting scaled array agrees entry by entry.
theorem packetLoadEstimate_eq (W Q : Nat) (ε : ℝ) (B : Fin K) (r : Fin c.saddle.N→ℝ)
    (rs : List RatRow) (hrows : RowsRep W (p.table.get B).dag rs)
    (input : Fin (width p.layout B)→SignedRatio.Ratio)
    (hQ : 1≤Q) (hn : (C B).circuit.size≤Q)
    (hdegree : ∀ j : Fin (C B).circuit.size,(C B).circuit.dag.degrees[j.val]≤Q)
    (hinput : let i := liveBlock P N C c B
      let index := liveIndex P N C p c B
      let z := Oracle.movedValues (src c i index) (fun j=>r (index.symm j).val)
      ∀ j, SignedRatio.model (input j)=z j ∧ SignedRatio.Fits (input j) W) :
    packetLoadEstimate P N C p c W Q ε B r rs input =
      loadEstimate P N C p c Q ε B r := by
  let i := liveBlock P N C c B
  let index := liveIndex P N C p c B
  let s := src c i index
  let z := Oracle.movedValues s (fun j=>r (index.symm j).val)
  have hp : z∈posOrthant := Oracle.movedValues_pos _ _
    (Oracle.source_base_pos c.hyp c.active.ipm.1.tau_pos.le i index)
  have hs : (p.table.get B).SafeAtZero := by
    rw [p.table_valid B]
    exact localize_safe p.valid p.ranks p.rank_valid B (C B)
  obtain ⟨hsize,hdeg⟩ := prepared_bounds P C p B Q hn hdegree
  have he := packetGradient_eq W Q s (p.table.get B) ε rs hrows input z
    (fun j=>(hinput j).1) (fun j=>(hinput j).2) hp hs hQ hsize hdeg
  unfold packetLoadEstimate loadEstimate blockEstimate
  simp only [Oracle.blockM_eval,Oracle.blockValue,evalExact_pure]
  change (fun j=>s.base j/(s.alpha*s.h)*
    (s.tau*(if s.loads then packetGradient W Q s (p.table.get B) ε rs input else fun _=>0) j+
      s.linear j-s.mult j/z j-s.price j)) = _
  rw [he]

end BlockFlow.Applications.Circuit.Local.Final
