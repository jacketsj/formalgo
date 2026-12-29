import BlockFlow.Applications.Circuit.Local.RationalAt

/-! # Complete the rational packet observation on all real probes

The mathematical response guarantee requires arbitrary real probes.
The completion uses the prescribed leaf rounding on every real
input. At represented positive inputs it agrees with the rational
packet executor; the finite program itself never calls this completion. -/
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


/-- Proof-only completion of the rational packet observation. -/
noncomputable def completedCostAt (k : ℕ) (B : Fin K) (Q : Nat) (ω : ℝ)
    (r : Fin c.saddle.N→ℝ) (v : Fin c.saddle.p→ℝ) :
    Oracle.CostCall ℝ (width p.layout B) :=
  fun z=>
    let b := liveBitsAt P N C p c k B Q ω r v
    pure (fun j=>signedReal b (finiteService b (p.table.get B) (literalRound b)
      (fun j=>literalRound b (z j))).gradient[j.val])

-- Sketch: every positive represented leaf normalizes to the same
-- word as its mathematical rounding, hence the actual packet
-- evaluator has exactly the completed observation at this query.
theorem completedCostAt_eq (k : ℕ) (B : Fin K) (W Q : Nat) (hQ : 1≤Q)
    (ω : ℝ) (hω : 0 < ω)
    (hn : (C B).circuit.size≤Q)
    (hdegree : ∀ j : Fin (C B).circuit.size, (C B).circuit.dag.degrees[j.val]≤Q)
    (r : Fin c.saddle.N→ℝ) (v : Fin c.saddle.p→ℝ)
    (rs : List RatRow) (hrows : RowsRep W (p.table.get B).dag rs)
    (leaves : Oracle.Vec ℝ (width p.layout B)→Fin (width p.layout B)→SignedRatio.Ratio)
    (z : Fin (width p.layout B)→ℝ) (hp : z∈posOrthant)
    (hz : ∀ j, SignedRatio.model (leaves z j)=z j ∧ SignedRatio.Fits (leaves z j) W) :
    completedCostAt P N C p c k B Q ω r v z =
      rationalCostAt P N C p c k B W Q ω r v rs leaves z := by
  let b := liveBitsAt P N C p c k B Q ω r v
  have hi : roundedInputs b (leaves z) = fun j=>literalRound b (z j) := by
    funext j
    unfold roundedInputs
    rw [source_value b (leaves z j) (by rw [(hz j).1]; exact (hp j).le), (hz j).1]
  obtain ⟨_,he⟩ := rational_wordAt P N C p c k B W Q hQ ω hω hn hdegree
    r v rs hrows leaves z hp (fun j=>(hz j).1) (fun j=>(hz j).2)
  unfold completedCostAt rationalCostAt
  apply congrArg pure
  funext j
  have hv : Rational.gradient b W Q (p.table.get B) rs (leaves z) j =
    signedReal b (finiteService b (p.table.get B) (literalRound b) (roundedInputs b (leaves z))).gradient[j.val] := he j
  rw [hi] at hv
  exact hv.symm

-- Sketch: every actual moved input is positive by the source
-- barrier formula. Representability and width are needed only here,
-- at the selected query of the finite packet service.
theorem completedCostAt_moved_eq (k : ℕ) (B : Fin K) (W Q : Nat) (hQ : 1≤Q)
    (ω : ℝ) (hω : 0 < ω)
    (hn : (C B).circuit.size≤Q)
    (hdegree : ∀ j : Fin (C B).circuit.size, (C B).circuit.dag.degrees[j.val]≤Q)
    (r : Fin c.saddle.N→ℝ) (v : Fin c.saddle.p→ℝ)
    (rs : List RatRow) (hrows : RowsRep W (p.table.get B).dag rs)
    (leaves : Oracle.Vec ℝ (width p.layout B)→Fin (width p.layout B)→SignedRatio.Ratio)
    (x : Space c.saddle (liveBlock P N C c B))
    (hz :
      let z := Oracle.movedValues (src c (liveBlock P N C c B) (liveIndex P N C p c B))
        (fun j=>x (.inr ((liveIndex P N C p c B).symm j)))
      ∀ j, SignedRatio.model (leaves z j)=z j ∧ SignedRatio.Fits (leaves z j) W) :
    let z := Oracle.movedValues (src c (liveBlock P N C c B) (liveIndex P N C p c B))
      (fun j=>x (.inr ((liveIndex P N C p c B).symm j)))
    completedCostAt P N C p c k B Q ω r v z =
      rationalCostAt P N C p c k B W Q ω r v rs leaves z := by
  let z := Oracle.movedValues (src c (liveBlock P N C c B) (liveIndex P N C p c B))
      (fun j=>x (.inr ((liveIndex P N C p c B).symm j)))
  have hp : z∈posOrthant := Oracle.movedValues_pos _ _
    (Oracle.source_base_pos c.hyp c.active.ipm.1.tau_pos.le _ _)
  exact completedCostAt_eq P N C p c k B W Q hQ ω hω hn hdegree r v rs hrows leaves z hp hz

-- Sketch: literal rounding satisfies the leaf representation at
-- every positive query; use the shared weighted derivative error.
theorem completedCostAt_error (k : ℕ) (B : Fin K) (Q : ℕ) (hQ : 1≤Q)
    (ω : ℝ) (hω : 0 < ω)
    (hn : (C B).circuit.size≤Q)
    (hdegree : ∀ j : Fin (C B).circuit.size, (C B).circuit.dag.degrees[j.val]≤Q)
    (r : Fin c.saddle.N→ℝ) (v : Fin c.saddle.p→ℝ)
    (z : Fin (width p.layout B) → ℝ) (hp : z∈posOrthant) :
    let i := liveBlock P N C c B
    let index := liveIndex P N C p c B
    ∀ j, |evalExact (completedCostAt P N C p c k B Q ω r v z) j -
      costGrad (localC c i index) z j| * z j ≤
      probeAccuracyAt c k i index ω r v * localC c i index z := by
  let b := liveBitsAt P N C p c k B Q ω r v
  exact circuit_errorAt P N C p c k B Q hQ ω hω hn hdegree r v
    (completedCostAt P N C p c k B Q ω r v) z hp (literalRound b)
    (fun j=>literalRound b (z j))
    ⟨⟨fun a _=>literal_valid b a,fun j=>literal_valid b (z j)⟩,fun _=>rfl⟩

end BlockFlow.Applications.Circuit.Local
