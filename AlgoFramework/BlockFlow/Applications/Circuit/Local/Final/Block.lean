import BlockFlow.Applications.Circuit.Local.Final.Adaptive
import BlockFlow.Applications.Circuit.Local.Guarded

/-! # Local F estimates at the retained trial point

The same block arithmetic used by a guarded search applies to the
restriction of an arbitrary trial vector. This time there is no
relative margin premise: the scaled cost-gradient error is absolute. -/
namespace BlockFlow.Applications.Circuit.Local.Final
open Engine BlockFlow.Spec BlockFlow.Gen.Curvature
open BlockFlow.Ipm.Nonlinear BlockFlow.Ipm.Nonlinear.CostTable
open BlockFlow.Ipm.Nonlinear.Cache.Live
open Rbcd Rbcd.BlockSolver Rbcd.Budget BlockFlow.Ipm.Nonlinear.Refine

set_option maxHeartbeats 1000000
set_option maxRecDepth 2048

variable {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap : ℕ} (c : Call d q overlap)

/-- The ordinary scaled F components in their actual local order. -/
noncomputable def blockEstimate {l : Nat} (i : Fin c.saddle.q) (index : Fiber c.saddle i ≃ Fin l)
    (cost : Oracle.CostCall ℝ l) (r : Fin c.saddle.N→ℝ) : Fin l→ℝ :=
  evalExact (Oracle.blockM (src c i index) cost (fun j=>r (index.symm j).val))

-- Sketch: the FSpec lemma identifies the local block evaluation
-- with F of its zero extension; F locality removes the extension.
theorem blockEstimate_exact {l : Nat} (i : Fin c.saddle.q) (index : Fiber c.saddle i ≃ Fin l)
    (cost : Oracle.CostCall ℝ l)
    (hc : Oracle.CostSpec (y:=c.s.y) c.hyp c.active.ipm.1.tau_pos.le i index cost)
    (r : Fin c.saddle.N→ℝ) (a : Fiber c.saddle i) :
    blockEstimate c i index cost r (index a) = c.saddle.F r a.val := by
  have he := congrFun (Oracle.blockMapM_spec (y:=c.s.y) c.hyp c.active.ipm.1.tau_pos.le
    i index cost hc (pack c.saddle i r)) a
  change evalExact (Oracle.blockMapM index (src c i index) cost (fun a=>r a.val)) a =
    c.saddle.F (put c.saddle i 0 (pack c.saddle i r)) a.val at he
  unfold Oracle.blockMapM at he
  rw [evalExact_bind,evalExact_pure] at he
  change blockEstimate c i index cost r (index a) = _ at he
  rw [he]
  apply c.saddle.F_local
  intro x hx
  exact put_pack c.saddle i r ⟨x,hx.trans a.property⟩

-- Sketch: all scalar terms in blockM are shared between the two
-- executions except the scaled derivative contribution on load keys.
theorem blockEstimate_error {l : Nat} (i : Fin c.saddle.q) (index : Fiber c.saddle i ≃ Fin l)
    (exactCost cost : Oracle.CostCall ℝ l)
    (hc : Oracle.CostSpec (y:=c.s.y) c.hyp c.active.ipm.1.tau_pos.le i index exactCost)
    (r : Fin c.saddle.N→ℝ) (ε : ℝ) (hε : 0≤ε)
    (herr : (src c i index).loads=true →
      let z := Oracle.movedValues (src c i index) (fun j=>r (index.symm j).val)
      let s := src c i index
      ∀ j, |s.base j/(s.alpha*s.h)*(s.tau*(evalExact (cost z) j-evalExact (exactCost z) j))|≤ε)
    (a : Fiber c.saddle i) :
    |blockEstimate c i index cost r (index a)-c.saddle.F r a.val|≤ε := by
  rw [← blockEstimate_exact c i index exactCost hc r a]
  simp only [blockEstimate,Oracle.blockM_eval,Oracle.blockValue]
  let s := src c i index
  let z := Oracle.movedValues s (fun j=>r (index.symm j).val)
  let j := index a
  change |s.base j/(s.alpha*s.h)*(s.tau*(if s.loads then evalExact (cost z) else fun _=>0) j+
      s.linear j-s.mult j/z j-s.price j) -
    s.base j/(s.alpha*s.h)*(s.tau*(if s.loads then evalExact (exactCost z) else fun _=>0) j+
      s.linear j-s.mult j/z j-s.price j)|≤ε
  by_cases h : s.loads=true
  · simp only [h,if_true]
    have he := herr h j
    change |s.base j/(s.alpha*s.h)*(s.tau*(evalExact (cost z) j-evalExact (exactCost z) j))|≤ε at he
    convert he using 1
    congr 1
    ring
  · simp [h,hε]

-- Sketch: non-load source keys never request a cost gradient.
theorem blockEstimate_nonload {l : Nat} (i : Fin c.saddle.q) (index : Fiber c.saddle i ≃ Fin l)
    (hload : (src c i index).loads=false)
    (r : Fin c.saddle.N→ℝ) (a : Fiber c.saddle i) :
    blockEstimate c i index (fun _=>pure fun _=>0) r (index a)=c.saddle.F r a.val := by
  apply blockEstimate_exact
  intro z hz a j hj
  have he := Oracle.load_key (y:=c.s.y) c.hyp c.active.ipm.1.tau_pos.le i a
  rw [hj] at he
  change true = (src c i index).loads at he
  rw [hload] at he
  contradiction

variable {n m J K : ℕ} (P : Partition m J K) (N : Network n m)
  (C : ∀ B,BlockCost P.block B) (p : Prepared P.block C)
  {d' : Problem (problem P N C)} {q' : ℝ} {overlap' : ℕ} (a : Call d' q' overlap')

/-- The load block uses two finite circuit evaluations on its moved
values, choosing the finer accuracy from the first value output. -/
noncomputable def loadEstimate (Q : Nat) (ε : ℝ) (B : Fin K) (r : Fin a.saddle.N→ℝ) :
    Fin (width p.layout B)→ℝ :=
  let i := liveBlock P N C a B
  let index := liveIndex P N C p a B
  blockEstimate a i index
    (fun z=>pure (adaptiveGradient Q (src a i index) (p.table.get B) ε z)) r

-- Sketch: the local exact oracle is the gradient of the prepared
-- cost function. The adaptive derivative estimate controls precisely
-- the scaled term in the selected F component.
theorem loadEstimate_error (Q : Nat) (ε : ℝ) (B : Fin K) (r : Fin a.saddle.N→ℝ)
    (hQ : 1≤Q) (hn : (C B).circuit.size≤Q)
    (hdegree : ∀ j : Fin (C B).circuit.size,(C B).circuit.dag.degrees[j.val]≤Q)
    (hε : 0<ε) (f : Fiber a.saddle (liveBlock P N C a B)) :
    |loadEstimate P N C p a Q ε B r (liveIndex P N C p a B f)-a.saddle.F r f.val|≤ε := by
  let i := liveBlock P N C a B
  let index := liveIndex P N C p a B
  let exactCost : Oracle.CostCall ℝ (width p.layout B) := fun z=>pure (costGrad (localC a i index) z)
  let s := src a i index
  let cost : Oracle.CostCall ℝ (width p.layout B) :=
    fun z=>pure (adaptiveGradient Q s (p.table.get B) ε z)
  have hRef : Oracle.CostSpec (y:=a.s.y) a.hyp a.active.ipm.1.tau_pos.le i index exactCost :=
    Oracle.localCost_oracle_spec a.hyp a.active.ipm.1.tau_pos.le d'.curvature rfl i index exactCost
      (fun _ _=>rfl)
  refine blockEstimate_error a i index exactCost cost hRef r ε hε.le (fun _=>?_) f
  dsimp only
  intro j
  let z := Oracle.movedValues s (fun j=>r (index.symm j).val)
  have hp : z∈posOrthant := Oracle.movedValues_pos _ _
    (Oracle.source_base_pos a.hyp a.active.ipm.1.tau_pos.le i index)
  have hs : (p.table.get B).SafeAtZero := by
    rw [p.table_valid B]
    exact localize_safe p.valid p.ranks p.rank_valid B (C B)
  obtain ⟨hsize,hdegree'⟩ := prepared_bounds P C p B Q hn hdegree
  change |s.base j/(s.alpha*s.h)*(s.tau*(adaptiveGradient Q s (p.table.get B) ε z j-
    costGrad (localC a i index) z j))|≤ε
  rw [liveCost_eq P N C p a B]
  exact adaptiveGradient_error Q s (p.table.get B) ε z hs hQ hsize hdegree' hε
    a.active.ipm.1.tau_pos.le a.hyp.α_pos a.hyp.h_pos
    (fun j=>(Oracle.source_base_pos a.hyp a.active.ipm.1.tau_pos.le i index j).le) hp j

end BlockFlow.Applications.Circuit.Local.Final
