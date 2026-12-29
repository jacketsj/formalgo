import BlockFlow.Applications.Circuit.Local.FamilyAt
import BlockFlow.Ipm.Nonlinear.Cache.Live.Canonical
import BlockFlow.Ipm.Nonlinear.Cache.Live.StoredAnswer

/-! # Concrete local circuit answer at the common stored tolerance

Use the designated local circuit layout and literal-rounding
observation. The answer theorem identifies the actual successful
dense search with its stored response, keeping any caller-supplied
bijection for the local output slots. -/
namespace BlockFlow.Applications.Circuit.Local
open Engine Engine.FixedGrid BlockFlow.Spec BlockFlow.Gen.Curvature
open BlockFlow.Ipm.Nonlinear BlockFlow.Ipm.Nonlinear.CostTable
open BlockFlow.Ipm.Nonlinear.Cache.Live
open Rbcd Rbcd.BlockSolver Rbcd.BlockSolver.Arithmetic Rbcd.BlockSolver.GridResponse
open Rbcd.Budget BlockFlow.Ipm.Nonlinear.Refine
open Precision Precision.FloatWords Precision.FloatWords.Ratio

set_option maxHeartbeats 1000000
set_option maxRecDepth 2048

variable {n m J K : ℕ} (P : Partition m J K) (N : Network n m)
  (C : ∀ B,BlockCost P.block B) (p : Prepared P.block C)
  {d : Problem (problem P N C)} {q : ℝ} {overlap : ℕ} (c : Call d q overlap)

-- Sketch: the exact canonical cache provides the required static
-- and state representations at every mathematical input.
theorem canonical_family_grouped (k Q : Nat) (ω : ℝ) (hQ : 1≤Q) (hω : 0<ω)
    (hn : ∀ B,(C B).circuit.size≤Q)
    (hdegree : ∀ B (j : Fin (C B).circuit.size),(C B).circuit.dag.degrees[j.val]≤Q) :
    GroupedImplementation c k ω
      (familyResponseAt P N C p c k Q ω (Cache.Data.canonical c.saddle)
        (Cache.State.canonical c.saddle)) :=
  family_grouped P N C p c k Q ω (Cache.Data.canonical c.saddle) (Cache.State.canonical c.saddle)
    hQ hω hn hdegree (Cache.Data.canonical_rep c.saddle) (fun r v _ _=>Cache.State.canonical_rep c.saddle r v)

variable (data : Cache.Data ℝ c.saddle.N c.saddle.p c.saddle.q)
  (state : (Fin c.saddle.N→ℝ) → (Fin c.saddle.p→ℝ) → Cache.State ℝ c.saddle.N c.saddle.p c.saddle.q)

-- Sketch: the prepared load block uses its actual completed circuit
-- callback. Literal rounding gives the leaf representation at every
-- probe. Success at the tighter tolerance identifies the dense answer
-- in the original local member order.
theorem family_load_answer (k Q grid : Nat) (B : Fin K)
    (hQ : 1≤Q) (hn : (C B).circuit.size≤Q)
    (hdegree : ∀ j : Fin (C B).circuit.size,(C B).circuit.dag.degrees[j.val]≤Q)
    (hk : BlockWidth (problem P N C) k) (r : Fin c.saddle.N→ℝ) (v : Fin c.saddle.p→ℝ)
    (hr : c.saddle.Dom r) (hlive : (∑ a, |r a|)+∑ j, |v j| < cutoff (initialBound c))
    (hd : data.Rep c.saddle) (hst : (state r v).Rep c.saddle r v) :
    let i := liveBlock P N C c B
    let index := liveIndex P N C p c B
    let ω := storedTolerance c k
    let cost := completedCostAt P N C p c k B Q ω r v
    ∃ z, evalExact (Cache.localResponseM (data.guarded (margin c k)) (state r v)
      (Cache.layoutFromIndex index) (Oracle.blockMapM index (src c i index) cost) (R c) (ω/2)
      (bitsAt c k i ω) (bitsAt c k i ω+bitsAt c k i ω))=some (state r v,z) ∧
      (Cache.answerWords grid index z).length=width p.layout B ∧
      ∀ a : Fiber c.saddle i, value grid (Storage.read (Cache.answerWords grid index z) (index a).val)=
        storedResponse c grid (familyResponseAt P N C p c k Q ω data state) r v i a.val := by
  let i := liveBlock P N C c B
  let index := liveIndex P N C p c B
  let ω := storedTolerance c k
  let b := liveBitsAt P N C p c k B Q ω r v
  let cost := completedCostAt P N C p c k B Q ω r v
  obtain ⟨w,he,_,_⟩ := circuit_liveAt P N C p c k B Q hQ ω (storedTolerance_pos c k hk)
    hn hdegree hk hr hlive cost (literalRound b) (fun z j=>literalRound b (z j))
    (fun x _ _=>⟨⟨fun a _=>literal_valid _ _,fun j=>literal_valid _ _⟩,fun _=>rfl⟩) hd hst
  obtain ⟨z,hz,hlen,hread⟩ := answer_of_observed c k i index index ω grid r v data (state r v) cost hd hst he
  refine ⟨z,hz,hlen,fun a=>?_⟩
  rw [hread,storedResponse,familyResponseAt_load P N C p c k Q ω data state B r v]

-- Sketch: flow/slack keys do not invoke the cost gradient. The
-- exact grouped theorem gives success, and the chosen member order
-- may be supplied separately from the canonical local oracle index.
theorem family_nonload_answer (k Q grid : Nat) (i : Fin c.saddle.q) {L : Nat}
    (order : Fiber c.saddle i≃Fin L)
    (hnon : (src c i (Oracle.fiberIndex c.saddle i)).loads=false)
    (hk : BlockWidth (problem P N C) k) (r : Fin c.saddle.N→ℝ) (v : Fin c.saddle.p→ℝ)
    (hr : c.saddle.Dom r) (hlive : (∑ a, |r a|)+∑ j, |v j| < cutoff (initialBound c))
    (hd : data.Rep c.saddle) (hst : (state r v).Rep c.saddle r v) :
    let index := Oracle.fiberIndex c.saddle i
    let ω := storedTolerance c k
    ∃ z, evalExact (Cache.localResponseM (data.guarded (margin c k)) (state r v)
      (Cache.layoutFromIndex order) (Oracle.blockMapM index (src c i index) (fun _=>pure fun _=>0))
      (R c) (ω/2) (bitsAt c k i ω) (bitsAt c k i ω+bitsAt c k i ω))=some (state r v,z) ∧
      (Cache.answerWords grid order z).length=L ∧
      ∀ a : Fiber c.saddle i, value grid (Storage.read (Cache.answerWords grid order z) (order a).val)=
        storedResponse c grid (familyResponseAt P N C p c k Q ω data state) r v i a.val := by
  let index := Oracle.fiberIndex c.saddle i
  let ω := storedTolerance c k
  let cost : Oracle.CostCall ℝ (Fintype.card (Fiber c.saddle i)) := fun _=>pure fun _=>0
  obtain ⟨w,he,_,_⟩ := exact_liveAt c k i index ω (storedTolerance_pos c k hk) (Or.inl hnon)
    hk hr hlive cost hd hst
  obtain ⟨z,hz,hlen,hread⟩ := answer_of_observed c k i index order ω grid r v data (state r v) cost hd hst he
  refine ⟨z,hz,hlen,fun a=>?_⟩
  rw [hread,storedResponse,familyResponseAt_nonload P N C p c k Q ω data state i r v hnon]

end BlockFlow.Applications.Circuit.Local
