import BlockFlow.Applications.Circuit.Local.Completed
import BlockFlow.Ipm.Nonlinear.Cache.Live.StoredGrouped

/-! # The grouped rational circuit family at a selected tolerance -/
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

variable (k Q : ℕ) (ω : ℝ)
  (data : Cache.Data ℝ c.saddle.N c.saddle.p c.saddle.q)
  (state : (Fin c.saddle.N→ℝ) → (Fin c.saddle.p→ℝ) → Cache.State ℝ c.saddle.N c.saddle.p c.saddle.q)

/-- The full grouped observation selects the original indexed circuit
only for a load key. The other blocks have no cost derivative callback. -/
noncomputable def familyResponseAt : Response c.saddle := fun r v i =>
  match Oracle.blockAt (y:=c.s.y) c.hyp c.active.ipm.1.tau_pos.le i with
  | .inr (.inr B) =>
    observedAt c k (liveBlock P N C c B) (liveIndex P N C p c B) ω r data (state r v)
      (completedCostAt P N C p c k B Q ω r v)
  | _ => observedAt c k i (Oracle.fiberIndex c.saddle i) ω r data (state r v)
      (fun _=>pure fun _=>0)

-- Sketch: decode the load block key and retain the local circuit order.
theorem familyResponseAt_load (B : Fin K) (r : Fin c.saddle.N→ℝ) (v : Fin c.saddle.p→ℝ) :
    familyResponseAt P N C p c k Q ω data state r v (liveBlock P N C c B) =
      observedAt c k (liveBlock P N C c B) (liveIndex P N C p c B) ω r data (state r v)
        (completedCostAt P N C p c k B Q ω r v) := by
  simp only [familyResponseAt,liveBlock,loadBlock_at]

-- Sketch: both flow and slack keys use the padding-only cost callback.
theorem familyResponseAt_nonload (i : Fin c.saddle.q) (r : Fin c.saddle.N→ℝ) (v : Fin c.saddle.p→ℝ)
    (hnon : (src c i (Oracle.fiberIndex c.saddle i)).loads=false) :
    familyResponseAt P N C p c k Q ω data state r v i =
      observedAt c k i (Oracle.fiberIndex c.saddle i) ω r data (state r v)
        (fun _=>pure fun _=>0) := by
  change Oracle.isLoadKey _ (Oracle.blockAt (y:=c.s.y) c.hyp c.active.ipm.1.tau_pos.le i)=false at hnon
  cases hkey : Oracle.blockAt (y:=c.s.y) c.hyp c.active.ipm.1.tau_pos.le i with
  | inl => simp only [familyResponseAt,hkey]
  | inr key =>
    cases key with
    | inl => simp only [familyResponseAt,hkey]
    | inr => rw [hkey] at hnon; contradiction

-- Sketch: each load key has the original local circuit enumeration.
-- All other keys have no load oracle, so the exact branch of the
-- grouped theorem applies. Only represented cache states are needed.
theorem family_grouped (hQ : 1≤Q) (hω : 0 < ω)
    (hn : ∀ B, (C B).circuit.size≤Q)
    (hdegree : ∀ B (j : Fin (C B).circuit.size), (C B).circuit.dag.degrees[j.val]≤Q)
    (hd : data.Rep c.saddle)
    (hst : ∀ r v, c.saddle.Dom r →
      (∑ a, |r a|)+∑ j, |v j| < cutoff (initialBound c) → (state r v).Rep c.saddle r v) :
    GroupedImplementation c k ω
      (familyResponseAt P N C p c k Q ω data state) := by
  intro r v hr hlive i
  cases hkey : Oracle.blockAt (y:=c.s.y) c.hyp c.active.ipm.1.tau_pos.le i with
  | inl e =>
    let index := Oracle.fiberIndex c.saddle i
    refine ⟨_,index,data,state r v,fun _=>pure fun _=>0,hd,hst r v hr hlive,?_,?_⟩
    · simp only [familyResponseAt,hkey,index]
    · intro hload _
      change Oracle.isLoadKey _ (Oracle.blockAt (y:=c.s.y) c.hyp c.active.ipm.1.tau_pos.le i)=true at hload
      rw [hkey] at hload
      contradiction
  | inr key =>
    cases key with
    | inl e =>
      let index := Oracle.fiberIndex c.saddle i
      refine ⟨_,index,data,state r v,fun _=>pure fun _=>0,hd,hst r v hr hlive,?_,?_⟩
      · simp only [familyResponseAt,hkey,index]
      · intro hload _
        change Oracle.isLoadKey _ (Oracle.blockAt (y:=c.s.y) c.hyp c.active.ipm.1.tau_pos.le i)=true at hload
        rw [hkey] at hload
        contradiction
    | inr B =>
      have hi : i = liveBlock P N C c B := by
        apply (Ipm.Saddle.blockNum _).symm.injective
        change Oracle.blockAt (y:=c.s.y) c.hyp c.active.ipm.1.tau_pos.le i =
          Oracle.blockAt (y:=c.s.y) c.hyp c.active.ipm.1.tau_pos.le
            (loadBlock (y:=c.s.y) c.hyp c.active.ipm.1.tau_pos.le B)
        rw [hkey,loadBlock_at]
      subst i
      let i := liveBlock P N C c B
      let index := liveIndex P N C p c B
      let cost := completedCostAt P N C p c k B Q ω r v
      refine ⟨_,index,data,state r v,cost,hd,hst r v hr hlive,?_,?_⟩
      · exact familyResponseAt_load P N C p c k Q ω data state B r v
      · intro _ _
        refine ⟨⟨_,liveCurvature P N C p c B⟩,?_⟩
        intro x _ _
        let z := Oracle.movedValues (src c i index) (fun j=>x (.inr (index.symm j)))
        have hp : z∈posOrthant := Oracle.movedValues_pos _ _
          (Oracle.source_base_pos c.hyp c.active.ipm.1.tau_pos.le i index)
        exact completedCostAt_error P N C p c k B Q hQ ω hω (hn B) (hdegree B)
          r v z hp

-- Sketch: specialize the family observation to the tighter solve
-- tolerance and use the common-grid rounding acceptance theorem.
theorem family_stored_callApprox (hQ : 1≤Q)
    (hn : ∀ B, (C B).circuit.size≤Q)
    (hdegree : ∀ B (j : Fin (C B).circuit.size), (C B).circuit.dag.degrees[j.val]≤Q)
    (hd : data.Rep c.saddle)
    (hst : ∀ r v, c.saddle.Dom r →
      (∑ a, |r a|)+∑ j, |v j| < cutoff (initialBound c) → (state r v).Rep c.saddle r v)
    (hk : BlockWidth (problem P N C) k) (grid : Nat)
    (hgrid : 2^storedBits c k ≤ grid) :
    CallApprox c k (storedResponse c grid
      (familyResponseAt P N C p c k Q (storedTolerance c k) data state)) :=
  stored_grouped_callApprox c k hk grid hgrid _
    (family_grouped P N C p c k Q (storedTolerance c k) data state
      hQ (storedTolerance_pos c k hk) hn hdegree hd hst)

end BlockFlow.Applications.Circuit.Local
