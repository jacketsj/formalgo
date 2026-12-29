import BlockFlow.Impl.Finite.OuterPoint
import BlockFlow.MaxFlow.Driver.Threshold
import BlockFlow.MaxFlow.Start.View

/-! The reduced starting flow is half-integral. On an even outer
grid it can be written exactly, together with its slacks, loads
and zero prices. No perturbation of the initial stage is needed. -/

namespace BlockFlow.Impl.Finite.Outer

open Engine Engine.Library Engine.GridBracket Engine.FixedGrid
open BlockFlow.Gen BlockFlow.Gen.Curvature BlockFlow.Ipm.Loop BlockFlow.Ipm.Driver

/-- Convert a half-integral starting flow and integral upper
bounds to the outer grid S=2H. The reduced instance has one
unit-coefficient group per edge, so the load array equals flow. -/
def initialPlan (n m H : ℕ) (f U : Vector ℤ m) : Charged (PointData n m m) :=
  (tabulatePlan (fun e : Fin m => Charged.pay 4 (H*f[e.val].toNat))).thenDo fun a =>
  (tabulatePlan (fun e : Fin m => Charged.pay 6 (H*(2*U[e.val]-f[e.val]).toNat))).thenDo fun b =>
  (Charged.pay n (Vector.replicate n (0,0))).thenDo fun z =>
  (Charged.pay m (Vector.replicate m (0,0))).thenDo fun w =>
    Charged.pay 1 ⟨a,b,a,z,w,w⟩

/-- The two represented primal vectors hold exactly the scaled
half-integer words; the load and price vectors share their values. -/
-- Sketch: Erase the two charged tabulations and allocations.
theorem initialPlan_value (n m H : ℕ) (f U : Vector ℤ m) :
    (initialPlan n m H f U).value =
      ⟨Vector.ofFn (fun e => H*f[e.val].toNat),
       Vector.ofFn (fun e => H*(2*U[e.val]-f[e.val]).toNat),
       Vector.ofFn (fun e => H*f[e.val].toNat),
       Vector.replicate n (0,0),Vector.replicate m (0,0),Vector.replicate m (0,0)⟩ := by
  simp only [initialPlan,Charged.thenDo_value,tabulatePlan_value,Charged.pay_value]

/-- Initial grid conversion visits each edge twice and allocates
only the two zero-price arrays. -/
-- Sketch: Add the two tabulation costs and the shared zero vectors.
theorem initialPlan_cost (n m H : ℕ) (f U : Vector ℤ m) :
    (initialPlan n m H f U).cost = n+19*m+5 := by
  simp only [initialPlan,Charged.thenDo_cost,tabulatePlan_cost,Charged.pay_cost,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]
  omega

/-- Exact half-grid readout whenever the signed input is nonnegative. -/
-- Sketch: Cancel H from the represented numerator and grid scale.
theorem halfGrid_value (H : ℕ) (hH : 0 < H) (z : ℤ) (hz : 0 ≤ z) :
    point (2*H) (H*z.toNat) = (z:ℝ)/2 := by
  have h : ((z.toNat:ℕ):ℝ) = (z:ℝ) := by exact_mod_cast Int.toNat_of_nonneg hz
  have hH' : (H:ℝ) ≠ 0 := by exact_mod_cast hH.ne'
  simp only [point,Nat.cast_mul,Nat.cast_ofNat,h]
  field_simp

/-- Decode the half-integral initialization at each original lifted
coordinate. The capacities and doubled seed are supplied as
already represented vectors. -/
-- Sketch: Substitute each generated numerator and cancel H.
theorem initialPlan_primal (n m H : ℕ) (hH : 0 < H) (f U : Vector ℤ m)
    (hf : ∀ e : Fin m, 0 ≤ f[e.val]) (hs : ∀ e : Fin m, 0 ≤ 2*U[e.val]-f[e.val])
    (i : Fin m ⊕ Fin m ⊕ Fin m) :
    (initialPlan n m H f U).value.primal (2*H) i =
      (match i with
       | .inl e => (f[e.val]:ℝ)/2
       | .inr (.inl e) => (U[e.val]:ℝ)-(f[e.val]:ℝ)/2
       | .inr (.inr j) => (f[j.val]:ℝ)/2) := by
  rw [initialPlan_value]
  rcases i with e | (e | j)
  · simp only [PointData.primal,PointData.primalNum,Vector.getElem_ofFn]
    exact halfGrid_value H hH _ (hf e)
  · simp only [PointData.primal,PointData.primalNum,Vector.getElem_ofFn]
    rw [halfGrid_value H hH _ (hs e)]
    push_cast
    ring
  · simp only [PointData.primal,PointData.primalNum,Vector.getElem_ofFn]
    exact halfGrid_value H hH _ (hf j)

/-- The stored initial prices all decode to zero. -/
-- Sketch: Both shared zero vectors contain only zero signed numerators.
theorem initialPlan_prices (n m H : ℕ) (f U : Vector ℤ m) :
    (initialPlan n m H f U).value.prices (2*H) = fun _ => 0 := by
  rw [initialPlan_value]
  funext i
  rcases i with e | (e | j) <;>
    simp only [PointData.prices,PointData.priceNum,Vector.getElem_replicate,value,raw,Nat.cast_zero,sub_self,zero_div]

end BlockFlow.Impl.Finite.Outer

namespace BlockFlow.MaxFlow.Input

open Engine Engine.Library Engine.GridBracket Engine.FixedGrid
open BlockFlow.Gen BlockFlow.Gen.Curvature BlockFlow.Ipm.Loop BlockFlow.Ipm.Driver
open BlockFlow.Ipm.Start BlockFlow.Impl.Finite.Outer BlockFlow.Gen.BinaryRounding
open BlockFlow.Gen.ForestRoute

variable (P : Input)

/-- Actual finite starting point at any positive even grid. The
upper bounds come from the already retained exact setup. -/
def finiteInitialPlan (orig : Euler.Input P.n P.m) (cap : Vector ℕ P.m) (F H : ℕ)
    (a : P.Setup) : Charged (PointData P.n P.redEdges P.redEdges) :=
  (P.startPlan orig cap F).thenDo fun f => initialPlan P.n P.redEdges H f a.data.upper

/-- The resulting point is exactly the lifted reduced start on
the common outer grid. -/
-- Sketch: Interpret the checked doubled starting flow and upper
-- capacities; strict feasibility gives both nonnegative integer
-- numerators, while the singleton unit group makes loads equal flows.
theorem finiteInitialPlan_model (orig : Euler.Input P.n P.m) (cap : Vector ℕ P.m)
    (ho : storedGraph orig=P.G) (hc : vectorFn cap=P.cap)
    (F H : ℕ) (hH : 0 < H) (hF : F ≤ P.capSum) (hcap : ∀ e, 0 < P.cap e)
    (a : P.Setup) (ha : Setup.Rep P F a) :
    let d := P.thresholdProblem F hF hcap
    (P.finiteInitialPlan orig cap F H a).value.model (2*H) (d.schedule.stage (.penalty 0))
      (9*P.redEdges) = startPoint d.schedule (liftStart (P.reduced F hcap) (P.start F)) := by
  intro d
  let q := (P.finiteInitialPlan orig cap F H a).value
  let f := (P.startPlan orig cap F).value
  let I := P.reduced F hcap
  have hf (e : Fin P.redEdges) : (f[e.val]:ℝ)=2*P.start F e := P.startPlan_entry orig cap ho hc F e
  have hU (e : Fin P.redEdges) : (a.data.upper[e.val]:ℝ)=I.upper e := by
    have he := congrFun ha.grid.upper e
    change a.data.upper[e.val]=_ at he
    rw [he, P.reduced_upper_int F hcap]
  have hp (e : Fin P.redEdges) : 0 ≤ f[e.val] := by
    have hh := (d.feasible.1 e).1
    change 0 < P.start F e at hh
    exact_mod_cast (show 0 ≤ (f[e.val]:ℝ) by rw [hf]; linarith)
  have hs (e : Fin P.redEdges) : 0 ≤ 2*a.data.upper[e.val]-f[e.val] := by
    have hh := (d.feasible.1 e).2
    change P.start F e<I.upper e at hh
    have h : 0 ≤ ((2*a.data.upper[e.val]-f[e.val]:ℤ):ℝ) := by
      push_cast
      rw [hU,hf]
      linarith
    exact_mod_cast h
  have hq : q = (initialPlan P.n P.redEdges H f a.data.upper).value := rfl
  change q.model (I:=I) (2*H) (d.schedule.stage (.penalty 0)) (9*P.redEdges) =
    startPoint d.schedule (liftStart I (P.start F))
  rw [PointData.model,startPoint,enterStage,IpmState.mk.injEq]
  refine ⟨?_, ?_, rfl, rfl⟩
  · funext i
    change Fin P.redEdges ⊕ Fin P.redEdges ⊕ Fin P.redEdges at i
    change q.primal (2*H) i = _
    rw [hq,initialPlan_primal P.n P.redEdges H hH f a.data.upper hp hs i]
    rcases i with e | (e | j)
    · change (f[e.val]:ℝ)/2=P.start F e-0
      rw [hf]
      ring
    · change (a.data.upper[e.val]:ℝ)-(f[e.val]:ℝ)/2=I.upper e-P.start F e
      rw [hU,hf]
      ring
    · change (f[j.val]:ℝ)/2=I.load (P.start F) j
      rw [P.reduced_load F hcap,hf]
      ring
  · change q.prices (2*H) = fun _ => 0
    rw [hq,initialPlan_prices]

/-- The represented initial state satisfies the active driver
invariant with the full initial refinement budget. -/
-- Sketch: Rewrite the exact initialization to the mathematical
-- start point and invoke the existing start theorem.
theorem finiteInitial_active (orig : Euler.Input P.n P.m) (cap : Vector ℕ P.m)
    (ho : storedGraph orig=P.G) (hc : vectorFn cap=P.cap)
    (F H : ℕ) (hH : 0 < H) (hF : F ≤ P.capSum) (hcap : ∀ e, 0 < P.cap e)
    (a : P.Setup) (ha : Setup.Rep P F a) :
    let d := P.thresholdProblem F hF hcap
    ActiveInv d.schedule (costGrad (P.reduced F hcap).totalCost) d.ε (.penalty 0)
      d.schedule.refinements ((P.finiteInitialPlan orig cap F H a).value.model (2*H)
        (d.schedule.stage (.penalty 0)) (9*P.redEdges)) := by
  intro d
  rw [P.finiteInitialPlan_model orig cap ho hc F H hH hF hcap a ha]
  exact initial_inv d.bounds d.facts

/-- Exact reduced initialization has linear structural work. -/
-- Sketch: Sum the doubled-start plan and the grid conversion.
theorem finiteInitialPlan_cost (orig : Euler.Input P.n P.m) (cap : Vector ℕ P.m)
    (F H : ℕ) (a : P.Setup) : (P.finiteInitialPlan orig cap F H a).cost  ≤  P.n+59*P.redEdges+5 := by
  have hf := P.startPlan_cost orig cap F
  simp only [finiteInitialPlan,Charged.thenDo_cost,initialPlan_cost]
  omega

end BlockFlow.MaxFlow.Input
