import BlockFlow.Impl.Finite.OuterThreshold

/-! Uniform work on complete finite threshold paths. Setup and
seed costs are deterministic. Every actually reached callback
contributes its own three recorded work counters. Arbitrary
replies remain within the explicit public fuel and work caps. -/

namespace BlockFlow.MaxFlow.Input
open Engine Engine.Library BlockFlow.Gen BlockFlow.Gen.Curvature
open BlockFlow.Gen.BinaryRounding BlockFlow.Gen.ForestRoute
open BlockFlow.Ipm.Driver BlockFlow.Ipm.Loop BlockFlow.Impl.Finite.Outer

variable (P : Input) {Q : Type} {R : Q → Type}
variable (F : ℕ) (hF : F ≤ P.capSum) (hcap : ∀ e, 0 < P.cap e)

include hF hcap

/-- The finite loop from a prepared threshold shares its one
initialization allowance across every completed reply path. -/
-- Sketch: Add the exact seed construction to the three-counter
-- bounded-loop theorem using each actual step's uniform work.
theorem finiteFromSetup_work (orig : Euler.Input P.n P.m) (cap : Vector ℕ P.m)
    (H : ℕ) (b : P.Setup) (hb : Setup.Rep P F b) (call : P.FiniteRefine R)
    (B : FiniteWork) (hcall : FiniteRefine.Bounded P call B) :
    (P.finiteFromSetup orig cap F H b call).Ensures (fun z => z.work  ≤
      ⟨1,0,P.n+83*P.redEdges+13⟩ + FiniteWork.scale (loopLimits b.ell).fuel (P.finiteActionBill b.ell B)) := by
  have hi := P.finiteSeedPlan_cost orig cap F H b
  have hstep := P.finiteStep_work F hF hcap (2*H) orig b hb call B hcall
  have hl := meterLoop_work (P.finiteStep orig b (2*H) call) none _ hstep (loopLimits b.ell).fuel
    (P.finiteFirstPlan orig cap F H b).value
  unfold finiteFromSetup
  rw [Method.ensures_bind]
  refine hl.weaken ?_
  intro z hz
  apply (Method.ensures_pure _ _).mpr
  apply FiniteWork.add_le_add _ hz
  exact ⟨le_rfl,le_rfl,hi⟩

/-- The actual threshold setup and its computed grid contribute
their exact deterministic integer work to the uniform allowance. -/
-- Sketch: The capacity bit scan, grid-data construction and power
-- computation are all bounded by their public parameters.
theorem finiteThreshold_work (orig : Euler.Input P.n P.m) (cap : Vector ℕ P.m)
    (ho : storedGraph orig=P.G) (hc : vectorFn cap=P.cap) (g : ℕ) (hg : 240 ≤ g)
    (call : P.FiniteProvider R) (B : FiniteWork) (hcall : FiniteProvider.Bounded P g call B) :
    (P.finiteThreshold orig cap F g call).Ensures (fun z => z.work ≤
      P.finiteThresholdBill (scaleBits P.decisionScale) g B) := by
  let b := (P.setupPlan orig cap F).value
  let H := (powerTwoPlan (g*b.ell-1)).value
  have hb := P.setupPlan_rep orig cap F ho hc
  have hS := P.finiteScale_spec F g b hb hg
  have hcb := hcall F hF b hb (2*H) hS.2.1.le
  have hl := P.finiteFromSetup_work F hF hcap orig cap H b hb _ B hcb
  have he : b.ell=(P.bitsPlan cap).value := rfl
  have hsetup : (P.setupPlan orig cap F).cost  ≤  3*P.m+2*b.ell+12+P.gridDataBudget (100*b.ell) := by
    rw [he,setupPlan,Charged.thenDo_cost,Charged.map_cost,P.bitsPlan_cost cap]
    exact Nat.add_le_add_left (P.gridDataPlan_cost orig cap F _) _
  have hpow : (powerTwoPlan (g*b.ell-1)).cost  ≤  2*g*b.ell+1 := by
    rw [powerTwoPlan_cost,Nat.mul_assoc]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) _
  rw [←hb.bits]
  unfold finiteThreshold
  rw [Method.ensures_bind]
  refine hl.weaken ?_
  intro out hout
  apply (Method.ensures_pure _ _).mpr
  unfold finiteThresholdBill
  have h : (⟨2,0,(P.setupPlan orig cap F).cost+(powerTwoPlan (g*b.ell-1)).cost⟩ : FiniteWork)  ≤
      ⟨2,0,3*P.m+2*b.ell+12+P.gridDataBudget (100*b.ell)+(2*g*b.ell+1)⟩ :=
    ⟨le_rfl,le_rfl,Nat.add_le_add hsetup hpow⟩
  have heq : ((⟨2,0,3*P.m+2*b.ell+12+P.gridDataBudget (100*b.ell)+(2*g*b.ell+1)⟩ : FiniteWork)+
        ⟨1,0,P.n+83*P.redEdges+13⟩) =
      ⟨3,0,3*P.m+2*b.ell+12+P.gridDataBudget (100*b.ell)+(2*g*b.ell+1)+P.n+83*P.redEdges+13⟩ := by
    change FiniteWork.add _ _ = _
    let X := 3*P.m+2*b.ell+12+P.gridDataBudget (100*b.ell)+(2*g*b.ell+1)
    change FiniteWork.mk 3 0 (X+(P.n+83*P.redEdges+13)) =
      FiniteWork.mk 3 0 (X+P.n+83*P.redEdges+13)
    exact congrArg (FiniteWork.mk 3 0) (by omega)
  rw [←heq,FiniteWork.add_assoc]
  exact FiniteWork.add_le_add h hout

omit hF hcap

/-- Uniform fair-request allowance for a prepared finite loop. -/
-- Sketch: No setup or deterministic boundary introduces a request;
-- each callback contributes at most its public per-action allowance.
theorem finiteFromSetup_within (orig : Euler.Input P.n P.m) (cap : Vector ℕ P.m) (F H : ℕ)
    (b : P.Setup) (call : P.FiniteRefine R) (price : Q → ℕ) (B : ℕ)
    (hc : ∀ c q, (call c q).Within price B) :
    (P.finiteFromSetup orig cap F H b call).Within price ((loopLimits b.ell).fuel*B) := by
  have hs := P.finiteStep_within orig b (2*H) call price B hc
  exact (meterLoop_within (P.finiteStep orig b (2*H) call) none hs (loopLimits b.ell).fuel
    (P.finiteFirstPlan orig cap F H b).value).bind (m:=0) (fun _ => Method.within_pure _ _)

/-- Request allowance for the actual threshold with computed
static setup. -/
-- Sketch: Use the actual public scale and the bounded callback's
-- uniform request theorem at that threshold.
theorem finiteThreshold_within (orig : Euler.Input P.n P.m) (cap : Vector ℕ P.m)
    (ho : storedGraph orig=P.G) (hc : vectorFn cap=P.cap)
    (g : ℕ) (hg : 240 ≤ g) (call : P.FiniteProvider R) (price : Q → ℕ) (B : ℕ)
    (hcall : ∀ F, F ≤ P.capSum → ∀ b, Setup.Rep P F b → ∀ S, S ≤ 2^(g*b.ell) →
      ∀ c q, (call F b S c q).Within price B) (hF' : F ≤ P.capSum) :
    (P.finiteThreshold orig cap F g call).Within price ((loopLimits (scaleBits P.decisionScale)).fuel*B) := by
  let b := (P.setupPlan orig cap F).value
  let H := (powerTwoPlan (g*b.ell-1)).value
  have hb := P.setupPlan_rep orig cap F ho hc
  have hS := P.finiteScale_spec F g b hb hg
  rw [←hb.bits]
  exact (P.finiteFromSetup_within orig cap F H b _ price B
    (hcall F hF' b hb (2*H) hS.2.1.le)).bind (m:=0) (fun _ => Method.within_pure _ _)

end BlockFlow.MaxFlow.Input
