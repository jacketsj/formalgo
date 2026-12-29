import BlockFlow.Impl.Finite.OuterController

/-! Bounded finite threshold loop, including its represented exact
setup and starting point. All public caps and the outer grid are
computed from the actual stored original capacities. The only
open component is the fresh per-refinement numerical provider. -/

namespace BlockFlow.MaxFlow.Input
open Engine Engine.Library BlockFlow.Gen BlockFlow.Gen.Curvature
open BlockFlow.Gen.BinaryRounding BlockFlow.Gen.ForestRoute
open BlockFlow.Ipm.Driver BlockFlow.Ipm.Loop BlockFlow.Impl.Finite.Outer
open scoped ENNReal

variable (P : Input) {Q : Type} {R : Q → Type}

/-- The provider may retain threshold-specific public setup and
static sparse graph tables before receiving the finite cursor. -/
abbrev FiniteProvider (R : Q → Type) := ℕ → P.Setup → ℕ → P.FiniteRefine R

/-- Conditional correctness across every legitimate search threshold
and every outer grid of the selected public exponent. -/
def FiniteProvider.Correct (hcap : ∀ e, 0 < P.cap e) (a g : ℕ)
    (call : P.FiniteProvider R) (provide : ∀ q, PMF (R q)) (risk : ℝ≥0∞) : Prop :=
  ∀ F (hF : F ≤ P.capSum) b, Setup.Rep P F b → ∀ S,
    BlockFlow.Ipm.GridTrim.sharpGrid P.decisionScale ≤ S → S ≤ 2^(g*b.ell) →
    FiniteRefine.Correct P F hF hcap a g S (call F b S) provide risk

/-- Uniform all-reply provider work on any valid static threshold
context. The callback handles arbitrary successive point replies. -/
def FiniteProvider.Bounded (g : ℕ) (call : P.FiniteProvider R) (B : FiniteWork) : Prop :=
  ∀ F, F ≤ P.capSum → ∀ b, Setup.Rep P F b → ∀ S, S ≤ 2^(g*b.ell) →
    FiniteRefine.Bounded P (call F b S) B

/-- Retained setup starts the finite controller from one shared
seed and spends the exact public fuel, accumulating all work. -/
def finiteFromSetup (orig : Euler.Input P.n P.m) (cap : Vector ℕ P.m) (F H : ℕ)
    (b : P.Setup) (call : P.FiniteRefine R) : Method R (FiniteMeter (Option P.Answer)) := do
  let c := P.finiteFirstPlan orig cap F H b
  let out ← meterLoop (P.finiteStep orig b (2*H) call) none (loopLimits b.ell).fuel c.value
  pure (out.prepend ⟨1,0,c.cost⟩)

/-- The actual finite threshold initializes from the public setup,
computes a positive even outer-grid scale, and installs the
threshold-specific refinement callback. -/
def finiteThreshold (orig : Euler.Input P.n P.m) (cap : Vector ℕ P.m) (F g : ℕ)
    (call : P.FiniteProvider R) : Method R (FiniteMeter (Option P.Answer)) := do
  let b := P.setupPlan orig cap F
  let H := powerTwoPlan (g*b.value.ell-1)
  let out ← P.finiteFromSetup orig cap F H.value b.value (call F b.value (2*H.value))
  pure (out.prepend ⟨2,0,b.cost+H.cost⟩)

/-- The starting point and exact stage controls plus the two
setup computations and complete action loop fit this allowance. -/
def finiteThresholdBill (ell g : ℕ) (B : FiniteWork) : FiniteWork :=
  ⟨3,0,3*P.m+2*ell+12+P.gridDataBudget (100*ell)+(2*g*ell+1)+
    P.n+83*P.redEdges+13⟩ + FiniteWork.scale (loopLimits ell).fuel (P.finiteActionBill ell B)

variable (F : ℕ) (hF : F ≤ P.capSum) (hcap : ∀ e, 0 < P.cap e)
variable (a g : ℕ)

/-- Ranked finite controller returns a certified answer almost
surely up to the public action count times the local risk. -/
-- Sketch: Use the exact finite initialization and the rank
-- theorem at every continuing node of the actual bounded loop.
theorem finiteFromSetup_almost (orig : Euler.Input P.n P.m) (cap : Vector ℕ P.m)
    (ho : storedGraph orig=P.G) (hc : vectorFn cap=P.cap) (H : ℕ) (hH : 0 < H)
    (b : P.Setup) (hb : Setup.Rep P F b)
    (hS : BlockFlow.Ipm.GridTrim.sharpGrid P.decisionScale ≤ 2*H)
    (call : P.FiniteRefine R) (provide : ∀ q, PMF (R q)) {risk : ℝ≥0∞}
    (hcall : FiniteRefine.Correct P F hF hcap a g (2*H) call provide risk) :
    Almost ((P.finiteFromSetup orig cap F H b call).interpret provide)
      (fun z => P.finiteGoal F z.value) ((loopLimits b.ell).fuel*risk) := by
  let c := (P.finiteFirstPlan orig cap F H b).value
  have hi : P.FiniteLive F hF hcap a g (2*H) c := P.finiteFirst_live F hF hcap a g orig cap ho hc H hH b hb
  have hr := P.finiteFirst_rank F hF hcap orig cap H b hb
  have hstep := P.finiteStep_almost F hF hcap a g (2*H) orig ho b hb hS call provide hcall
  have hl := meterLoop_almost (P.finiteStep orig b (2*H) call) none provide
    (P.FiniteLive F hF hcap a g (2*H)) (P.finiteRank F hF hcap) (P.finiteGoal F)
    (fun s _ => P.finiteRank_pos F hF hcap s) hstep (loopLimits b.ell).fuel c hi hr.le
  unfold finiteFromSetup
  rw [Method.interpret_bind]
  change Almost (((meterLoop (P.finiteStep orig b (2*H) call) none (loopLimits b.ell).fuel c).interpret provide).map
    (FiniteMeter.prepend ⟨1,0,(P.finiteFirstPlan orig cap F H b).cost⟩)) _ _
  exact Almost.map _ hl

/-- The chosen power-of-two computation supplies the exact even
grid at the selected exponent, so it is both sufficiently fine
and within the public word cap. -/
-- Sketch: The public exponent is positive, hence multiplying
-- its predecessor power by two gives exactly the desired scale.
theorem finiteScale_spec (b : P.Setup) (hb : Setup.Rep P F b) (hg : 240 ≤ g) :
    let H := (powerTwoPlan (g*b.ell-1)).value
    0 < H ∧ 2*H=2^(g*b.ell) ∧ BlockFlow.Ipm.GridTrim.sharpGrid P.decisionScale ≤ 2*H := by
  have he := scaleBits_pos P.decisionScale_two_le
  have hbits : 1 ≤ b.ell := hb.bits.symm ▸ he
  have hprod : 1 ≤ g*b.ell := Nat.mul_pos (by omega) (by omega)
  intro H
  have hh : H=2^(g*b.ell-1) := powerTwoPlan_value _
  have hscale : 2*H=2^(g*b.ell) := by
    rw [hh,mul_comm,←pow_succ,show g*b.ell-1+1=g*b.ell by omega]
  refine ⟨by rw [hh]; positivity,hscale,?_⟩
  rw [hscale,hb.bits]
  change 2^(240*scaleBits P.decisionScale) ≤ 2^(g*scaleBits P.decisionScale)
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hg)

include hF

/-- Actual finite threshold with computed public setup and grid
has the same conditional success guarantee as the open loop. -/
-- Sketch: The numerical provider is selected on the actually
-- computed setup and scale, then the initialization is deterministic.
theorem finiteThreshold_almost (orig : Euler.Input P.n P.m) (cap : Vector ℕ P.m)
    (ho : storedGraph orig=P.G) (hc : vectorFn cap=P.cap) (hg : 240 ≤ g)
    (call : P.FiniteProvider R) (provide : ∀ q, PMF (R q)) {risk : ℝ≥0∞}
    (hcall : FiniteProvider.Correct P hcap a g call provide risk) :
    Almost ((P.finiteThreshold orig cap F g call).interpret provide) (fun z => P.finiteGoal F z.value)
      ((loopLimits (scaleBits P.decisionScale)).fuel*risk) := by
  let b := (P.setupPlan orig cap F).value
  let H := (powerTwoPlan (g*b.ell-1)).value
  have hb := P.setupPlan_rep orig cap F ho hc
  have hS := P.finiteScale_spec F g b hb hg
  have hcb := hcall F hF b hb (2*H) hS.2.2 hS.2.1.le
  have hl := P.finiteFromSetup_almost F hF hcap a g orig cap ho hc H hS.1 b hb hS.2.2
    (call F b (2*H)) provide hcb
  rw [←hb.bits]
  unfold finiteThreshold
  rw [Method.interpret_bind]
  change Almost (((P.finiteFromSetup orig cap F H b (call F b (2*H))).interpret provide).map
    (FiniteMeter.prepend ⟨2,0,(P.setupPlan orig cap F).cost+(powerTwoPlan (g*b.ell-1)).cost⟩)) _ _
  exact Almost.map _ hl

end BlockFlow.MaxFlow.Input
