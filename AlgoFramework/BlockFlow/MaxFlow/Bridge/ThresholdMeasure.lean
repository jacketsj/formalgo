import BlockFlow.MaxFlow.Driver.OnlineStepMeasure
import BlockFlow.Impl.Stage.MeasuredLoop
import BlockFlow.MaxFlow.Bridge.SeedMeasure

/-!
# Fully measured seeded threshold

Retain the actual charged seed-table materialization, exact setup and
initial scalar records. The measured controller uses the public
header's fuel and measured live actions. Its erasure gives the
existing seeded threshold with the same eager ticket implementation.
-/

namespace BlockFlow.MaxFlow.Input

open Engine Engine.Library BlockFlow.Spec BlockFlow.Gen BlockFlow.Gen.BinaryRounding
open BlockFlow.Impl BlockFlow.Impl.Stage BlockFlow.Impl.Services BlockFlow.Impl.Settings
open BlockFlow.Ipm.Driver

variable (P : Input) {V : Type} [Inhabited V]

/-- The initial seed entry records and compact-endpoint columns. -/
def seedScanBill : ℕ := 32 * (P.n + P.redEdges + P.m + 1)

/-- Execute one actual seeded threshold with the measured stage
loop and the shared charged seed materialization. -/
def measuredSeededThreshold (a limit : ℕ) (t : Scope) (hCost k F : ℕ)
    (h : Front.Header) (r : Seed.Result) :
    Method (Services.Reply V) (Charged (Option P.Answer)) := do
  let plan := P.unpackSeedPlan F h.2.2.2.1 h.2.2.2.2.2.2.2 r
  let b := plan.value.1
  let l := headerLimits h
  let x ← (Stage.seed P.n b.data.upper plan.value.2.1 plan.value.2.2).link Services.scalar
  let out ← measuredLoop (P.onlineMeasuredStep a limit t hCost k P.endpoints F b)
    none l.fuel (first l x)
  pure ⟨out.value, plan.cost + P.seedScanBill + out.cost⟩

-- Sketch: The materialization value supplies identical seed arrays.
-- Erase the measured loop and replace each stage action by its
-- installed numerical form, then move both links over the loop.
theorem measuredSeededThreshold_value (a limit : ℕ) (t : Scope) (hCost k F : ℕ)
    (h : Front.Header) (r : Seed.Result) :
    Charged.value <$> P.measuredSeededThreshold (V := V) a limit t hCost k F h r =
      ((P.seededThreshold (V := V) hCost k F h r).link (Sampling.lower a limit)).link
        ((withEagerHierarchy a (settingsM a)).restrict t).lower := by
  simp only [measuredSeededThreshold, seededThreshold, P.unpackSeedPlan_value,
    Method.link_bind, Online.scalar_installed, ← bind_pure_comp, bind_assoc]
  apply congrArg (fun f => (Stage.seed (V := V) P.n
    (P.unpackSetup F h.2.2.2.1 h.2.2.2.2.2.2.2 (Seed.indexed r)).data.upper
    (Seed.numerators P (Seed.indexed r)) (r.2 : ℤ)).link Services.scalar >>= f)
  funext x
  simp only [pure_bind]
  rw [bind_pure_comp, measuredLoop_value, Stage.online_link, Stage.online_link]
  congr 1
  funext s
  exact P.onlineMeasuredStep_value a limit t hCost k P.endpoints F _ s

/-- Full threshold allowance for a checked seed table, before the
compiled seed routine's own machine time. -/
def seededThresholdStructuralFee (a limit : ℕ) (t : Scope) (k : ℕ)
    (h : Front.Header) : ℕ :=
  57 * P.redEdges + 8 * P.n + 2 * h.2.2.2.2.2.2.2 + 8 + P.seedScanBill +
    (headerLimits h).fuel * P.onlineMeasuredStepFee a limit t k h.2.2.2.1

-- Sketch: The verified seed output has the reduced edge count.
-- Its measured unpack cost fits the stated setup bound. Every
-- stage action fits its uniform local fee at the fixed scope.
theorem measuredSeededThreshold_work (a limit : ℕ) (t : Scope) (hCost k F : ℕ)
    (h : Front.Header) (r : Seed.Result) (hlen : r.1.length = P.redEdges)
    (hc : 1 ≤ hCost) (he : 1 ≤ t.ell) (hm : 0 < t.m) :
    (P.measuredSeededThreshold (V := V) a limit t hCost k F h r).Ensures (fun out =>
      out.cost ≤ P.seededThresholdStructuralFee a limit t k h) := by
  let plan := P.unpackSeedPlan F h.2.2.2.1 h.2.2.2.2.2.2.2 r
  let b := plan.value.1
  let l := headerLimits h
  have hb : b.ell = h.2.2.2.1 := by
    change (P.unpackSeedPlan F h.2.2.2.1 h.2.2.2.2.2.2.2 r).value.1.ell = _
    rw [P.unpackSeedPlan_value]
    rfl
  have hp := P.unpackSeedPlan_cost F h.2.2.2.1 h.2.2.2.2.2.2.2 r
  rw [hlen] at hp
  have hplan : plan.cost ≤ 57 * P.redEdges + 8 * P.n + 2 * h.2.2.2.2.2.2.2 + 8 := by
    change plan.cost ≤ _ at hp
    omega
  unfold measuredSeededThreshold
  rw [Method.ensures_bind]
  apply Method.any_reply
  intro x
  rw [Method.ensures_bind]
  refine (measuredLoop_work (P.onlineMeasuredStep a limit t hCost k P.endpoints F b)
    none l.fuel (first l x) _ (fun s =>
      P.onlineMeasuredStep_work a limit t hCost k P.endpoints F b s hc he hm)).weaken ?_
  intro out hout
  apply (Method.ensures_pure _ _).mpr
  change out.cost ≤ l.fuel * P.onlineMeasuredStepFee a limit t k b.ell at hout
  rw [hb] at hout
  unfold seededThresholdStructuralFee
  change plan.cost + P.seedScanBill + out.cost ≤
    57 * P.redEdges + 8 * P.n + 2 * h.2.2.2.2.2.2.2 + 8 + P.seedScanBill +
      l.fuel * P.onlineMeasuredStepFee a limit t k h.2.2.2.1
  omega

end BlockFlow.MaxFlow.Input
