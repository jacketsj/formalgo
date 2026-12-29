import BlockFlow.Impl.Finite.OuterTrimInput
import BlockFlow.Impl.Finite.OuterLocalWidth

/-! The actual singleton word trim in the reduced maximum-flow
driver. The generated argument uses precisely its stored point,
unit coefficients and singleton groups. The checked word output
is loaded into the same finite point representation. -/

namespace BlockFlow.MaxFlow.Input

open Engine Engine.GridBracket BlockFlow.Impl.Finite.Outer
open BlockFlow.Ipm.GridTrim BlockFlow.Ipm.Driver BlockFlow.Ipm.Loop
open BlockFlow.Gen BlockFlow.Gen.Curvature MachineKit.Control

variable (P : Input) (F : ℕ) (hcap : ∀ e, 0 < P.cap e)

/-- In the reduced problem the actual singleton member table
already enumerates every group exactly once. -/
-- Sketch: Identity group map and singleton membership.
theorem singletonMembers (S : ℕ) :
    Members (P.reduced F hcap) (singletonBase P.redGraph S).members := by
  intro j
  change Fin P.redEdges at j
  refine ⟨List.nodup_singleton j,?_⟩
  intro e
  change Fin P.redEdges at e
  change e∈[j] ↔ e=j
  simp

/-- The one-unit coefficient word is exact on any positive outer grid. -/
-- Sketch: Its real value is S/S=1. -/
theorem singletonCoeff (S : ℕ) (hS : 0 < S) :
    ∀ e, |point S ((singletonBase P.redGraph S).coeff e)-(P.reduced F hcap).coeff e|  ≤  1/(S:ℝ) := by
  intro e
  have he : (S:ℝ) ≠ 0 := by exact_mod_cast hS.ne'
  change |(S:ℝ)/S-1|  ≤  1/(S:ℝ)
  rw [div_self he,sub_self,abs_zero]
  positivity

/-- The concrete finite trim called with the neighboring public
precision outputs a represented trimmed point. The same price
reserve remains exact. -/
-- Sketch: Identify the actual singleton trim input, consume the
-- certified lower-complete output, and apply the finer-grid
-- theorem. Shape-preserving load retains all old prices.
theorem singletonTrim_correct (hF : F ≤ P.capSum) (p : PointData P.n P.redEdges P.redEdges)
    (S : ℕ) (hS : sharpGrid P.decisionScale ≤ S) {phase : Phase} {r : ℕ} {Γ : ℝ}
    (hs : ActiveInv (P.thresholdProblem F hF hcap).schedule (costGrad (P.reduced F hcap).totalCost)
      1 phase r (p.model S ((P.thresholdProblem F hF hcap).schedule.stage phase) Γ))
    {Y : ℕ} (hp : p.PriceBound Y) :
    ∃ q, (singletonTrimPlan p S (depth P.decisionScale)).value=some q ∧
      TrimmedInv (costGrad (P.reduced F hcap).totalCost) 1
        (q.model S ((P.thresholdProblem F hF hcap).schedule.stage phase) (5*Γ)) ∧ q.PriceBound Y := by
  let d := P.thresholdProblem F hF hcap
  let I := P.reduced F hcap
  let base := singletonBase P.redGraph S
  let x := (singletonTrimInput p S (depth d.R)).value
  let out := Engine.FixedGridTrim.LowerComplete.trim x
  have he : x = lowerInput (p.trimInput base) S (depth d.R) := singletonTrimInput_value P.redGraph p S _
  have hv : Engine.FixedGridTrim.LowerComplete.Valid x out := Engine.FixedGridTrim.LowerComplete.correct x
  rw [he] at hv
  have hSp := (sharpGrid_pos d.R).trans_le hS
  obtain ⟨q,hq,ht⟩ := loadTrim_correct d p S hS hs base (P.singletonMembers F hcap S)
    (P.singletonCoeff F hcap S hSp) rfl out hv
  obtain ⟨hf,hsl,hz⟩ := lower_lengths hv
  refine ⟨q,?_,ht,loadTrim_priceBound p out hp hf hsl hz hq⟩
  exact hq

include hcap

/-- The actual finite singleton trim has linear structure work
and the same verified logarithmic bisection budget. -/
-- Sketch: The singleton data matches the lower-complete input,
-- whose certified total includes the word encoding and bisection.
-- Valid output lengths bound the subsequent list freezing costs.
theorem singletonTrim_cost (hF : F ≤ P.capSum) (p : PointData P.n P.redEdges P.redEdges)
    (S : ℕ) :
    (singletonTrimPlan p S (depth P.decisionScale)).cost  ≤
      1380*P.redEdges*scaleBits P.decisionScale + 20 := by
  let d := P.thresholdProblem F hF hcap
  let base := singletonBase P.redGraph S
  let x := (singletonTrimInput p S (depth d.R)).value
  let out := Engine.FixedGridTrim.LowerComplete.trim x
  have he : x = lowerInput (p.trimInput base) S (depth d.R) := singletonTrimInput_value P.redGraph p S _
  have htrim : total Engine.FixedGridTrim.LowerComplete.work x  ≤  1328*P.redEdges*scaleBits d.R := by
    rw [he]
    exact active_finer_total (I:=P.reduced F hcap) (x:=p.trimInput base)
      (P.singletonMembers F hcap S) d.data.two_le (by exact_mod_cast d.edges) S
  have hv : Engine.FixedGridTrim.LowerComplete.Valid x out := Engine.FixedGridTrim.LowerComplete.correct x
  rw [he] at hv
  obtain ⟨hf,hs,hz⟩ := lower_lengths hv
  change out.2.1.length = P.redEdges at hf
  change out.2.2.1.length = P.redEdges at hs
  change out.2.2.2.length = P.redEdges at hz
  have hload := p.loadTrimPlan_cost out
  rw [hf,hs,hz] at hload
  have hin := singletonTrimInput_cost p S (depth d.R)
  have hb := scaleBits_pos d.data.two_le
  simp only [singletonTrimPlan,Charged.thenDo_cost,Charged.pay_cost,Charged.pay_value]
  change (singletonTrimInput p S (depth d.R)).cost + (total Engine.FixedGridTrim.LowerComplete.work x +
    (p.loadTrimPlan out).cost)  ≤  _
  change _  ≤  1380*P.redEdges*scaleBits d.R+20
  have h := Nat.mul_le_mul_left (27*P.redEdges) hb
  have hl : 27*P.redEdges ≤ 27*P.redEdges*scaleBits d.R := by simpa using h
  have hh : 1328*P.redEdges*scaleBits d.R+27*P.redEdges*scaleBits d.R ≤
      1380*P.redEdges*scaleBits d.R := by ring_nf; omega
  omega

end BlockFlow.MaxFlow.Input
