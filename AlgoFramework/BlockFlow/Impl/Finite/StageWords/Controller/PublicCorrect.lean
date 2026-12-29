import BlockFlow.Impl.Finite.StageWords.Controller.Public

/-! Exact public scalar preparation on represented original
capacities. The physically generated powers and binary-search
fuel agree with the original finite threshold and search. -/

namespace BlockFlow.Impl.Finite.Outer.StageWords.Public
open Engine Engine.Library BlockFlow.MaxFlow BlockFlow.Gen.BinaryRounding BlockFlow.Gen
open BlockFlow.Ipm.Driver

variable (P : BlockFlow.MaxFlow.Input)

def sourceInput (g C : ℕ) : Input := (Check.graph P,g,C)

private theorem sumPeak_fold (xs : List Check.Edge) (z : ℕ × ℕ) :
    xs.foldl sumPeakStep z=(z.1+(xs.map (fun e => e.2.2)).sum,
      max z.2 (BlockFlow.MaxFlow.Input.peak (xs.map (fun e => e.2.2)))) := by
  induction xs generalizing z with
  | nil => simp [BlockFlow.MaxFlow.Input.peak]
  | cons e es ih =>
    rw [List.foldl_cons,ih]
    simp only [sumPeakStep,List.map_cons,List.sum_cons,BlockFlow.MaxFlow.Input.peak,Nat.add_assoc,max_assoc]

-- Sketch: The same single scan accumulates the original
-- capacity sum and largest represented capacity.
theorem source_sumPeak (g C : ℕ) (cap : Vector ℕ P.m) (hc : vectorFn cap=P.cap) :
    sumPeak (sourceInput P g C)=(P.capSum,P.capMax) := by
  unfold sumPeak
  rw [sumPeak_fold]
  have hl : (Check.graph P).2.2.2.map (fun e => e.2.2)=List.ofFn (vectorFn cap) := by
    simp only [Check.graph,List.map_ofFn,Function.comp_def,hc]
  change (0+((Check.graph P).2.2.2.map (fun e => e.2.2)).sum,max 0 (BlockFlow.MaxFlow.Input.peak ((Check.graph P).2.2.2.map (fun e => e.2.2)))) = _
  rw [hl]
  simp only [Nat.zero_add,zero_max]
  congr 1
  · have hs := P.capSumPlan_value cap hc
    rw [BlockFlow.MaxFlow.Input.capSumPlan,P.capSumFold_value,zero_add] at hs
    simpa only [List.finRange,List.map_ofFn,Function.comp_def,Fin.eta] using hs
  · exact P.peak_eq cap hc

-- Sketch: Both bit-count computations take the predecessor
-- logarithm of the identical integral decision scale.
theorem source_ell (g C : ℕ) (cap : Vector ℕ P.m) (hc : vectorFn cap=P.cap) :
    ell (sourceInput P g C)=scaleBits P.decisionScale := by
  unfold ell
  rw [source_sumPeak P g C cap hc]
  have hscale : scale (sourceInput P g C) P.capMax=(P.scalePlan cap).value := by
    simp only [scale,sourceInput,Check.graph,List.length_ofFn,BlockFlow.MaxFlow.Input.scalePlan,
      P.peak_eq cap hc,Charged.pay_value]
  rw [hscale]
  exact P.bitsPlan_eq cap hc

/-- Adequate common public magnitude cap makes the initial
physical power guards transparent. -/
def Adequate (P : BlockFlow.MaxFlow.Input) (g C : ℕ) : Prop :=
  2^(g*scaleBits P.decisionScale-1)≤C ∧ 2^(100*scaleBits P.decisionScale)≤C

theorem source_output (g C : ℕ) (cap : Vector ℕ P.m) (hc : vectorFn cap=P.cap)
    (hC : Adequate P g C) :
    output (sourceInput P g C)=(Check.graph P,scaleBits P.decisionScale,
      2^(g*scaleBits P.decisionScale-1),2^(100*scaleBits P.decisionScale),
      P.capSum,BlockFlow.MaxFlow.Input.queryLimit P.capSum) := by
  unfold output H denom fuel
  rw [source_ell P g C cap hc,source_sumPeak P g C cap hc]
  rcases hC with ⟨hH,hD⟩
  change (Check.graph P,scaleBits P.decisionScale,Library.cappedPower (g*scaleBits P.decisionScale-1) C,Library.cappedPower (100*scaleBits P.decisionScale) C,P.capSum,BlockFlow.MaxFlow.Input.queryLimit P.capSum)=_
  rw [Library.cappedPower_of_le hH,Library.cappedPower_of_le hD]

end BlockFlow.Impl.Finite.Outer.StageWords.Public
