import BlockFlow.Applications.Circuit.Precision.Physical.Output.Correct

/-! # Complete represented value and gradient service for §8 -/
namespace BlockFlow.Applications.Circuit.Precision.Physical

open Engine Engine.FixedGrid FloatWords MachineKit.Control

/-- A single compiled evaluator for all runtime table sizes. -/
structure Evaluator where
  run : Static → Answer
  region : VerifiedRegion run
  correct : Evaluates region

def evaluatorOutput (p : Static) : Answer :=
  outputResult (reverseOutput (forwardOutput p))

noncomputable def evaluatorRegion : VerifiedRegion evaluatorOutput :=
  ((forwardRegion.thenDo reverseRegion).thenDo outputRegion).congr (fun _ => rfl)

-- Sketch: Chain the exact initialized forward and reverse passes,
-- and then read the represented derivative from the rescaling scan.
-- The sum of their actual region charges includes every allocation,
-- indexed write, loop test and arithmetic invocation.
theorem evaluator_correct : Evaluates evaluatorRegion := by
  refine ⟨128,?_⟩
  intro J b C W hb c literal input x hl hs hx Q hQ hdegree hW hC hfit result hgrad
  let p := sourceStatic b C c literal input
  let v := (forwardCounted b literal input c.dag).1
  let z := normalizedWords b c v
  have hv : ∀ i : Fin c.size, Valid b v[i.val] := fun i =>
    ((forward_exact b literal input x c.dag hl.1 hl.2).1 i).1
  have hf := forward_source b C c literal input hfit hv
  have hr := reverse_source b C W hb c literal input x hl hs hx Q hQ hdegree hW hC
  have hgrad' : ∀ j : Fin J, FitsWord C (rescaleWords (finishArg b c v z input j)).2 := by
    intro j
    simpa only [result,finiteService,Vector.getElem_ofFn] using hgrad j
  have hC1 : 1 ≤ C := (show 1 ≤ 3*2^W by have := Nat.one_le_two_pow (n:=W); omega).trans hC
  have ho := output_source b C W c literal input v z hC1 (hv c.out) (fun j => (hl.2 j).1)
    hr.2.2 hgrad'
  constructor
  · change evaluatorOutput p=(v[c.out.val],(finiteService b c literal input).gradient.toList)
    unfold evaluatorOutput
    rw [hf.1,hr.1,ho.1]
    simp only [finiteService,Vector.toList_ofFn]
    rfl
  · change forwardRegion.plan.cost p+reverseRegion.plan.cost (forwardOutput p)+
      outputRegion.plan.cost (reverseOutput (forwardOutput p)) ≤ _
    rw [hf.1,hr.1]
    have hsum : forwardRegion.plan.cost p+reverseRegion.plan.cost (p,v.toList)+
        outputRegion.plan.cost ((p,v.toList),z.toList) ≤
        c.size*(32*b+8*W+108)+J*(28*b+12*W+64)+14 := by
      nlinarith only [hf.2,hr.2.1,ho.2]
    apply hsum.trans
    have hg := Nat.mul_le_mul_left c.size (show 32*b+8*W+108 ≤ 128*(b+W+1) by omega)
    have hj := Nat.mul_le_mul_left J (show 28*b+12*W+64 ≤ 128*(b+W+1) by omega)
    have hc : 14 ≤ 128*(b+W+1) := by omega
    nlinarith only [hg,hj,hc]

noncomputable def verifiedEvaluator : Evaluator :=
  ⟨evaluatorOutput,evaluatorRegion,evaluator_correct⟩

end BlockFlow.Applications.Circuit.Precision.Physical
