import BlockFlow.Impl.CMGSelector.ParameterWords
import BlockFlow.Impl.CMGSelector.ThresholdWordExact
import Engine.RationalRegistersExact

/-! Exact physical selector threshold parameters.
The five arithmetic queries fit their actual retained width
cap, giving the same radius and orientation as the source. -/

namespace BlockFlow.Impl.CMGSelector.ParameterWords

open Engine Engine.RationalWords

-- Sketch: The fixed tape has the original three scalar
-- inputs, three literal parameters, and five scratch fields.
-- Its guarded arithmetic prefix computes the threshold
-- parameters in their exact rational form.
theorem params_exact (C : Nat) (S Q neg : ℚ)
    (hS : Guard.within C (encode S)) (hQ : Guard.within C (encode Q))
    (h2 : Guard.within C (encode (2:ℚ))) (h9 : Guard.within C (encode (9:ℚ)))
    (h94 : Guard.within C (encode ((9:ℚ)/4)))
    (hhalfQ : Guard.within C (encode (Q/2))) (hhalfS : Guard.within C (encode (S/2)))
    (hden : Guard.within C (encode (9*S))) (hr : Guard.within C (encode (Q/(9*S))))
    (ht : Guard.within C (encode ((9/4)*(Q/(9*S))))) :
    params (output (C,encode S,encode Q,encode neg)) =
      (1,if Q/2 ≤ neg then 0 else 1,encode (Q/(9*S)),encode ((9/4)*(Q/(9*S))),encode (S/2)) := by
  let p : Registers.Param := (C,5,(List.range 5).map instruction)
  let rs : List ℚ := [S,Q,neg,2,9,9/4,0,0,0,0,0]
  have hseed : Registers.Fixed.seed cap 5 11 instruction reg (C,encode S,encode Q,encode neg) = (p,1,rs.map encode) := by
    simp [Registers.Fixed.seed,cap,reg,rs,p,List.range_succ]
    refine ⟨rfl,rfl,?_,rfl⟩
    have h : (9:ℚ)/4 = mkRat 9 4 := by rw [Rat.mkRat_eq_divInt,Rat.divInt_eq_div]; norm_num
    rw [h]
    rfl
  have hfits : ∀ i < p.2.1, Registers.StepFits p (Registers.partialRegs p rs i) i := by
    intro i hi
    change i < 5 at hi
    interval_cases i <;> constructor <;> simp [Registers.instruction,Registers.partialRegs,Registers.ratStep,
      Registers.operation,p,rs,instruction,Coordinates.read,List.range_succ] <;> assumption
  unfold output
  rw [hseed,Registers.output_exact p rs hfits]
  unfold params
  simp [Registers.partialRegs,Registers.ratStep,Registers.instruction,Registers.operation,Coordinates.read,p,rs,
    instruction,List.range_succ,ThresholdWords.wordLe_exact]

end BlockFlow.Impl.CMGSelector.ParameterWords
