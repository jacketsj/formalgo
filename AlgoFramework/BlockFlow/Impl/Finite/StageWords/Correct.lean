import BlockFlow.Impl.Finite.StageWords.Penalty
import BlockFlow.Impl.Finite.StageWords.Double
import BlockFlow.Impl.Finite.OuterControllerBoundary

/-! Exact flat physical stage-transition correspondence.
The natural fraction-pair operations are the same unreduced
fraction arithmetic as the actual represented stage source.
Price doubling preserves its three original row families
while retaining their single physical flat numbering. -/

namespace BlockFlow.Impl.Finite.Outer.StageWords
open Engine Engine.Library Engine.FixedGrid BlockFlow.Impl.Settings

variable {m : ℕ}

private theorem batch_halve (s : Vector Fraction m) (k ell : ℕ) (hk : k < 8*ell) :
    Penalty.batchOutput ((k,ell),List.ofFn (fun e : Fin m => encodeFraction s[e.val]))=
      List.ofFn (fun e : Fin m => encodeFraction (s[e.val]/2)) := by
  apply List.ext_getElem
  · simp [Penalty.batchOutput]
  · intro i hi hj
    have he : i < m := by simpa using hj
    simp [Penalty.batchOutput,Penalty.entry,Coordinates.read,he,hk,encodeFraction]
    change s[i].num=s[i].num*1 ∧ 2*s[i].den=s[i].den*2
    constructor <;> omega

private theorem batch_drop (s : Vector Fraction m) (k ell : ℕ) (hk : ¬ k < 8*ell) :
    Penalty.batchOutput ((k,ell),List.ofFn (fun e : Fin m => encodeFraction s[e.val]))=
      List.ofFn (fun _ : Fin m => encodeFraction (0:Fraction)) := by
  apply List.ext_getElem
  · simp [Penalty.batchOutput]
  · intro i hi hj
    have he : i < m := by simpa using hj
    simp [Penalty.batchOutput,Penalty.entry,Coordinates.read,he,hk,encodeFraction]
    constructor <;> rfl

-- Sketch: Both actual penalty arrays use exactly the old
-- numerator and doubled denominator at every original index.
theorem encode_halve (s : StageData m) (k ell : ℕ) (hk : k < 8*ell) :
    (encodeStage s).1= (encodeStage s.halve.value).1 ∧
      Penalty.batchOutput ((k,ell),(encodeStage s).2.1)=(encodeStage s.halve.value).2.1 ∧
      Penalty.batchOutput ((k,ell),(encodeStage s).2.2)=(encodeStage s.halve.value).2.2 := by
  refine ⟨rfl,?_,?_⟩
  · unfold encodeStage StageData.halve
    simp only [Charged.thenDo_value,Charged.pay_value,tabulatePlan_value,Vector.getElem_ofFn]
    exact batch_halve s.flow k ell hk
  · unfold encodeStage StageData.halve
    simp only [Charged.thenDo_value,Charged.pay_value,tabulatePlan_value,Vector.getElem_ofFn]
    exact batch_halve s.slack k ell hk

-- Sketch: Each of the two physical arrays explicitly consists
-- of the same zero fractions as the represented source drop.
theorem encode_drop (s : StageData m) (k ell : ℕ) (hk : ¬ k < 8*ell) :
    (encodeStage s).1=(encodeStage s.drop.value).1 ∧
      Penalty.batchOutput ((k,ell),(encodeStage s).2.1)=(encodeStage s.drop.value).2.1 ∧
      Penalty.batchOutput ((k,ell),(encodeStage s).2.2)=(encodeStage s.drop.value).2.2 := by
  refine ⟨rfl,?_,?_⟩
  · unfold encodeStage StageData.drop
    simp only [Charged.thenDo_value,Charged.pay_value,Vector.getElem_replicate]
    exact batch_drop s.flow k ell hk
  · unfold encodeStage StageData.drop
    simp only [Charged.thenDo_value,Charged.pay_value,Vector.getElem_replicate]
    exact batch_drop s.slack k ell hk

variable {n J : ℕ}

-- Sketch: The source doubles each price family in its original
-- position. Comparing at the same flat numbered index recovers
-- exactly the primitive signed pair multiplication.
theorem encode_doublePrices (p : PointData n m J) :
    (encodePoint p).1=(encodePoint p.doublePricesPlan.value).1 ∧
      Double.priceOutput (encodePoint p).2=(encodePoint p.doublePricesPlan.value).2 := by
  constructor
  · simp only [encodePoint]
    congr 1
  · unfold encodePoint Double.priceOutput Double.priceEntry
    apply List.ext_getElem
    · simp
    · intro i hi hj
      have hn : i < n+(m+J) := by simpa using hj
      simp only [List.length_ofFn,List.getElem_map,List.getElem_range,List.getElem_ofFn]
      rw [show Coordinates.read (List.ofFn (priceRead p)) i=priceRead p ⟨i,hn⟩ by
        simp [Coordinates.read,hn]]
      let v : Fin (n+(m+J)) := ⟨i,hn⟩
      change scale 2 (priceRead p v)=priceRead p.doublePricesPlan.value v
      refine Fin.addCases ?_ ?_ v
      · intro u
        simp [priceRead,PointData.doublePricesPlan,Charged.thenDo_value,tabulatePlan_value]
      · intro e
        refine Fin.addCases ?_ ?_ e <;> intro j <;>
          simp [priceRead,PointData.doublePricesPlan,Charged.thenDo_value,tabulatePlan_value]

variable (P : BlockFlow.MaxFlow.Input)

/-- Exact flat source transition at a penalty boundary. -/
-- Sketch: Apply the two fraction-array equalities according to
-- the prescribed public halving cap. The point stays retained.
theorem penalty_output (ell k : ℕ) (p : PointData P.n P.redEdges P.redEdges)
    (s : StageData P.redEdges) :
    Penalty.output (ell,encodeCursor P ⟨.penalty k,0,p,s⟩)=
      match (P.finitePenaltyPlan ell k p s).value with
      | .inl c => encodeCursor P c
      | .inr _ => encodeCursor P ⟨.penalty k,0,p,s⟩ := by
  unfold Penalty.output Penalty.index encodeCursor phaseTag phaseIndex
    Penalty.flowInput Penalty.slackInput BlockFlow.MaxFlow.Input.finitePenaltyPlan
  by_cases hk : k < 8*ell
  · have h := encode_halve s k ell hk
    simp only [hk,if_true,Charged.thenDo_value,Charged.pay_value,phaseTag,phaseIndex,Penalty.index]
    rw [h.1,h.2.1,h.2.2]
  · have h := encode_drop s k ell hk
    simp only [hk,if_false,Charged.thenDo_value,Charged.pay_value,phaseTag,phaseIndex,Penalty.index]
    rw [h.1,h.2.1,h.2.2]

/-- Exact flat objective retry-double transition, retaining
the original primal words and both penalty arrays. -/
-- Sketch: Combine the actual price-array doubling with the
-- exact unreduced tau numerator multiplication.
theorem double_output (ell k : ℕ) (p : PointData P.n P.redEdges P.redEdges)
    (s : StageData P.redEdges) :
    Double.output (ell,encodeCursor P ⟨.objective k,0,p,s⟩)=
      encodeCursor P ⟨.objective (k+1),169*ell,p.doublePricesPlan.value,s.double.value⟩ := by
  have h := encode_doublePrices p
  change ((1,k+1,169*ell),((encodePoint p).1,Double.priceOutput (encodePoint p).2),
    ((2*(encodeStage s).1.1,(encodeStage s).1.2),(encodeStage s).2.1,(encodeStage s).2.2))=
      ((1,k+1,169*ell),encodePoint p.doublePricesPlan.value,encodeStage s.double.value)
  rw [h.1,h.2]
  simp [encodeStage,StageData.double,encodeFraction]
  change 2*s.tau.num=2*s.tau.num ∧ s.tau.den=1*s.tau.den
  constructor <;> omega

end BlockFlow.Impl.Finite.Outer.StageWords
