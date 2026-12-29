import BlockFlow.Impl.Finite.ReadoutWords.PhysicalPlan
import BlockFlow.Impl.Finite.ReadoutWords.CutEvents.WorkBound

/-! Measured work of the actual readout composition. The unique
queries and crossing keys are each constructed once. Subsequent
batches use only the resulting sparse arrays and old coordinate
arrays. -/

namespace BlockFlow.Impl.Finite.Outer.ReadoutWords
open Engine Engine.Library Engine.Library.FlatRuns Engine.FixedGrid

-- Sketch: Read the original row queries, sort, and decode.
theorem queryPlan_work (x : Input) :
    queryPlan.cost x ≤ CutEventsWords.memberExpandBill (events x)+
      CutEventsWords.memberSortBill (events x,CutEventsWords.memberKeys (events x))+
      CutEventsWords.decodeBill (events x,CutEventsWords.memberRuns (events x))+2 := by
  change 1+(CutEventsWords.memberExpandPlan.cost (events x)+
    CutEventsWords.memberSortPlan.cost (events x,CutEventsWords.memberKeys (events x))+
    CutEventsWords.decodePlan.cost (events x,CutEventsWords.memberRuns (events x)))+1 ≤ _
  have h := Nat.add_le_add (Nat.add_le_add (CutEventsWords.memberExpandPlan_work (events x))
    (CutEventsWords.memberSortPlan_work (events x,CutEventsWords.memberKeys (events x))))
    (CutEventsWords.decodePlan_work (events x,CutEventsWords.memberRuns (events x)))
  exact (Nat.add_le_add_right (Nat.add_le_add_left h 1) 1).trans_eq (by omega)

-- Sketch: Bound the crossing pass for any supplied query
-- list before substituting the actual expanded sparse source.
private theorem crossingPlan_work_general (z : QueryState) :
    let x := events z.1
    let q := z.2
    let c := Expand.output (CutEventsWords.edgeBase x,x.2.2,q)
    let r := FlatRuns.output (CutEventsWords.cutCount x*CutEventsWords.edgeBase x,c)
    crossingPlan.cost z ≤ CutEventsWords.candidateExpandBill (x,q)+
      CutEventsWords.candidateSortBill (x,c)+CutEventsWords.crossingBill (x,r)+2 := by
  intro x q c r
  change 1+(CutEventsWords.candidateExpandPlan.cost (x,q)+
    CutEventsWords.candidateSortPlan.cost (x,c)+CutEventsWords.crossingPlan.cost (x,r))+1 ≤ _
  have h := Nat.add_le_add (Nat.add_le_add
    (CutEventsWords.candidateExpandPlan_work (x,q))
    (CutEventsWords.candidateSortPlan_work (x,c))) (CutEventsWords.crossingPlan_work (x,r))
  exact (Nat.add_le_add_right (Nat.add_le_add_left h 1) 1).trans_eq (by omega)

-- Sketch: The actual retained query table supplies the
-- candidate expansion and run arguments of the generic bound.
theorem crossingPlan_work (x : Input) :
    crossingPlan.cost (x,uniqueQueries x) ≤
      CutEventsWords.candidateExpandBill (events x,uniqueQueries x)+
      CutEventsWords.candidateSortBill (events x,CutEventsWords.candidateKeys (events x))+
      CutEventsWords.crossingBill (events x,CutEventsWords.candidateRuns (events x))+2 := by
  have h := crossingPlan_work_general (x,uniqueQueries x)
  simpa only [CutEventsWords.candidateRuns,CutEventsWords.candidateRunInput,CutEventsWords.candidateKeys,
    CutEventsWords.candidateInput,uniqueQueries] using h

-- Sketch: The cost of the weighted scatter is linear in the
-- exact crossing table and its output row count.
theorem boundaryPlan_work (z : KeyState) :
    boundaryPlan.cost z=4*z.2.length+CutEventsWords.cutCount (events z.1.1)+11 := by
  change 1+WeightedRows.plan.cost (boundaryInput z.1.1 z.2)+1=_
  rw [WeightedRows.plan_cost]
  change 1+(4*z.2.length+CutEventsWords.cutCount (events z.1.1)+9)+1=_
  omega

-- Sketch: One cut-price quotient for every returned boundary.
theorem coefficientPlan_work (z : KeyState) :
    coefficientPlan.cost z=3*z.2.length+7 := by
  change 1+PriceWords.plan.cost (cutInput z.1.1 z.2)+1=_
  rw [PriceWords.plan_cost]
  change 1+(3*z.2.length+5)+1=_
  omega

-- Sketch: A single actual signed update per retained member
-- query and a split-vertex initialization.
theorem potentialPlan_work (z : CoeffState) :
    potentialPlan.cost z=4*z.1.2.length+CutEventsWords.vertices (events z.1.1)+
      CutEventsWords.edges (events z.1.1)+11 := by
  change 1+PotentialWords.plan.cost (potentialInput z.1.1 z.1.2 z.2)+1=_
  rw [PotentialWords.plan_cost]
  change 1+(4*z.1.2.length+(CutEventsWords.vertices (events z.1.1)+CutEventsWords.edges (events z.1.1))+9)+1=_
  omega

-- Sketch: Load quotient and final price assembly each visit an
-- actual old-coordinate array, independent of its data values.
theorem priceFinishPlan_work (z : PotentialState) :
    priceFinishPlan.cost z=3*(loadDenoms z.1).length+3*(oldPrices z.1).length+13 := by
  change (1+PriceWords.plan.cost (loadInput z.1))+
    (1+FinishPrices.plan.cost (finishInput z.1 z.2 (loadCoeffs z.1)))+1=_
  rw [PriceWords.plan_cost,FinishPrices.plan_cost]
  change (1+(3*(loadDenoms z.1).length+5))+(1+(3*(oldPrices z.1).length+5))+1=_
  omega

-- Sketch: One quotient per actual old primal coordinate.
theorem primalFinishPlan_work (z : Input × List Parts) :
    primalFinishPlan.cost z=3*(primal z.1).2.1.length+6 := by
  change 1+PrimalWords.plan.cost (primal z.1)=_
  rw [PrimalWords.plan_cost]
  omega

private theorem natSums_length (a : NatSums.Input) : (NatSums.output a).length=a.1 := by
  have h (rs : List (ℕ × ℕ)) (xs : List ℕ) :
      (rs.foldl NatSums.step xs).length=xs.length := by
    induction rs generalizing xs with
    | nil => rfl
    | cons r rs ih => simp [NatSums.step,ih]
  unfold NatSums.output
  rw [h,List.length_replicate]

-- Sketch: Weighted scatter initializes the precise number of
-- actual cut cells and every scatter preserves its array size.
theorem boundary_length (x : Input) :
    (boundary x).length=CutEventsWords.cutCount (events x) := natSums_length _

/-- Simultaneous bound for every raw finite readout input, using
the actual expansion volumes and key width. -/
def work (x : Input) : ℕ :=
  CutEventsWords.work (events x)+
    4*Expand.volume (CutEventsWords.memberInput (events x))+
    4*Expand.volume (CutEventsWords.candidateInput (events x))+
    4*CutEventsWords.cutCount (events x)+CutEventsWords.vertices (events x)+
    CutEventsWords.edges (events x)+3*(loadDenoms x).length+3*(oldPrices x).length+
    3*(primal x).2.1.length+52


-- Sketch: The first six event subregions are already fully
-- paid by the bound on the complete crossing CSR output.
private theorem eventPrefix_work (x : Input) :
    queryPlan.cost x+crossingPlan.cost (x,uniqueQueries x)≤CutEventsWords.work (events x)+4 := by
  have h := Nat.add_le_add (queryPlan_work x) (crossingPlan_work x)
  unfold CutEventsWords.work
  change _ ≤ _
  have h' (a b c d e f g : ℕ) :
      (a+b+c+2)+(d+e+f+2)≤a+b+c+d+e+f+g+4 := by omega
  exact h.trans (h' _ _ _ _ _ _ _)

-- Sketch: The exact sequence of retained local regions has
-- the following additive cost, independently of output values.
theorem plan_cost_parts (x : Input) :
    plan.cost x =
      queryPlan.cost x+crossingPlan.cost (x,uniqueQueries x)+
      boundaryPlan.cost ((x,uniqueQueries x),crossKeys x)+
      coefficientPlan.cost ((x,uniqueQueries x),boundary x)+
      potentialPlan.cost ((x,uniqueQueries x),cutCoeffs x)+
      priceFinishPlan.cost (x,potentials x)+
      primalFinishPlan.cost (x,FinishPrices.output (finishInput x (potentials x) (loadCoeffs x))) := by
  simp only [plan,pricesPlan,potentialsPlan,cutsPlan,boundariesPlan,keysPlan,Algorithm.congr,Algorithm.thenDo]

private theorem combine_fees (E A C L n m a b c P Q R Z U V : ℕ)
    (hP : P≤E+4) (hQ : Q≤4*C+L+11) (hR : R≤3*L+7)
    (hZ : Z≤4*A+n+m+11) (hU : U≤3*a+3*b+13) (hV : V≤3*c+6) :
    P+Q+R+Z+U+V≤E+4*A+4*C+4*L+n+m+3*a+3*b+3*c+52 := by
  omega

-- Sketch: The actual emitted singleton keys and the actual
-- distinct queries are bounded by their respective expansions,
-- and the weighted scatter's output has precisely the cut count.
set_option maxHeartbeats 4000000 in
theorem work_le (x : Input) : plan.cost x≤work x := by
  let z := events x
  obtain ⟨_,hQ,_,hK⟩ := CutEventsWords.lengths_le z
  have h₁ := eventPrefix_work x
  have h₂ := boundaryPlan_work ((x,uniqueQueries x),crossKeys x)
  have h₃ := coefficientPlan_work ((x,uniqueQueries x),boundary x)
  have h₄ := potentialPlan_work ((x,uniqueQueries x),cutCoeffs x)
  have h₅ := priceFinishPlan_work (x,potentials x)
  have h₆ := primalFinishPlan_work (x,FinishPrices.output (finishInput x (potentials x) (loadCoeffs x)))
  have hK' (k c l : ℕ) (h : k≤c) : 4*k+l+11≤4*c+l+11 := by omega
  have hQ' (q a n m : ℕ) (h : q≤a) : 4*q+n+m+11≤4*a+n+m+11 := by omega
  rw [plan_cost_parts]
  unfold work
  refine combine_fees _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_
  · exact h₁
  · rw [h₂]
    simpa only [crossKeys,z] using hK' _ _ (CutEventsWords.cutCount (events x)) hK
  · simpa only [boundary_length] using h₃.le
  · rw [h₄]
    simpa only [uniqueQueries,z] using hQ' _ _ (CutEventsWords.vertices (events x)) (CutEventsWords.edges (events x)) hQ
  · exact h₅.le
  · exact h₆.le

theorem boundedSolves : plan.kernel.Solves (fun x y => y=output x) work :=
  plan.correct.bound work_le

end BlockFlow.Impl.Finite.Outer.ReadoutWords
