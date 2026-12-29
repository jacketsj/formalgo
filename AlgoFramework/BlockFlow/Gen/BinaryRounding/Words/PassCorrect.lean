import Engine.Library.EulerWords.BinaryPass
import BlockFlow.Gen.BinaryRounding.Words.AdjustmentCorrect

/-! Complete physical binary rounding pass. The immutable original
endpoint/CSR environment is reused, the actual numerator produces
the odd mask, and the represented greedy marks supply the exact
global reversal and per-edge integer halving. -/

namespace BlockFlow.Gen.BinaryRounding.Words
open Engine Engine.Library Engine.FixedGrid Engine.Library.EulerWords.BinaryPass
open BlockFlow.Gen.ForestRoute.Words

variable {n m : ℕ}

-- Sketch: Modulo two, signed difference and natural sum have
-- identical parity even for a negative integer.
theorem odd_eq (p : Parts) :
    odd p=(if integer p%2=1 then 1 else 0) := by
  unfold odd integer
  have h : (p.1+p.2)%2=0 ∨ (p.1+p.2)%2=1 := by omega
  rcases h with h | h <;> simp [h] <;> omega

/-- The retained graph and static costs agree with the original
represented rounding input. The mutable signed numerator
may have any actual raw sign-part representation. -/
structure PassRep (x : Input) (g : Euler.Input n m) (cost N : Vector ℤ m) : Prop where
  graph : x.1.1=ArcRowsWords.sourceInput g
  rows : x.1.2.1=ArcRowsWords.output (ArcRowsWords.sourceInput g)
  cost : IntVectorRep x.1.2.2 cost
  numerator : IntVectorRep x.2 N

/-- Exact packed initial bit state. -/
def passInput (g : Euler.Input n m) (cost N : Vector ℤ m) : Input :=
  ((ArcRowsWords.sourceInput g,ArcRowsWords.output (ArcRowsWords.sourceInput g),
    List.ofFn (fun e : Fin m => integerParts cost[e.val])),
    List.ofFn (fun e : Fin m => integerParts N[e.val]))

-- Sketch: Original static tables and naturalized integer vectors.
theorem passInput_rep (g : Euler.Input n m) (cost N : Vector ℤ m) :
    PassRep (passInput g cost N) g cost N :=
  ⟨rfl,rfl,IntVectorRep.ofVector _,IntVectorRep.ofVector _⟩

variable {x : Input} {g : Euler.Input n m} {cost N : Vector ℤ m}

-- Sketch: The physical parity callback reads exactly the old
-- represented integer at each original edge position.
theorem PassRep.mask_eq (h : PassRep x g cost N) :
    mask x=(sourceGraph (oddInput g N)).2 := by
  unfold mask sourceGraph
  apply List.ext_getElem
  · simp [h.numerator.length]
  · intro i hi hj
    have he : i < m := by simpa using hj
    simp only [List.getElem_map,List.getElem_range,List.getElem_ofFn]
    rw [odd_eq,h.numerator.entry ⟨i,he⟩]
    simp [oddInput,Euler.Input.use,vectorFn]

-- Sketch: Only the enabled mask changes with the current bit.
-- The original endpoint records and oriented CSR are retained.
theorem PassRep.orientInput_eq (h : PassRep x g cost N) :
    orientInput x=source (oddInput g N) := by
  unfold orientInput
  rw [h.graph,h.rows,h.mask_eq]
  rfl

-- Sketch: Apply the exact physical greedy orientation on the
-- actual represented odd input.
theorem PassRep.marks_rep (h : PassRep x g cost N) :
    MarksRep (marks x) (Euler.orient (oddInput g N)) := by
  unfold MarksRep marks
  rw [h.orientInput_eq,orient_output]

-- Sketch: All four local physical regions have their exact
-- source bridges. The actual reversal is decided by the source
-- signed sum and each halved word uses the same adjustment.
theorem PassRep.output_rep (h : PassRep x g cost N) :
    IntVectorRep (output x) (roundPassPlan g cost N).value := by
  let marks' := Euler.orient (oddInput g N)
  let flip := decide (0 < ∑ i, vectorFn cost i*Euler.signed marks' i)
  have hm : MarksRep (marks x) marks' := h.marks_rep
  have hc := signedCost_eq hm h.cost
  have hf : Engine.Library.EulerWords.Adjustment.flipWord (signedCost x)=(if flip then 1 else 0) := by
    unfold signedCost
    rw [flipWord_eq,hc,signedCostPlan_value]
    simp [flip]
  unfold output
  rw [hf]
  apply halfOutput_rep hm h.numerator flip
  intro e
  have he := roundEvenPlan_entry g cost N e
  change vectorFn (roundEvenPlan g cost N).value e=
    vectorFn N e+(if flip then -1 else 1)*Euler.signed marks' e at he
  have hh : (roundPassPlan g cost N).value[e.val]=vectorFn (roundEvenPlan g cost N).value e/2 := by
    simp [roundPassPlan,halvePlan,vectorPlan_value,vectorFn]
  rw [hh,he,adjustedEntry_eq]

/-- The complete physical pass preserves the static environment
and realizes the next source numerator vector. -/
-- Sketch: The original endpoint/CSR/cost fields are retained
-- unchanged in the actual pass output.
theorem PassRep.step (h : PassRep x g cost N) :
    PassRep (x.1,output x) g cost (roundPassPlan g cost N).value :=
  ⟨h.graph,h.rows,h.cost,h.output_rep⟩

end BlockFlow.Gen.BinaryRounding.Words
