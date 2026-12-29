import BlockFlow.Gen.GridCertificate.Words.Plan
import BlockFlow.Gen.GridCertificate.IntegerPlan
import Engine.Library.ArcRowsWords.Correct

/-! Exact physical certificate interpretation. The primitive
signed products and comparisons reproduce the mathematical
integer certificate contributions and both stopping flags. -/

namespace BlockFlow.Gen.GridCertificate.Words
open Engine Engine.Library Engine.FixedGrid BlockFlow.Gen.BinaryRounding

variable {n m : ℕ}

private theorem integer_mul (a b : Parts) : integer (rawMul a b)=integer a*integer b := by
  apply Int.cast_injective (α:=ℝ)
  simpa [integer,raw] using raw_rawMul a b

private theorem integer_le (a b : Parts) : signedLE a b ↔ integer a ≤ integer b := by
  unfold signedLE integer
  omega

/-- The actual raw graph and all signed arrays represent the
existing exact integer certificate input. -/
structure Rep (x : Input) (a : BlockFlow.Gen.GridCertificate.Input n m) : Prop where
  graph : x.1=ArcRowsWords.sourceInput a.graph
  scale : denom x=a.denom
  flow : IntVectorRep (flow x) a.flow
  price : IntVectorRep (price x) a.price
  upper : IntVectorRep (upper x) a.upper
  cost : IntVectorRep (cost x) a.cost

/-- Exact packed source certificate arrays. -/
def source (a : BlockFlow.Gen.GridCertificate.Input n m) : Input :=
  (ArcRowsWords.sourceInput a.graph,a.denom,
    List.ofFn (fun e : Fin m => integerParts a.flow[e.val]),
    List.ofFn (fun v : Fin n => integerParts a.price[v.val]),
    List.ofFn (fun e : Fin m => integerParts a.upper[e.val]),
    List.ofFn (fun e : Fin m => integerParts a.cost[e.val]))

-- Sketch: All integer vectors are naturalized entrywise.
theorem source_rep (a : BlockFlow.Gen.GridCertificate.Input n m) : Rep (source a) a :=
  ⟨rfl,rfl,IntVectorRep.ofVector _,IntVectorRep.ofVector _,IntVectorRep.ofVector _,IntVectorRep.ofVector _⟩

variable {x : Input} {a : BlockFlow.Gen.GridCertificate.Input n m}

/-- The actual primitive edge's endpoints are the source endpoints. -/
-- Sketch: Read its indexed original endpoint record.
theorem Rep.edge (h : Rep x a) (e : Fin m) :
    NaturalIncidence.Endpoint.edge x.1 e.val=((a.graph.graph.src e).val,(a.graph.graph.dst e).val) := by
  rw [h.graph]
  simp [ArcRowsWords.sourceInput,NaturalIncidence.Endpoint.finiteInput,NaturalIncidence.Endpoint.edge,e.isLt]

-- Sketch: Decode the retained cost and both exact endpoint prices.
theorem Rep.gradient_value (h : Rep x a) (e : Fin m) :
    integer (gradient x e.val)=a.gradientNum e := by
  unfold gradient BlockFlow.Gen.GridCertificate.Input.gradientNum
  rw [h.edge e,integer_sub,integer_scale,integer_sub,h.cost.entry,h.price.entry,h.price.entry,h.scale]
  rfl

-- Sketch: Each side of the max decodes to the exact integer
-- product and the primitive signed comparison selects its maximum.
theorem Rep.gap_value (h : Rep x a) (e : Fin m) :
    integer (gap x e.val)=a.gapNum e := by
  unfold gap BlockFlow.Gen.GridCertificate.Input.gapNum
  let g := gradient x e.val
  let f := Coordinates.read (Words.flow x) e.val
  let s := FixedGrid.sub (FixedGrid.scale (denom x) (Coordinates.read (Words.upper x) e.val)) f
  let l := rawMul g f
  let r := negate (rawMul g s)
  have hl : integer l=a.gradientNum e * vectorFn a.flow e := by
    rw [integer_mul,h.gradient_value e,h.flow.entry e]
    rfl
  have hr : integer r=-(a.gradientNum e*((a.denom:ℤ)*vectorFn a.upper e-vectorFn a.flow e)) := by
    rw [integer_negate,integer_mul,integer_sub,integer_scale,h.gradient_value e,h.upper.entry e,h.scale,h.flow.entry e]
    rfl
  change integer (if signedLE l r then r else l)=_
  by_cases hb : signedLE l r
  · have hc := (integer_le l r).mp hb
    rw [hl,hr] at hc
    simp only [if_pos hb,hr]
    exact (max_eq_right hc).symm
  · have hc : integer r ≤ integer l := le_of_not_ge (fun hh => hb ((integer_le l r).mpr hh))
    rw [hl,hr] at hc
    simp only [if_neg hb,hl]
    exact (max_eq_left hc).symm

-- Sketch: The exact signed multiplication reads the same cost
-- and stored flow numerator at the original edge index.
theorem Rep.objective_value (h : Rep x a) (e : Fin m) :
    integer (objective x e.val)=a.objectiveNum e := by
  unfold objective BlockFlow.Gen.GridCertificate.Input.objectiveNum
  rw [integer_mul,h.cost.entry,h.flow.entry]
  rfl

/-- Signed raw sums decode to the original two accumulated numerators. -/
def SumsRep (z : Sums) (s : BlockFlow.Gen.GridCertificate.Sums) : Prop :=
  integer z.1=s.gap ∧ integer z.2=s.objective

-- Sketch: Add the exact two new contributions to the corresponding
-- old signed running totals.
theorem SumsRep.step (h : Rep x a) (e : Fin m) (z : Sums)
    (s : BlockFlow.Gen.GridCertificate.Sums) (hs : SumsRep z s) :
    SumsRep (update x z e.val) (sumStep a e s).value := by
  unfold SumsRep update sumStep
  simp only [Charged.pay_value,integer_add,h.gap_value,h.objective_value,hs.1,hs.2,and_self]

-- Sketch: Actual indexed enumeration gives one local update
-- per edge, in exactly the source scan order.
theorem sumsFold_rep (h : Rep x a) (es : List (Fin m)) (z : Sums)
    (s : BlockFlow.Gen.GridCertificate.Sums) (hs : SumsRep z s) :
    SumsRep ((es.map Fin.val).foldl (update x) z) (sumFold a es s).value := by
  induction es generalizing z s with
  | nil => exact hs
  | cons e es ih => exact ih _ _ (SumsRep.step h e z s hs)

/-- The final raw result decodes every exact integer total and
returns the exact source stopping and positivity flags. -/
def ResultRep (r : Result) (s : BlockFlow.Gen.GridCertificate.Result) : Prop :=
  integer r.1=s.gap ∧ integer r.2.1=s.objective ∧ integer r.2.2.1=s.excess ∧
    r.2.2.2.1=(if s.passes then 1 else 0) ∧ r.2.2.2.2=(if s.positive then 1 else 0)

-- Sketch: The excess computation and comparison numerators
-- use the same denominator powers. Boolean order tests agree
-- with signed integer order after decoding.
theorem finish_rep (μ : ℕ) (z : Sums) (s : BlockFlow.Gen.GridCertificate.Sums)
    (hs : SumsRep z s) : ResultRep (finish μ z) (BlockFlow.Gen.GridCertificate.finish μ s) := by
  have he : integer (FixedGrid.sub (FixedGrid.scale 2 z.1) (FixedGrid.scale μ z.2))=
    2*s.gap-(μ:ℤ)*s.objective := by
    rw [integer_sub,integer_scale,integer_scale,hs.1,hs.2]
    rfl
  refine ⟨hs.1,hs.2,he,?_,?_⟩
  · let e := FixedGrid.sub (FixedGrid.scale 2 z.1) (FixedGrid.scale μ z.2)
    have he' : signedLE (FixedGrid.scale 4 e) (μ*μ,0) ↔
        4*(2*s.gap-(μ:ℤ)*s.objective)≤(μ:ℤ)*μ := by
      rw [integer_le,integer_scale,he]
      simp [integer,Int.natCast_mul]
    change (if (FixedGrid.scale 4 e).1≤(FixedGrid.scale 4 e).2+μ*μ then 1 else 0)=_
    have hcond : ((FixedGrid.scale 4 e).1≤(FixedGrid.scale 4 e).2+μ*μ) ↔
        4*(2*s.gap-(μ:ℤ)*s.objective)≤(μ:ℤ)*μ := by
      simpa [signedLE,Nat.add_comm] using he'
    by_cases hh : (FixedGrid.scale 4 e).1≤(FixedGrid.scale 4 e).2+μ*μ
    · have hyes := hcond.mp hh
      simp [hh,BlockFlow.Gen.GridCertificate.finish,hyes]
    · have hno := fun h => hh (hcond.mpr h)
      simp [hh,BlockFlow.Gen.GridCertificate.finish,lt_of_not_ge hno]
  · have hcond : (μ+(FixedGrid.scale 2 z.2).2≤(FixedGrid.scale 2 z.2).1) ↔
        (μ:ℤ)≤2*s.objective := by
      have hh := integer_le (μ,0) (FixedGrid.scale 2 z.2)
      rw [integer_scale,hs.2] at hh
      simpa [signedLE,integer] using hh
    change (if μ+(FixedGrid.scale 2 z.2).2≤(FixedGrid.scale 2 z.2).1 then 0 else 1)=_
    by_cases hh : μ+(FixedGrid.scale 2 z.2).2≤(FixedGrid.scale 2 z.2).1
    · have hno := not_lt_of_ge (hcond.mp hh)
      simp [hh,BlockFlow.Gen.GridCertificate.finish,hno]
    · have hyes := lt_of_not_ge (fun h => hh (hcond.mpr h))
      simp [hh,BlockFlow.Gen.GridCertificate.finish,hyes]

/-- Every physical result word and flag agrees with the exact
source certificate test for arbitrary represented integer arrays. -/
-- Sketch: Initialize the two signed sums at zero and carry
-- their exact representation through the entire edge scan.
theorem output_rep (h : Rep x a) : ResultRep (output x) (testPlan a).value := by
  have hm : x.1.2.1=m := by rw [h.graph]; rfl
  have he : (List.finRange m).map Fin.val=List.range m := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp
  have hs := sumsFold_rep h (List.finRange m) ((0,0),(0,0)) ⟨0,0⟩ ⟨rfl,rfl⟩
  rw [he] at hs
  unfold output sums testPlan
  rw [h.scale,hm]
  exact finish_rep _ _ _ hs

end BlockFlow.Gen.GridCertificate.Words
