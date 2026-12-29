import Engine.Library.ForestWords.Residual
import BlockFlow.Gen.ForestRoute.Words.Representation
import BlockFlow.Gen.ForestRoute.Residual

/-! Exact raw residual computation. The graph's original
endpoint words identify the same two indexed source writes.
The mathematical balance residual is inherited from the
existing common-denominator source theorem. -/

namespace BlockFlow.Gen.ForestRoute.Words
open Engine Engine.Library Engine.FixedGrid BlockFlow.Gen.BinaryRounding

variable {n m : ℕ}

def residualEnv (x : Euler.Input n m) (M : Vector ℤ m) :
    ForestWords.Residual.Env :=
  (ArcRowsWords.sourceInput x,List.ofFn (fun e : Fin m => integerParts M[e.val]))

def residualInput (x : Euler.Input n m) (M : Vector ℤ m) (D : Vector ℤ n) :
    ForestWords.Residual.Input :=
  (residualEnv x M,List.ofFn (fun i : Fin n => integerParts D[i.val]))

-- Sketch: The old demand and flow words represent their source
-- integer vectors exactly. The two source writes, including
-- the second read after the first write, agree with the actual
-- signed array operations.
theorem residualStep_rep (x : Euler.Input n m) (M : Vector ℤ m) (e : Fin m)
    (d : Vector ℤ n) (r : List Parts) (h : IntVectorRep r d) :
    IntVectorRep (ForestWords.Residual.step (residualEnv x M) r e.val) (residualStep x M e d) := by
  let u := x.graph.src e
  let v := x.graph.dst e
  let q := Coordinates.read (residualEnv x M).2 e.val
  have hq : integer q=vectorFn M e := (IntVectorRep.ofVector M).entry e
  have huv : NaturalIncidence.Endpoint.edge (residualEnv x M).1 e.val=(u.val,v.val) := by
    simp [residualEnv,ArcRowsWords.sourceInput,NaturalIncidence.Endpoint.finiteInput,
      NaturalIncidence.Endpoint.edge,e.isLt,u,v]
  unfold ForestWords.Residual.step residualStep
  rw [huv]
  let a := FixedGrid.add (Coordinates.read r u.val) q
  have ha : integer a=vectorFn d u+vectorFn M e := by
    change integer (FixedGrid.add (Coordinates.read r u.val) q)=_
    rw [integer_add,h.entry u,hq]
    rfl
  have h₁ := h.set u a _ ha
  let b := FixedGrid.sub (Coordinates.read (r.set u.val a) v.val) q
  have hb : integer b=vectorFn (d.set u.val (vectorFn d u+vectorFn M e)) v-vectorFn M e := by
    change integer (FixedGrid.sub (Coordinates.read (r.set u.val a) v.val) q)=_
    rw [integer_sub,h₁.entry v,hq]
    rfl
  exact h₁.set v b _ hb

-- Sketch: Induct over the exact edge enumeration and use one
-- local source correspondence for each primitive update.
theorem residualFold_rep (x : Euler.Input n m) (M : Vector ℤ m) (es : List (Fin m))
    (d : Vector ℤ n) (r : List Parts) (h : IntVectorRep r d) :
    IntVectorRep ((es.map Fin.val).foldl (ForestWords.Residual.step (residualEnv x M)) r)
      (residualFold x M es d).value := by
  induction es generalizing d r with
  | nil => exact h
  | cons e es ih =>
    change IntVectorRep ((es.map Fin.val).foldl _ (ForestWords.Residual.step (residualEnv x M) r e.val))
      (residualFold x M es (residualStep x M e d)).value
    exact ih _ _ (residualStep_rep x M e d r h)

/-- Every physical residual array coordinate is the represented
source residual numerator. -/
-- Sketch: The original edge IDs are scanned in exact finite
-- enumeration order, starting from the stored demand.
theorem residual_output (x : Euler.Input n m) (M : Vector ℤ m) (D : Vector ℤ n) :
    IntVectorRep (ForestWords.Residual.output (residualInput x M D)) (residualPlan x M D).value := by
  have hr : (List.finRange m).map Fin.val=List.range m := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp
  have h := residualFold_rep x M (List.finRange m) D
    (List.ofFn (fun i : Fin n => integerParts D[i.val])) (IntVectorRep.ofVector D)
  rw [hr] at h
  exact h

end BlockFlow.Gen.ForestRoute.Words
