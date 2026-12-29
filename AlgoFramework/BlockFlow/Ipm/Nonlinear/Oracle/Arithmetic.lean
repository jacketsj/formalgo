import BlockFlow.Rbcd.BlockSolver.Arithmetic.Gradient

/-! # Opaque arithmetic for one grouped saddle block

Each cell of the selected block has a stored reference value,
linear cost, price and barrier multiplicity. The moved point
clamps the nonpositive factor exactly as `Saddle.moved` does.
A load block invokes one cost-gradient oracle on its new local
load vector. A flow or slack block skips that call. -/
namespace BlockFlow.Ipm.Nonlinear.Oracle
open Engine BlockFlow.Spec Rbcd.BlockSolver.Arithmetic

abbrev Vec (V : Type) (k : Nat) := Fin k→V
abbrev CostCall (V : Type) (k : Nat) := Vec V k→Method (OpRet V) (Vec V k)

structure Data (V : Type) (k : Nat) where
  base : Vec V k
  linear : Vec V k
  price : Vec V k
  mult : Vec V k
  h : V
  alpha : V
  tau : V
  loads : Bool

variable {V : Type} {k : Nat}

/-- Always positive on exact replies with a positive base entry. -/
def movedCellM (zero one h base r : V) : Method (OpRet V) V := do
  let hr : V ← Method.ask (R:=OpRet V) (.mul h r)
  let fac : V ← Method.ask (R:=OpRet V) (.add one hr)
  let bad : Bool ← Method.ask (R:=OpRet V) (.le fac zero)
  if bad then pure base else Method.ask (R:=OpRet V) (.mul base fac)

def movedM [Inhabited V] (zero one : V) (d : Data V k) (r : Vec V k) : Method (OpRet V) (Vec V k) :=
  Method.gather (fun j=>movedCellM zero one d.h (d.base j) (r j))

/-- The scaled residual adds the supplied cost term, subtracts
barrier and price terms, then uses the common αh denominator. -/
def residualCellM (d : Data V k) (den : V) (z g : Vec V k) (j : Fin k) : Method (OpRet V) V := do
  let c : V ← Method.ask (R:=OpRet V) (.mul d.tau (g j))
  let l : V ← Method.ask (R:=OpRet V) (.add c (d.linear j))
  let v : V ← Method.ask (R:=OpRet V) (.div (d.mult j) (z j))
  let a : V ← Method.ask (R:=OpRet V) (.sub l v)
  let b : V ← Method.ask (R:=OpRet V) (.sub a (d.price j))
  let scale : V ← Method.ask (R:=OpRet V) (.div (d.base j) den)
  Method.ask (R:=OpRet V) (.mul scale b)

def residualM [Inhabited V] (d : Data V k) (den : V) (z g : Vec V k) : Method (OpRet V) (Vec V k) :=
  Method.gather (residualCellM d den z g)

def blockM [Inhabited V] (d : Data V k) (cost : CostCall V k) (r : Vec V k) : Method (OpRet V) (Vec V k) := do
  let zero : V ← Method.ask (R:=OpRet V) (.const 0)
  let one : V ← Method.ask (R:=OpRet V) (.const 1)
  let den : V ← Method.ask (R:=OpRet V) (.mul d.alpha d.h)
  let z ← movedM zero one d r
  let g ← (if d.loads then cost z else pure (fun _=>zero))
  residualM d den z g

theorem movedCellM_within (zero one h base r : V) (hCost : Nat) :
    (movedCellM zero one h base r).Within (opFee hCost) 4 := by
  unfold movedCellM
  refine (Method.within_ask (R:=OpRet V) (.mul h r) (opFee hCost)).bind (m:=3) fun hr=>?_
  refine (Method.within_ask (R:=OpRet V) (.add one hr) (opFee hCost)).bind (m:=2) fun fac=>?_
  refine (Method.within_ask (R:=OpRet V) (.le fac zero) (opFee hCost)).bind (m:=1) fun bad=>?_
  cases bad
  · exact Method.within_ask _ _
  · exact Method.within_pure _ _

theorem movedM_within [Inhabited V] (zero one : V) (d : Data V k) (r : Vec V k) (hCost : Nat) :
    (movedM zero one d r).Within (opFee hCost) (k*4) := by
  unfold movedM
  exact gather_within (fun j=>movedCellM_within zero one d.h (d.base j) (r j) hCost)

theorem residualCellM_within (d : Data V k) (den : V) (z g : Vec V k) (j : Fin k) (hCost : Nat) :
    (residualCellM d den z g j).Within (opFee hCost) 7 := by
  unfold residualCellM
  exact (Method.within_ask (R:=OpRet V) (.mul d.tau (g j)) (opFee hCost)).bind (m:=6) fun c=>
    (Method.within_ask (R:=OpRet V) (.add c (d.linear j)) (opFee hCost)).bind (m:=5) fun l=>
    (Method.within_ask (R:=OpRet V) (.div (d.mult j) (z j)) (opFee hCost)).bind (m:=4) fun v=>
    (Method.within_ask (R:=OpRet V) (.sub l v) (opFee hCost)).bind (m:=3) fun a=>
    (Method.within_ask (R:=OpRet V) (.sub a (d.price j)) (opFee hCost)).bind (m:=2) fun b=>
    (Method.within_ask (R:=OpRet V) (.div (d.base j) den) (opFee hCost)).bind (m:=1) fun scale=>
      Method.within_ask (R:=OpRet V) (.mul scale b) (opFee hCost)

theorem residualM_within [Inhabited V] (d : Data V k) (den : V) (z g : Vec V k) (hCost : Nat) :
    (residualM d den z g).Within (opFee hCost) (k*7) := by
  unfold residualM
  exact gather_within (fun j=>residualCellM_within d den z g j hCost)

/-- Only one cost-gradient oracle invocation is possible. -/
def blockFee (k T : Nat) : Nat := 3+11*k+T

-- Sketch: Three scalar setup requests, one moved-point gather
-- of four requests per cell, and one residual gather of seven.
-- The single possible cost-gradient invocation has its own fee T.
theorem blockM_within [Inhabited V] (d : Data V k) (cost : CostCall V k) (r : Vec V k)
    (hCost T : Nat) (hc : ∀ z,(cost z).Within (opFee hCost) T) :
    (blockM d cost r).Within (opFee hCost) (blockFee k T) := by
  unfold blockM blockFee
  refine ((Method.within_ask (R:=OpRet V) (.const 0) (opFee hCost)).bind
    (m:=1+(1+(k*4+(T+k*7)))) ?_).mono (by simp only [opFee]; omega)
  intro zero
  refine (Method.within_ask (R:=OpRet V) (.const 1) (opFee hCost)).bind ?_
  intro one
  refine (Method.within_ask (R:=OpRet V) (.mul d.alpha d.h) (opFee hCost)).bind ?_
  intro den
  refine (movedM_within (V:=V) zero one d r hCost).bind ?_
  intro z
  have hp : (if d.loads then cost z else pure (fun _ : Fin k=>(zero : V))).Within (opFee hCost) T := by
    split
    · exact hc z
    · exact Method.within_pure _ _
  exact hp.bind (fun g=>residualM_within d den z g hCost)

end BlockFlow.Ipm.Nonlinear.Oracle
