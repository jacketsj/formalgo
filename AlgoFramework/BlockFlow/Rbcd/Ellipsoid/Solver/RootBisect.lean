import BlockFlow.Rbcd.Ellipsoid.Solver.DenseArithmetic

/-! # Finite-precision square-root approximation

Bisect a public dyadic interval using only addition, multiplication,
division and comparison. Return the upper endpoint. Every step
comes from ordinary scalar requests, even for erroneous replies. -/
namespace BlockFlow.Rbcd.Ellipsoid.Solver.Root
open Engine BlockFlow.Spec

variable {V : Type}

def stepM (t two : V) (s : V×V) : Method (OpRet V) (V×V) := do
  let x ← Method.ask (R := OpRet V) (.add s.1 s.2)
  let mid ← Method.ask (R := OpRet V) (.div x two)
  let q ← Method.ask (R := OpRet V) (.mul mid mid)
  let below : Bool ← Method.ask (R := OpRet V) (.le q t)
  pure (if below then (mid,s.2) else (s.1,mid))

def bisectM (t two : V) : Nat → V×V → Method (OpRet V) (V×V)
  | 0,s => pure s
  | k+1,s => do
    let s' ← stepM t two s
    bisectM t two k s'

/-- M bounds the base-two exponent of the root. The additional
iterations refine the relative error for the given dimension. -/
def rounds (n M : Nat) := 2*M+n+2

def rootM (n M : Nat) (t : V) : Method (OpRet V) V := do
  let lo : V ← Method.ask (R := OpRet V) (.const 0)
  let hi : V ← Method.ask (R := OpRet V) (.const ((2:ℚ)^M))
  let two : V ← Method.ask (R := OpRet V) (.const 2)
  let s ← bisectM t two (rounds n M) (lo,hi)
  pure s.2

-- Sketch: Four scalar operations per bisection, followed by
-- an endpoint selection with no scalar arithmetic.
theorem stepM_within (t two : V) (s : V×V) (hCost : Nat) :
    (stepM t two s).Within (opFee hCost) 4 := by
  unfold stepM
  refine (Method.within_ask (R := OpRet V) (.add s.1 s.2) (opFee hCost)).bind (m:=3) fun x => ?_
  refine (Method.within_ask (R := OpRet V) (.div x two) (opFee hCost)).bind (m:=2) fun mid => ?_
  refine (Method.within_ask (R := OpRet V) (.mul mid mid) (opFee hCost)).bind (m:=1) fun q => ?_
  exact (Method.within_ask (R := OpRet V) (.le q t) (opFee hCost)).bind (m:=0) fun _ => Method.within_pure _ _

theorem bisectM_within (t two : V) (k : Nat) (s : V×V) (hCost : Nat) :
    (bisectM t two k s).Within (opFee hCost) (4*k) := by
  induction k generalizing s with
  | zero => simpa [bisectM] using (Method.within_pure s (opFee hCost))
  | succ k ih =>
    rw [bisectM,Nat.mul_succ,add_comm]
    exact (stepM_within t two s hCost).bind ih

theorem rootM_within (n M : Nat) (t : V) (hCost : Nat) :
    (rootM n M t).Within (opFee hCost) (3+4*rounds n M) := by
  unfold rootM
  refine ((Method.within_ask (R := OpRet V) (.const 0) (opFee hCost)).bind
    (m:=1+(1+4*rounds n M)) ?_).mono (by simp only [opFee]; omega)
  intro lo
  refine (Method.within_ask (R := OpRet V) (.const ((2:ℚ)^M)) (opFee hCost)).bind ?_
  intro hi
  refine (Method.within_ask (R := OpRet V) (.const 2) (opFee hCost)).bind ?_
  intro two
  exact (bisectM_within t two (rounds n M) (lo,hi) hCost).bind (m:=0) fun _=>Method.within_pure _ _

end BlockFlow.Rbcd.Ellipsoid.Solver.Root
