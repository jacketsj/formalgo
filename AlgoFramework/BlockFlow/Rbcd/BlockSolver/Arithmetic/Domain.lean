import BlockFlow.Rbcd.BlockSolver.Arithmetic.Basis
import BlockFlow.Rbcd.Ellipsoid.Solver.DenseProbe

/-! # Actual block-domain test

Visit each local axis. Padding coordinates are skipped; the
first violated coordinate in the original fiber order determines
the separator. The finite scan and output gather stay explicit.
The axis equivalence and lower-bound vector are supplied layout
data, so the probe never scans the other blocks. -/
namespace BlockFlow.Rbcd.BlockSolver.Arithmetic
open Engine BlockFlow.Spec Ellipsoid.Solver.Dense

variable {S : SaddleSystem} {i : Fin S.q} {V : Type}

abbrev Layout (S : SaddleSystem) (i : Fin S.q) := Axis S i ≃ Fin (dim S i)

def least (a : Fiber S i) : Option (Fiber S i) → Fiber S i
  | none => a
  | some b => min a b

/-- Scan by local index, keeping the least violated fiber key. -/
def scanM (axis : Layout S i) (lo : Fiber S i→V) (x : Vec V (dim S i)) :
    List (Fin (dim S i)) → Method (OpRet V) (Option (Fiber S i))
  | [] => pure none
  | j::js => do
    let tail ← scanM axis lo x js
    match axis.symm j with
    | .inl _ => pure tail
    | .inr c =>
      let bad : Bool ← Method.ask (R:=OpRet V) (.le (x j) (lo c))
      pure (if bad then some (least c tail) else tail)

def domainM [Inhabited V] (axis : Layout S i) (lo : Fiber S i→V) : DomainCall V (dim S i) :=
  fun x=>do
    let hit ← scanM axis lo x (List.finRange (dim S i))
    match hit with
    | none => pure none
    | some c =>
      let z : V ← Method.ask (R:=OpRet V) (.const 0)
      let m : V ← Method.ask (R:=OpRet V) (.const (-1))
      let a ← Method.gather (fun j : Fin (dim S i)=>pure (if axis.symm j = .inr c then m else z : V))
      pure (some a)

-- Sketch: At most one scalar comparison per visited local axis.
theorem scanM_within (axis : Layout S i) (lo : Fiber S i→V) (x : Vec V (dim S i))
    (js : List (Fin (dim S i))) (hCost : Nat) :
    (scanM axis lo x js).Within (opFee hCost) js.length := by
  induction js with
  | nil => exact Method.within_pure _ _
  | cons j js ih =>
    rw [scanM,List.length_cons]
    refine ih.bind (m:=1) ?_
    intro tail
    split
    · exact Method.within_pure _ _
    · rename_i c he
      exact (Method.within_ask (R:=OpRet V) (.le (x j) (lo c)) (opFee hCost)).bind (m:=0) fun _=>Method.within_pure _ _

-- Sketch: The optional separator takes two scalar constants;
-- its coordinate gather only selects between those constants.
theorem domainM_within [Inhabited V] (axis : Layout S i) (lo : Fiber S i→V)
    (x : Vec V (dim S i)) (hCost : Nat) :
    (domainM axis lo x).Within (opFee hCost) (dim S i+2) := by
  unfold domainM
  refine ((scanM_within axis lo x (List.finRange (dim S i)) hCost).bind (m:=2) ?_).mono (by simp)
  intro hit
  cases hit with
  | none => exact Method.within_pure _ _
  | some c =>
    refine (Method.within_ask (R:=OpRet V) (.const 0) (opFee hCost)).bind (m:=1) fun z=>?_
    refine (Method.within_ask (R:=OpRet V) (.const (-1)) (opFee hCost)).bind (m:=0) fun m=>?_
    have hg : (Method.gather (fun j : Fin (dim S i)=>pure (if axis.symm j = .inr c then m else z : V)) :
        Method (OpRet V) (Vec V (dim S i))).Within (opFee hCost) 0 := by
      simpa using (gather_within (b:=0) (hCost:=hCost) fun j : Fin (dim S i)=>
        Method.within_pure (if axis.symm j = .inr c then m else z : V) (opFee hCost))
    exact hg.bind (m:=0) fun _=>Method.within_pure _ _

end BlockFlow.Rbcd.BlockSolver.Arithmetic
