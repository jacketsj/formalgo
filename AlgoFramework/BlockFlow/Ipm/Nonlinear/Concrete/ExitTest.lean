import BlockFlow.Ipm.Nonlinear.Concrete.Load
import BlockFlow.Ipm.Nonlinear.Concrete.ExitExact
import BlockFlow.Ipm.Driver.Certificate

/-! # Actual acceptance test of the balanced nonlinear exit

Evaluate group loads in one edge scan. A separately priced value
and gradient callback supplies the total cost and its gradient.
The certificate then sums the original two affine endpoint terms
per edge and makes the exact acceptance comparison. -/
namespace BlockFlow.Ipm.Nonlinear.Concrete
open Engine BlockFlow.Spec BlockFlow.Ipm.Driver BlockFlow.Ipm.Certificate
open BlockFlow.Gen.Curvature Finset

variable {V : Type} {n m J : Nat}

abbrev ValueGradient (V : Type) (J : Nat) :=
  (Fin J→V) → Method (OpRet V) (V×(Fin J→V))

def certificateCellM (G : Digraph n m) (group : Fin m→Fin J) (lower upper coeff f : Fin m→V)
    (p : Fin n→V) (g : Fin J→V) (zero : V) (e : Fin m) : Method (OpRet V) V := do
  let a : V ← Method.ask (R:=OpRet V) (.mul (coeff e) (g (group e)))
  let b : V ← Method.ask (R:=OpRet V) (.sub (p (G.head e)) (p (G.tail e)))
  let red : V ← Method.ask (R:=OpRet V) (.sub a b)
  let flow : V ← Method.ask (R:=OpRet V) (.sub (f e) (lower e))
  let slack : V ← Method.ask (R:=OpRet V) (.sub (upper e) (f e))
  let l : V ← Method.ask (R:=OpRet V) (.mul red flow)
  let lneg : V ← Method.ask (R:=OpRet V) (.sub zero l)
  let r : V ← Method.ask (R:=OpRet V) (.mul red slack)
  let small : Bool ← Method.ask (R:=OpRet V) (.le lneg r)
  pure (if small then lneg else r)

def certificateStepM (G : Digraph n m) (group : Fin m→Fin J) (lower upper coeff f : Fin m→V)
    (p : Fin n→V) (g : Fin J→V) (zero acc : V) (e : Fin m) : Method (OpRet V) V := do
  let v ← certificateCellM G group lower upper coeff f p g zero e
  Method.ask (R:=OpRet V) (.add acc v)

def certificateM (G : Digraph n m) (group : Fin m→Fin J) (lower upper coeff f : Fin m→V)
    (p : Fin n→V) (g : Fin J→V) (total : V) : Method (OpRet V) V := do
  let zero : V ← Method.ask (R:=OpRet V) (.const 0)
  (List.finRange m).foldlM (certificateStepM G group lower upper coeff f p g zero) total

def testM (G : Digraph n m) (group : Fin m→Fin J) (lower upper coeff f : Fin m→V)
    (p : Fin n→V) (cost : ValueGradient V J) (ε δ : V) : Method (OpRet V) Bool := do
  let z ← loadM group lower coeff f
  let vg ← cost z
  let cert ← certificateM G group lower upper coeff f p vg.2 vg.1
  let one : V ← Method.ask (R:=OpRet V) (.const 1)
  let fac : V ← Method.ask (R:=OpRet V) (.add one ε)
  let scaled : V ← Method.ask (R:=OpRet V) (.mul fac cert)
  let threshold : V ← Method.ask (R:=OpRet V) (.add scaled δ)
  Method.ask (R:=OpRet V) (.le vg.1 threshold)

-- Sketch: Nine scalar operations evaluate the two endpoint terms
-- and select their minimum in the mathematical certificate.
theorem certificateCellM_within (G : Digraph n m) (group : Fin m→Fin J) (lower upper coeff f : Fin m→V)
    (p : Fin n→V) (g : Fin J→V) (zero : V) (e : Fin m) (hCost : Nat) :
    (certificateCellM G group lower upper coeff f p g zero e).Within (opFee hCost) 9 := by
  unfold certificateCellM
  exact (Method.within_ask (R:=OpRet V) (.mul (coeff e) (g (group e))) (opFee hCost)).bind (m:=8) fun a=>
    (Method.within_ask (R:=OpRet V) (.sub (p (G.head e)) (p (G.tail e))) (opFee hCost)).bind (m:=7) fun b=>
    (Method.within_ask (R:=OpRet V) (.sub a b) (opFee hCost)).bind (m:=6) fun red=>
    (Method.within_ask (R:=OpRet V) (.sub (f e) (lower e)) (opFee hCost)).bind (m:=5) fun flow=>
    (Method.within_ask (R:=OpRet V) (.sub (upper e) (f e)) (opFee hCost)).bind (m:=4) fun slack=>
    (Method.within_ask (R:=OpRet V) (.mul red flow) (opFee hCost)).bind (m:=3) fun l=>
    (Method.within_ask (R:=OpRet V) (.sub zero l) (opFee hCost)).bind (m:=2) fun lneg=>
    (Method.within_ask (R:=OpRet V) (.mul red slack) (opFee hCost)).bind (m:=1) fun r=>
    (Method.within_ask (R:=OpRet V) (.le lneg r) (opFee hCost)).bind (m:=0) fun _=>Method.within_pure _ _

theorem certificateM_within (G : Digraph n m) (group : Fin m→Fin J) (lower upper coeff f : Fin m→V)
    (p : Fin n→V) (g : Fin J→V) (total : V) (hCost : Nat) :
    (certificateM G group lower upper coeff f p g total).Within (opFee hCost) (1+10*m) := by
  unfold certificateM
  refine (Method.within_ask (R:=OpRet V) (.const 0) (opFee hCost)).bind (m:=10*m) ?_
  intro zero
  have h := Method.Within.foldlM (fun _=>10) (fun acc e=>
    (certificateCellM_within G group lower upper coeff f p g zero e hCost).bind (m:=1) fun v=>
      Method.within_ask (R:=OpRet V) (.add acc v) (opFee hCost)) total (List.finRange m)
  have he : ((List.finRange m).map fun _=>10).sum=10*m := by simp [List.sum_replicate,mul_comm]
  rw [he] at h
  exact h

-- Sketch: One sparse load scan, one value-gradient provider,
-- one certificate sum and five final comparison/arithmetic requests.
theorem testM_within (G : Digraph n m) (group : Fin m→Fin J) (lower upper coeff f : Fin m→V)
    (p : Fin n→V) (cost : ValueGradient V J) (ε δ : V) (hCost T : Nat)
    (hc : ∀ z,(cost z).Within (opFee hCost) T) :
    (testM G group lower upper coeff f p cost ε δ).Within (opFee hCost) (7+13*m+T) := by
  unfold testM
  refine ((loadM_within group lower coeff f hCost).bind (m:=T+((1+10*m)+5)) ?_).mono (by omega)
  intro z
  refine (hc z).bind ?_
  intro vg
  refine (certificateM_within G group lower upper coeff f p vg.2 vg.1 hCost).bind ?_
  intro cert
  exact (Method.within_ask (R:=OpRet V) (.const 1) (opFee hCost)).bind (m:=4) fun one=>
    (Method.within_ask (R:=OpRet V) (.add one ε) (opFee hCost)).bind (m:=3) fun fac=>
    (Method.within_ask (R:=OpRet V) (.mul fac cert) (opFee hCost)).bind (m:=2) fun scaled=>
    (Method.within_ask (R:=OpRet V) (.add scaled δ) (opFee hCost)).bind (m:=1) fun threshold=>
      Method.within_ask (R:=OpRet V) (.le vg.1 threshold) (opFee hCost)

end BlockFlow.Ipm.Nonlinear.Concrete
