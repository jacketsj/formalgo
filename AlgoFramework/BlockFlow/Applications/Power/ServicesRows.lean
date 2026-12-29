import BlockFlow.Applications.Power.ServicesPower
import BlockFlow.Applications.Power.Arithmetic.Rows
import BlockFlow.Gen.BinaryRounding.IntegerPlan
import Engine.MethodPostprocess

/-! # Measured local weighted-power rows

Each dot product visits precisely the local input dimension.
The gradient gather and summation visit that same local range,
and the final result is a physical vector of local adjoints.
Both the scalar fee and the recorded indexed-work fee are
bounded on every provider reply path.
-/
namespace BlockFlow.Applications.Power.Services
open Engine BlockFlow.Spec Arithmetic Finset
open BlockFlow.Rbcd.Ellipsoid.Solver.Dense BlockFlow.Gen.BinaryRounding
variable {V : Type} [Inhabited V] {k r : Nat}

/-- Read the two operands, update the running sum, and record
the traversal work at each local coordinate. -/
def dotWorkM (zero : V) (w x : Fin k→V) : Method (OpRet V) (Charged V) :=
  Method.foldWork (fun s i=>Method.localWork 4 (dotStep w x s i))
    (List.finRange k) (Charged.pay 1 zero)

theorem dotWorkM_erase (zero : V) (w x : Fin k→V) :
    Charged.value <$> dotWorkM zero w x=dotM zero w x := by
  simp only [dotWorkM,dotM,Method.foldWork_erase,Method.localWork_erase,Charged.pay_value]

theorem dotWorkM_cost (zero : V) (w x : Fin k→V) :
    (dotWorkM zero w x).Ensures (fun z=>z.cost ≤ 1+5*k) := by
  have h := Method.foldWork_cost (fun s i=>Method.localWork 4 (dotStep w x s i))
    (List.finRange k) (Charged.pay 1 zero) (fun _=>4)
    (fun s i=>Method.localWork_cost ..)
  exact h.weaken fun _ hn=>by simpa [List.map_const',mul_comm] using hn

/-- Measured local gradient scaling. -/
def scaleWorkM (c : V) (w : Fin k→V) : Method (OpRet V) (Charged (Fin k→V)) :=
  Method.gatherWork (fun i=>Method.localWork 2 (Method.ask (R:=OpRet V) (.mul c (w i)))) default

theorem scaleWorkM_erase (c : V) (w : Fin k→V) :
    Charged.value <$> scaleWorkM c w=scaleGradM c w := by
  simp only [scaleWorkM,scaleGradM,Method.gatherWork_default_erase,Method.localWork_erase]

theorem scaleWorkM_cost (c : V) (w : Fin k→V) :
    (scaleWorkM c w).Ensures (fun z=>z.cost ≤ 6*k+1) := by
  have h := Method.gatherWork_cost (fun i=>Method.localWork 2 (Method.ask (R:=OpRet V) (.mul c (w i))))
    default (fun _=>2) (fun _=>Method.localWork_cost ..)
  exact h.weaken fun _ hz=>by
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] at hz
    omega

/-- One local weighted row, with an actually measured dot
product, power computation and gradient gather. -/
def weightedWorkM (w : Fin k→V) (p : Nat) (x : Fin k→V) :
    Method (OpRet V) (Charged (Pair V k)) :=
  Method.bindWork (Method.localWork 1 (Method.ask (R:=OpRet V) (.const 0))) fun zero=>
  Method.bindWork (dotWorkM zero w x) fun total=>
  Method.bindWork (valueGradWorkM p total) fun q=>
  Method.bindWork (scaleWorkM q.2 w) fun g=>
    pure (Charged.pay 1 (q.1,g))

theorem weightedWorkM_erase (w : Fin k→V) (p : Nat) (x : Fin k→V) :
    Charged.value <$> weightedWorkM w p x=weightedValueGradM w p x := by
  simp only [weightedWorkM,weightedValueGradM,Method.bindWork_erase,Method.localWork_erase,
    dotWorkM_erase,valueGradWorkM_erase,scaleWorkM_erase]
  rfl

theorem weightedWorkM_cost (w : Fin k→V) (p : Nat) (x : Fin k→V) :
    (weightedWorkM w p x).Ensures (fun z=>z.cost ≤ 12*k+8*bits p+20) := by
  unfold weightedWorkM
  refine (Method.bindWork_cost _ _ 1 ((1+5*k)+(8*bits p+10+(6*k+1+1))) (Method.localWork_cost ..)
    (fun zero=>?_)).weaken (fun _ h=>by omega)
  exact Method.bindWork_cost _ _ _ _ (dotWorkM_cost (V:=V) zero w x) fun total=>
    Method.bindWork_cost _ _ _ _ (valueGradWorkM_cost (V:=V) p total) fun q=>
      Method.bindWork_cost _ _ _ _ (scaleWorkM_cost (V:=V) q.2 w) fun _=>le_rfl

/-- Add two represented value-gradient pairs in local coordinates. -/
def addWorkM (s t : Pair V k) : Method (OpRet V) (Charged (Pair V k)) :=
  Method.bindWork (Method.localWork 1 (Method.ask (R:=OpRet V) (.add s.1 t.1))) fun v=>
  Method.bindWork (Method.gatherWork
    (fun j=>Method.localWork 4 (Method.ask (R:=OpRet V) (.add (s.2 j) (t.2 j)))) default) fun g=>
    pure (Charged.pay 1 (v,g))

theorem addWorkM_erase (s t : Pair V k) :
    Charged.value <$> addWorkM s t=addPairM s t := by
  simp only [addWorkM,addPairM,Method.bindWork_erase,Method.localWork_erase,Method.gatherWork_default_erase]
  rfl

theorem addWorkM_cost (s t : Pair V k) :
    (addWorkM s t).Ensures (fun z=>z.cost ≤ 8*k+3) := by
  unfold addWorkM
  have hg := Method.gatherWork_cost
    (fun j=>Method.localWork 4 (Method.ask (R:=OpRet V) (.add (s.2 j) (t.2 j)))) default
    (fun _=>4) (fun _=>Method.localWork_cost ..)
  have hg' : (Method.gatherWork
      (fun j=>Method.localWork 4 (Method.ask (R:=OpRet V) (.add (s.2 j) (t.2 j)))) default).Ensures
      (fun z=>z.cost ≤ 8*k+1) := hg.weaken (fun _ h=>by
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] at h
    omega)
  refine (Method.bindWork_cost _ _ 1 (8*k+1+1) (Method.localWork_cost ..)
    (fun _=>Method.bindWork_cost _ _ (8*k+1) 1 hg' (fun _=>le_rfl))).weaken (fun _ h=>by omega)

/-- The row traversal retains each measured row and sums the
local gradient without touching any off-block coordinate. -/
def rowStepWork (w : Fin r→Fin k→V) (p : Nat) (x : Fin k→V) (s : Pair V k) (i : Fin r) :
    Method (OpRet V) (Charged (Pair V k)) :=
  Method.bindWork (weightedWorkM (w i) p x) fun t=>addWorkM s t

theorem rowStepWork_erase (w : Fin r→Fin k→V) (p : Nat) (x : Fin k→V) (s : Pair V k) (i : Fin r) :
    Charged.value <$> rowStepWork w p x s i=sumStepM (fun i=>weightedValueGradM (w i) p x) s i := by
  simp only [rowStepWork,sumStepM,Method.bindWork_erase,weightedWorkM_erase,addWorkM_erase]

def rowsWorkM (w : Fin r→Fin k→V) (p : Nat) (x : Fin k→V) :
    Method (OpRet V) (Charged (Pair V k)) :=
  Method.bindWork (Method.localWork 1 (Method.ask (R:=OpRet V) (.const 0))) fun zero=>
    Method.foldWork (rowStepWork w p x) (List.finRange r) (Charged.pay 1 (zero,fun _=>zero))

theorem rowsWorkM_erase (w : Fin r→Fin k→V) (p : Nat) (x : Fin k→V) :
    Charged.value <$> rowsWorkM w p x=rowsValueGradM w p x := by
  simp only [rowsWorkM,rowsValueGradM,sumValueGradM,Method.bindWork_erase,Method.localWork_erase,
    Method.foldWork_erase,Charged.pay_value,rowStepWork_erase]

-- Sketch: Sum the measured local row and addition fees, and
-- pay one control operation for each actual row visit.
theorem rowsWorkM_cost (w : Fin r→Fin k→V) (p : Nat) (x : Fin k→V) :
    (rowsWorkM w p x).Ensures (fun z=>z.cost ≤ 2+r*(20*k+8*bits p+24)) := by
  unfold rowsWorkM
  refine (Method.bindWork_cost _ _ 1 (1+r*(20*k+8*bits p+24)) (Method.localWork_cost ..)
    (fun zero=>?_)).weaken (fun _ h=>by omega)
  have h : ∀ s i,(rowStepWork w p x s i).Ensures (fun z=>z.cost ≤ 20*k+8*bits p+23) := by
    intro s i
    exact (Method.bindWork_cost _ _ _ _ (weightedWorkM_cost (w i) p x)
      (fun t=>addWorkM_cost s t)).weaken (fun _ h=>by omega)
  have hf := Method.foldWork_cost (rowStepWork w p x) (List.finRange r)
    (Charged.pay 1 (zero,fun _=>zero)) (fun _=>20*k+8*bits p+23) h
  exact hf.weaken fun _ hn=>by simpa [List.map_const',mul_comm,add_assoc] using hn

/-- Materialize the final local gradient vector, whose size is
the native block width. -/
def rowsCountedM (w : Fin r→Fin k→V) (p : Nat) (x : Fin k→V) :
    Method (OpRet V) (Charged (V×Vector V k)) :=
  Method.bindWork (rowsWorkM w p x) fun z=>
    let g := vectorPlan (fun j=>Charged.pay 1 (z.2 j)) default
    pure (Charged.pay (g.cost+1) (z.1,g.value))

-- Sketch: The measured row sum erases to the existing arithmetic
-- oracle. The final indexed materialization preserves every entry.
theorem rowsCountedM_exact (w : Fin r→Fin k→ℝ) (p : Nat) (x : Fin k→ℝ) :
    let z := (evalExact (rowsCountedM w p x)).value
    (z.1,vectorFn z.2)=evalExact (rowsValueGradM w p x) := by
  have h := congrArg evalExact (rowsWorkM_erase w p x)
  simp only [← bind_pure_comp,evalExact_bind,evalExact_pure] at h
  unfold rowsCountedM Method.bindWork
  simp only [evalExact_bind,evalExact_pure,Charged.pay_value]
  rw [← h]
  rw [vectorPlan_value]
  apply Prod.ext
  · rfl
  · funext j
    simp [vectorFn]

theorem rowsCountedM_cost (w : Fin r→Fin k→V) (p : Nat) (x : Fin k→V) :
    (rowsCountedM w p x).Ensures (fun z=>z.cost ≤ 4*k+3+r*(20*k+8*bits p+24)) := by
  unfold rowsCountedM
  refine (Method.bindWork_cost _ _ _ (4*k+1) (rowsWorkM_cost w p x)
    (fun z=>?_)).weaken (fun _ h=>by omega)
  simp only [Method.ensures_pure,Charged.pay_cost]
  have h := vectorPlan_cost_le (fun j=>Charged.pay 1 (z.2 j)) default (fee:=1) (fun _=>le_rfl)
  omega

theorem rowsCountedM_within (w : Fin r→Fin k→V) (p : Nat) (x : Fin k→V) (hCost : Nat) :
    (rowsCountedM w p x).Within (opFee hCost) (1+r*(4*k+2*bits p+6)) := by
  unfold rowsCountedM Method.bindWork
  have hw : (rowsWorkM w p x).Within (opFee hCost) (1+r*(4*k+2*bits p+6)) := by
    apply (Method.within_map_iff _ Charged.value _ _).mp
    rw [rowsWorkM_erase]
    exact rowsValueGradM_work w p x hCost
  exact hw.bind (m:=0) (fun _=>Method.within_pure _ _)

/-- Uniform combined price of one local weighted-power block. -/
def blockFee (r k p : Nat) := 4*k+4+r*(24*k+10*bits p+30)

-- Sketch: The measured indexed traversals and existing scalar
-- request tree are bounded on the same reply path.
theorem rowsCountedM_accounts (w : Fin r→Fin k→V) (p : Nat) (x : Fin k→V) (hCost : Nat) :
    (rowsCountedM w p x).Accounts (opFee hCost) (fun z t=>z.cost+t ≤ blockFee r k p) := by
  have h := Method.Accounts.and_ensures (rowsCountedM_within w p x hCost) (rowsCountedM_cost w p x)
  refine h.weaken fun _ _ ht=>?_
  unfold blockFee
  have hsum : r*(20*k+8*bits p+24)+r*(4*k+2*bits p+6)=r*(24*k+10*bits p+30) := by ring
  omega

end BlockFlow.Applications.Power.Services
