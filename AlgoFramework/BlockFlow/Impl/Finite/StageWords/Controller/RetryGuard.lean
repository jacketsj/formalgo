import BlockFlow.Impl.Finite.OuterCheckedNumerical
import Engine.RawMetricPlan

/-! Physical pre-execution guards for the raw header and
owned solver retry. The complete raw header metric visits
each original field once. The retry guard reads the declared
row lengths once and the immutable public scalar controls.
No trial state or random digit is accessed by either guard. -/

namespace BlockFlow.Impl.Finite.Outer.StageWords.Controller
open Engine Engine.FixedGrid.Storage MachineKit.Control
open BlockFlow.Impl.Finite.Serialization

namespace HeaderGuard
abbrev Input := PayloadHeader.Input × ℕ

def ok (x : Input) : ℕ :=
  let v := RawMetricPlan.measure x.1
  if max v.1 v.2≤x.2 then 1 else 0

def plan : Algorithm (fun x : Input => (x.1,ok x)) :=
  ((RawMetricPlan.plan PayloadHeader.Input).first ℕ).map
    (fun z => (z.1.1,if max z.1.2.1 z.1.2.2 ≤ z.2 then 1 else 0))

-- Sketch: The physical scan has exactly the original
-- encoded-word maximum and length used by the source guard.
theorem ok_eq (x : PayloadHeader.Input) (W : ℕ) :
    ok (x,2^W)=1 ↔ (checkMetricPlan x W).value=true := by
  unfold ok
  rw [checkMetricPlan_ok]
  change (if max (RawMetricPlan.measure x).1 (RawMetricPlan.measure x).2≤2^W then (1:ℕ) else 0)=1 ↔ _
  rw [RawMetricPlan.metric_eq]
  split_ifs <;> simp_all

def work (x : Input) := RawMetricPlan.work x.1+1

theorem plan_cost (x : Input) : plan.cost x=work x := rfl
end HeaderGuard

namespace RetryGuard
/-- Retry header, repeat count, slice width, row support,
operand bit exponent, corresponding magnitude cap and
public work allowance. -/
abbrev Input := Retry.Header × (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)

def r (x : Input) := x.2.1
def width (x : Input) := x.2.2.1
def s (x : Input) := x.2.2.2.1
def b (x : Input) := x.2.2.2.2.1
def B (x : Input) := x.2.2.2.2.2.1
def budget (x : Input) := x.2.2.2.2.2.2

def rowStep (x : Input) (ok i : ℕ) :=
  if ok=1 ∧ (Coordinates.read x.1.1.1.2.1.1 i)≤ s x then 1 else 0
def rowOk (x : Input) := (List.range x.1.1.1.2.1.1.length).foldl (rowStep x) 1

def paramOk (x : Input) : Prop :=
  let p := x.1.1.2.1
  let v := RawMetricPlan.measure p
  max v.1 v.2≤B x ∧ priceNumeratorBound p≤B x ∧ responseNumeratorBound p≤B x
instance (x : Input) : Decidable (paramOk x) := by unfold paramOk; infer_instance

def feeOk (x : Input) : Prop := rawRetryFee x.1 (r x) (width x) (s x) (b x)≤budget x
instance (x : Input) : Decidable (feeOk x) := by unfold feeOk; infer_instance

def ok (x : Input) : ℕ := if rowOk x=1 ∧ paramOk x ∧ feeOk x then 1 else 0

def rowCall : Algorithm (fun z : Input × ℕ × ℕ => rowStep z.1 z.2.1 z.2.2) :=
  Algorithm.act _
def rowPlan : Algorithm (fun x : Input => (x,rowOk x)) :=
  (Algorithm.rangeCalls (fun x : Input => x.1.1.1.2.1.1.length) rowStep rowCall).prepare
    (fun x => (x,1))
def plan : Algorithm (fun x : Input => (x.1,ok x)) :=
  rowPlan.map (fun z => (z.1.1,if z.2=1 ∧ paramOk z.1 ∧ feeOk z.1 then 1 else 0))

-- Sketch: The guarded scan takes one constant-size callback
-- per declared original row, plus loop and final framing.
theorem plan_cost (x : Input) : plan.cost x≤4*x.1.1.1.2.1.1.length+5 := by
  have h := Algorithm.rangeCalls_cost_le (fun x : Input => x.1.1.1.2.1.1.length)
    rowStep rowCall (fun _ _ => 1) (fun _ => by rfl) (x,1)
  simp only [List.map_const',List.sum_replicate,List.length_range,nsmul_eq_mul,Nat.cast_id] at h
  change 1+(Algorithm.rangeCalls (fun x : Input => x.1.1.1.2.1.1.length)
    rowStep rowCall).cost (x,1)+1≤_
  omega

-- Sketch: Generalize the retained accumulator. Every visited
-- declared row contributes exactly the same local comparison
-- as the source Boolean all test.
theorem rowOk_eq (x : Input) : rowOk x=1 ↔ rowLengthsOK x.1 (s x)=true := by
  let l := x.1.1.1.2.1.1
  have h (xs : List ℕ) (z : ℕ) :
      xs.foldl (rowStep x) z=1 ↔ z=1 ∧ ∀ i∈xs,Coordinates.read l i≤ s x := by
    induction xs generalizing z with
    | nil => simp
    | cons i is ih =>
      rw [List.foldl_cons,ih]
      have hlocal : rowStep x z i=1 ↔ z=1 ∧ Coordinates.read l i≤ s x := by
        unfold rowStep
        change (if z=1 ∧ Coordinates.read l i≤ s x then (1:ℕ) else 0)=1 ↔ _
        split_ifs <;> simp_all
      rw [hlocal]
      simp only [List.mem_cons,forall_eq_or_imp]
      tauto
  unfold rowOk rowLengthsOK
  rw [h]
  simp only [true_and,List.mem_range,List.all_eq_true,decide_eq_true_eq]
  constructor
  · intro h y hy
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hy
    have hh := h i hi
    unfold Coordinates.read at hh
    rw [List.getElem?_eq_getElem hi,Option.getD_some,he] at hh
    exact hh
  · intro h i hi
    unfold Coordinates.read
    rw [List.getElem?_eq_getElem hi,Option.getD_some]
    exact h _ (List.getElem_mem hi)

/-- A physically accepted retry guard is precisely the source
guard at the same public magnitude cap. -/
-- Sketch: Combine the checked row scan and exact scalar
-- metric with the original raw fee formula.
theorem ok_eq (hdr : Retry.Header) (r width s b budget : ℕ) :
    ok (hdr,r,width,s,b,2^b,budget)=1 ↔ (retryCheck hdr r width s b budget).value=true := by
  rw [retryCheck_ok]
  unfold ok
  have h (p : Prop) [Decidable p] : (if p then (1:ℕ) else 0)=1 ↔ p := by
    by_cases hp : p <;> simp [hp]
  rw [h]
  rw [rowOk_eq]
  unfold paramOk feeOk RetryGuard.r RetryGuard.width RetryGuard.s RetryGuard.b B RetryGuard.budget parameterOK
  dsimp only
  rw [RawMetricPlan.metric_eq]
  simp only [decide_eq_true_eq]

end RetryGuard
end BlockFlow.Impl.Finite.Outer.StageWords.Controller
