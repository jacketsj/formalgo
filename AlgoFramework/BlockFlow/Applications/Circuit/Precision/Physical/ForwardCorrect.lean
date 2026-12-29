import BlockFlow.Applications.Circuit.Precision.Physical.ForwardScan
import BlockFlow.Applications.Circuit.Precision.Physical.ScanLaws

/-! The initialized physical forward bank represents each intrinsic
source prefix followed by untouched zero cells. This invariant also
accounts for every retained-frame body call in the physical scan. -/
namespace BlockFlow.Applications.Circuit.Precision.Physical

open Engine FloatWords

variable {J n : Nat}

theorem read_append_left {A : Type} [Inhabited A] (xs ys : List A) (i : Nat)
    (hi : i < xs.length) :
    Coordinates.read (xs++ys) i = Coordinates.read xs i := by
  simp [Coordinates.read,List.getElem?_append_left hi]

theorem read_padded {A : Type} [Inhabited A] (v : Vector A n) (tail : List A) (i : Fin n) :
    Coordinates.read (v.toList++tail) i.val = v[i.val] := by
  rw [read_append_left _ _ _ (by simpa using i.isLt),read_vectorList]

theorem read_append_last {A : Type} [Inhabited A] (xs : List A) (a : A) :
    Coordinates.read (xs++[a]) xs.length = a := by
  simp [Coordinates.read]

theorem gate_eval_at (p : Static) (b : Nat) (literal : ℝ → Words) (input : Fin J → Words)
    (v : Vector Words n) (tail : List Words) (i : Nat) (g : Gate J n)
    (hS : gridScale p=scale b) (hx : p.2.1=List.ofFn input)
    (hr : gateAt p i=gateRow literal g) :
    gateEval (gateRequest p (v.toList++tail) i)=evalGate b literal input v g := by
  cases g <;> simp [gateRequest,hr,gateRow,gateEval,tag,inputValue,literalValue,
    operands,evalGate,hS,hx,read_ofFn,read_padded]

theorem gate_cost_at (p : Static) (b : Nat) (literal : ℝ → Words)
    (v : Vector Words n) (tail : List Words) (i : Nat) (g : Gate J n)
    (hS : gridScale p=scale b) (hr : gateAt p i=gateRow literal g)
    (hv : ∀ j : Fin n, Valid b v[j.val]) :
    gateRegion.plan.cost (gateRequest p (v.toList++tail) i) ≤ 10*b+40 := by
  cases g with
  | input j =>
    change 1+(if tag (gateRequest p (v.toList++tail) i)=0 then 1 else _) ≤ _
    have h : tag (gateRequest p (v.toList++tail) i)=0 := by simp [tag,gateRequest,hr,gateRow]
    simp [h]
  | constant a ha =>
    change 1+(if tag (gateRequest p (v.toList++tail) i)=0 then 1 else
      1+(if tag (gateRequest p (v.toList++tail) i)=1 then 1 else _)) ≤ _
    have h : tag (gateRequest p (v.toList++tail) i)=1 := by simp [tag,gateRequest,hr,gateRow]
    simp [h]
  | add j k | mul j k | div j k =>
    apply gate_cost b
    · exact hS
    · simpa [operands,gateRequest,hr,gateRow,read_padded] using hv j
    · simpa [operands,gateRequest,hr,gateRow,read_padded] using hv k

theorem forward_prefix (p : Static) (b C : Nat) (literal : ℝ → Words) (input : Fin J → Words)
    (d : DAG J n) (hS : gridScale p=scale b) (hC : magnitudeCap p=C)
    (hx : p.2.1=List.ofFn input)
    (hrows : ∀ i : Fin n, gateAt p i.val=Coordinates.read (rows literal d) i.val)
    (hn : n ≤ gateCount p) (hfit : ∀ i : Fin n, FitsWord C (forwardCounted b literal input d).1[i.val])
    (hvalid : ∀ i : Fin n, Valid b (forwardCounted b literal input d).1[i.val]) :
    forwardTick^[n] (forwardStart p) =
      (p,(forwardCounted b literal input d).1.toList++
        List.replicate (gateCount p-n) zeroWord,gateCount p-n) ∧
    Countdown.charge Scan.flag forwardTick forwardTickRegion.plan.cost n (forwardStart p) ≤
      n*(10*b+44)+1 := by
  induction d with
  | empty => simp [forwardStart,forwardCounted,Countdown.charge]
  | @snoc n d g ih =>
    let v := (forwardCounted b literal input d).1
    let w := evalGate b literal input v g
    have hrows' : ∀ i : Fin n, gateAt p i.val=Coordinates.read (rows literal d) i.val := by
      intro i
      have e := hrows i.castSucc
      rw [rows_snoc,read_append_left _ _ _ (by simpa [rows_length] using i.isLt)] at e
      exact e
    have hfit' : ∀ i : Fin n, FitsWord C v[i.val] := by
      intro i
      simpa [forwardCounted,v,Vector.getElem_push_lt i.isLt] using hfit i.castSucc
    have hvalid' : ∀ i : Fin n, Valid b v[i.val] := by
      intro i
      simpa [forwardCounted,v,Vector.getElem_push_lt i.isLt] using hvalid i.castSucc
    have hi := ih hrows' (by omega) hfit' hvalid'
    have hr : gateAt p n=gateRow literal g := by
      have e := hrows (Fin.last n)
      have he : (rows literal d).length=n := rows_length _ _
      rw [rows_snoc] at e
      simpa [← he,read_append_last] using e
    have hw : FitsWord C w := by simpa [forwardCounted,w,v] using hfit (Fin.last n)
    have hc : gateCount p-(gateCount p-n)=n := by omega
    have hrlen : gateCount p-n=gateCount p-(n+1)+1 := by omega
    constructor
    · rw [Function.iterate_succ_apply',hi.1]
      simp only [forwardTick,Scan.forwardTick,forwardWrite,hc,hC]
      rw [gate_eval_at p b literal input v _ n g hS hx hr,clampWord_exact _ _ hw]
      change (p,(v.toList++List.replicate (gateCount p-n) zeroWord).set n w,
        gateCount p-n-1)=(p,(v.push w).toList++List.replicate (gateCount p-(n+1)) zeroWord,
        gateCount p-(n+1))
      rw [List.set_append_right _ _ (by simp),hrlen,List.replicate_succ]
      rw [Vector.toList_push,List.append_assoc]
      simp
    · rw [Scan.charge_succ,hi.1]
      have hcost := gate_cost_at p b literal v (List.replicate (gateCount p-n) zeroWord)
        n g hS hr hvalid'
      change _ + (1+gateRegion.plan.cost (gateRequest p _ (gateCount p-(gateCount p-n)))+1)+2 ≤ _
      rw [hc]
      nlinarith only [hi.2,hcost]

theorem forward_source (b C : Nat) (c : Circuit J) (literal : ℝ → Words)
    (input : Fin J → Words)
    (hfit : ∀ i : Fin c.size, FitsWord C (forwardCounted b literal input c.dag).1[i.val])
    (hv : ∀ i : Fin c.size, Valid b (forwardCounted b literal input c.dag).1[i.val]) :
    let p := sourceStatic b C c literal input
    forwardOutput p = (p,(forwardCounted b literal input c.dag).1.toList) ∧
      forwardRegion.plan.cost p ≤ c.size*(10*b+45)+4 := by
  let p := sourceStatic b C c literal input
  have hn : gateCount p=c.size := (source_counts b C c literal input).2
  have h := forward_prefix p b C literal input c.dag rfl rfl rfl (fun _ => rfl)
    hn.ge hfit hv
  constructor
  · unfold forwardOutput Countdown.output
    rw [show Scan.remaining (forwardStart p)=c.size from hn,Scan.run_iterate,h.1]
    simp [hn,p]
  · change allocationWork p + Countdown.metered Scan.remaining Scan.flag forwardTick
      forwardTickRegion.plan.cost (forwardStart p)+1 ≤ _
    change gateCount p+2+Countdown.charge Scan.flag forwardTick forwardTickRegion.plan.cost
      (gateCount p) (forwardStart p)+1 ≤ _
    rw [hn]
    nlinarith only [h.2]

end BlockFlow.Applications.Circuit.Precision.Physical
