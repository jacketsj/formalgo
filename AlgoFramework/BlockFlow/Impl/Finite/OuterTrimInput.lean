import BlockFlow.Impl.Finite.OuterTrim
import Engine.Library.SparseScatterPlan

/-! The reduced singleton trim input is written directly from the
stored point. One indexed scan emits the unit coefficient/flow
table, the loads and slacks, and the singleton length/index tables.
There is no separate computation of groups. -/

namespace BlockFlow.Impl.Finite.Outer

open Engine Engine.GridBracket Engine.FixedGridTrim BlockFlow.Ipm.GridTrim BlockFlow.Impl
open BlockFlow.Gen BlockFlow.Gen.Curvature BlockFlow.Ipm.Driver BlockFlow.Ipm.Loop

/-- Static proof-only trim view for a reduced singleton instance.
Only the coefficient and member/group tables are read by trim. -/
def singletonBase {n m : ℕ} (G : Digraph n m) (S : ℕ) : IpmIn ℕ n m m 0 m where
  tail := G.tail
  head := G.head
  group := id
  groupSize := fun _ => 1
  blockOf := id
  blockInv := id
  inc := fun _ => []
  members := fun j => [j]
  cuts := Fin.elim0
  coeff := fun _ => S
  flow := fun _ => 0
  slack := fun _ => 0
  load := fun _ => 0
  yBal := fun _ => 0
  yCap := fun _ => 0
  yLoad := fun _ => 0
  cFlow := fun _ => 0
  cSlack := fun _ => 0
  cLoad := fun _ => 0
  tau := 0
  w := fun _ => 0
  alpha := 0
  h := 0
  mu := 0
  sDemand := fun _ => 0
  cap := fun _ => 0

/-- All actual singleton row words, shared across the trim call. -/
abbrev TrimLists := List ℕ × List FixedGridFraction.Row × List ℕ × List ℕ × List ℕ

/-- The charged local row emission writes five cells, with exactly
one read of each of the stored primal coordinate words. -/
def trimRow {n m : ℕ} (p : PointData n m m) (S : ℕ) (e : Fin m) (z : TrimLists) :
    Charged TrimLists :=
  Charged.pay 10 (p.load[e.val]::z.1,(S,p.flow[e.val])::z.2.1,
    1::z.2.2.1,e.val::z.2.2.2.1,p.slack[e.val]::z.2.2.2.2)

/-- Emit the five needed lists in original index order. -/
def trimListsPlan {n m : ℕ} (p : PointData n m m) (S : ℕ) : Charged TrimLists :=
  (Charged.pay (2*m+1) (List.finRange m)).thenDo fun es =>
    Buckets.foldrPlan (trimRow p S) es ([],[],[],[],[])

/-- The one shared row fold returns each desired list with its
original order and without any duplicates. -/
-- Sketch: Induct over the actual finite index enumeration.
theorem trimListsPlan_value {n m : ℕ} (p : PointData n m m) (S : ℕ) :
    (trimListsPlan p S).value =
      (List.ofFn (fun j : Fin m => p.load[j.val]),
       List.ofFn (fun e : Fin m => (S,p.flow[e.val])),
       List.ofFn (fun _ : Fin m => 1),
       List.ofFn (fun e : Fin m => e.val),
       List.ofFn (fun e : Fin m => p.slack[e.val])) := by
  have h (es : List (Fin m)) :
      (Buckets.foldrPlan (trimRow p S) es ([],[],[],[],[])).value =
        (es.map (fun j => p.load[j.val]),es.map (fun e => (S,p.flow[e.val])),
          es.map (fun _ => 1),es.map Fin.val,es.map (fun e => p.slack[e.val])) := by
    induction es with
    | nil => rfl
    | cons e es ih => simp [Buckets.foldrPlan,trimRow,ih]
  simpa only [trimListsPlan,Charged.thenDo_value,Charged.pay_value,List.finRange,
    List.map_ofFn,Function.comp_def,id_eq] using h (List.finRange m)

/-- The singleton-table writing scan has linear structural work. -/
-- Sketch: The explicitly charged finite enumeration and fixed
-- fold callback visit exactly the original edge count.
theorem trimListsPlan_cost {n m : ℕ} (p : PointData n m m) (S : ℕ) :
    (trimListsPlan p S).cost ≤ 12*m+1 := by
  have h := Buckets.foldrPlan_cost (trimRow p S) (List.finRange m)
    ([],[],[],[],[]) 10 (fun _ _ => le_rfl)
  simp only [trimListsPlan,Charged.thenDo_cost,Charged.pay_cost,Charged.pay_value]
  have hh : (Buckets.foldrPlan (trimRow p S) (List.finRange m) ([],[],[],[],[])).cost ≤ 10*m := by
    simpa using h
  omega

/-- Assemble the lower-complete singleton trim call. The index
payload is shared with the identity edge-group table. -/
def singletonTrimInput {n m : ℕ} (p : PointData n m m) (S nb : ℕ) :
    Charged LowerComplete.Input :=
  (trimListsPlan p S).thenDo fun z =>
    Charged.pay 1 (((S,nb,z.1,z.2.1,z.2.2.1,z.2.2.2.1),z.2.2.2.1),z.2.2.2.2)

/-- The actual generated input is the standard checked trim
encoding of the represented singleton point. -/
-- Sketch: Singleton member rows encode as all lengths one
-- and the identity flattened payload, exactly the shared scan.
theorem singletonTrimInput_value {n m : ℕ} (G : Digraph n m)
    (p : PointData n m m) (S nb : ℕ) :
    (singletonTrimInput p S nb).value = lowerInput (p.trimInput (singletonBase G S)) S nb := by
  simp only [singletonTrimInput,Charged.thenDo_value,trimListsPlan_value,Charged.pay_value,
    lowerInput,completeInput,countedInput,memberRows,PointData.trimInput,singletonBase,
    Segments.countEncode,List.map_ofFn,Function.comp_def,List.map_cons,List.map_nil,List.length_cons,
    List.length_nil,id_eq,Nat.zero_add]
  have h (es : List (Fin m)) : (es.map (fun j => [j.val])).flatten = es.map Fin.val := by
    induction es with
    | nil => rfl
    | cons e es ih => simp [ih]
  have he : (List.ofFn (fun j : Fin m => [j.val])).flatten = List.ofFn (fun j : Fin m => j.val) := by
    simpa only [List.finRange,List.map_ofFn,Function.comp_def,id_eq] using h (List.finRange m)
  rw [he]

/-- The actual singleton input plan pays only for that one scan
and the final record assembly. -/
-- Sketch: Add the constant record assembly cost.
theorem singletonTrimInput_cost {n m : ℕ} (p : PointData n m m) (S nb : ℕ) :
    (singletonTrimInput p S nb).cost ≤ 12*m+2 := by
  have h := trimListsPlan_cost p S
  simp only [singletonTrimInput,Charged.thenDo_cost,Charged.pay_cost]
  omega

/-- Execute the verified finite trim on the actual singleton
argument and freeze its three returned primal lists. -/
def singletonTrimPlan {n m : ℕ} (p : PointData n m m) (S nb : ℕ) :
    Charged (Option (PointData n m m)) :=
  (singletonTrimInput p S nb).thenDo fun x =>
  (Charged.pay (MachineKit.Control.total LowerComplete.work x) (LowerComplete.trim x)).thenDo fun out =>
    p.loadTrimPlan out

end BlockFlow.Impl.Finite.Outer
