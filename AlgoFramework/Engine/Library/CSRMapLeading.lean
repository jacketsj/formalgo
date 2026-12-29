import Engine.SegmentPacking
import Engine.Coordinates
import Engine.RetainedFold
import Engine.CallRange
import Engine.PlanAllocation

/-! Transform every represented CSR cell and prepend one new entry to
each row. A clamped length pass computes the actual output offsets.
A single retained nested traversal fills the exactly sized output
payload. The original CSR moves through the region unchanged. -/

namespace Engine.Library.CSRMapLeading
open Engine

abbrev Table (A : Type) := List Nat × List A

variable {A B : Type} [Inhabited A] [Inhabited B]
variable (g : A→B) (leading : B)

def count (x : Table A) : Nat := x.1.length

def size (x : Table A) (i : Nat) : Nat :=
  min (Segments.size x i) (x.2.length-Segments.start x i)

def sizes (x : Table A) : List Nat := (List.range (count x)).map (fun i => size x i+1)

def ends (x : Table A) : List Nat := Segments.prefixEnds 0 (sizes x)

def total (x : Table A) : Nat := ((ends x)[(ends x).length-1]?).getD 0

def countPlan : Algorithm (fun x : Table A => (x,sizes x)) :=
  Algorithm.fillRows count (fun x i => size x i+1)

def endsPlan : Algorithm (fun x : Table A => (x,ends x)) :=
  countPlan.thenDo ((((Segments.packPlan Nat).first (Table A)).prepare
    (fun z : Table A × List Nat => ((z.2,[]),z.1))).map (fun z => (z.2,z.1.1)))

abbrev Env (A : Type) := Table A × List Nat

def outStart (x : Env A) (i : Nat) : Nat :=
  if i=0 then 0 else Coordinates.read x.2 (i-1)

def cell (x : Table A) (i j : Nat) : B :=
  if j=0 then leading else g (Coordinates.read x.2 (Segments.start x i+j-1))

def emit (z : Env A × Nat) (a : List B) (j : Nat) : List B :=
  a.set (outStart z.1 z.2+j) (cell g leading z.1.1 z.2 j)

def rowStep (x : Env A) (a : List B) (i : Nat) : List B :=
  (List.range (size x.1 i+1)).foldl (emit g leading (x,i)) a

def rowPlan : Algorithm (fun z : Env A × List B × Nat => rowStep g leading z.1 z.2.1 z.2.2) :=
  ((Algorithm.rangeFoldKeeping (emit g leading)).prepare
    (fun z : Env A × List B × Nat => (size z.1.1 z.2.2+1,(z.1,z.2.2),z.2.1))).map Prod.snd

omit [Inhabited B] in
theorem rowPlan_cost (z : Env A × List B × Nat) :
    (rowPlan g leading).cost z = 2*(size z.1.1 z.2.2+1)+6 := by
  change 1+(2*(size z.1.1 z.2.2+1)+3+1)+1 = _
  omega

def initial (x : Table A) : Env A × List B :=
  ((x,ends x),List.replicate (total x) default)

def allocatePlan : Algorithm (initial (A := A) (B := B)) :=
  endsPlan.thenDo (Algorithm.appendRowsDefault B (fun z : Env A =>
    (z.2[z.2.length-1]?).getD 0))

def filled (x : Table A) : List B :=
  (List.range (count x)).foldl (rowStep g leading (x,ends x)) (initial (B := B) x).2

def output (x : Table A) : Table A × Table B := (x,ends x,filled g leading x)

def plan : Algorithm (output g leading) :=
  ((allocatePlan.thenDo (Algorithm.rangeCallsBounded (fun z : Env A => count z.1)
    (rowStep g leading) (rowPlan g leading)
    (fun x i => 2*(size x.1 i+1)+6) (fun z => Nat.le_of_eq (rowPlan_cost g leading z)))).map
      (fun z => (z.1.1,z.1.2,z.2)))

def volume (x : Table A) : Nat := ((List.range (count x)).map (size x)).sum

theorem volume_le (x : Table A) : volume x≤count x*x.2.length := by
  have aux (is : List Nat) : (is.map (size x)).sum≤is.length*x.2.length := by
    induction is with
    | nil => simp
    | cons i is ih =>
      have h : size x i≤x.2.length := Nat.le_trans (min_le_right _ _) (Nat.sub_le _ _)
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
      omega
  unfold volume
  simpa using aux (List.range (count x))

def work (x : Table A) : Nat := total x+2*volume x+15*count x+20

theorem plan_cost (x : Table A) : (plan g leading).cost x ≤ work x := by
  have hs : (sizes x).length=count x := by simp [sizes]
  have he : (ends x).length=count x := by
    unfold ends Segments.prefixEnds
    -- The scan's output has one entry per input count.
    rw [Kernel.scanResult_length,hs]
  change ((count x+1+(2*count x+3))+(1+(Segments.packPlan Nat).cost (sizes x,[])+1))+
    (total x+1)+(((List.range (count x)).map (fun i=>2*(size x i+1)+6+3)).sum+3)+1 ≤ _
  rw [Segments.packPlan_cost]
  change (sizes x).length=count x at hs
  rw [hs]
  have h (is : List Nat) : ((is.map fun i=>2*(size x i+1)+6+3).sum) =
      2*(is.map (size x)).sum+11*is.length := by
    induction is with
    | nil => rfl
    | cons i is ih => simp only [List.map_cons,List.sum_cons,List.length_cons,ih]; omega
  rw [h,List.length_range]
  unfold work volume
  omega

theorem solves : (plan g leading).kernel.Solves (fun x y => y=output g leading x) work :=
  (plan g leading).correct.bound (plan_cost g leading)

end Engine.Library.CSRMapLeading
