import Engine.Library.CSRMapLeading

/-! Direct end-offset scan for the leading-cell plan. The checked
compiler receives only the length list and the retained source table;
there is no dummy empty payload to allocate. The source result and
actual volume charge remain those of the generic leading-cell map. -/

namespace Engine.Library.CSRMapLeadingPhysical
open Engine Engine.Library CSRMapLeading

variable {A B : Type} [Inhabited A] [Inhabited B]
variable (g : A→B) (leading : B)

def endsPlan : Algorithm (fun x : Table A => (x,ends x)) :=
  countPlan.thenDo ((((Algorithm.scan (fun s n : Nat => (s+n,s+n))).first (Table A)).prepare
    (fun z : Table A × List Nat => ((z.2,0),z.1))).map (fun z => (z.2,z.1.1)))

def allocatePlan : Algorithm (initial (A := A) (B := B)) :=
  endsPlan.thenDo (((Algorithm.appendRowsDefault B (fun z : Env A × Nat => z.2)).prepare
    (fun z : Env A => (z, (z.2[z.2.length-1]?).getD 0))).map (fun z => (z.1.1,z.2)))

def plan : Algorithm (output g leading) :=
  ((allocatePlan.thenDo (Algorithm.rangeCallsBounded (fun z : Env A => count z.1)
    (rowStep g leading) (rowPlan g leading)
    (fun x i => 2*(size x.1 i+1)+6) (fun z => Nat.le_of_eq (rowPlan_cost g leading z)))).map
      (fun z => (z.1.1,z.1.2,z.2)))

theorem plan_cost (x : Table A) : (plan g leading).cost x ≤ work x := by
  have hs : (sizes x).length=count x := by simp [sizes]
  change ((count x+1+(2*count x+3))+(1+((sizes x).length+1)+1))+
    (1+(total x+1)+1)+(((List.range (count x)).map (fun i=>2*(size x i+1)+6+3)).sum+3)+1 ≤ _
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

end Engine.Library.CSRMapLeadingPhysical
