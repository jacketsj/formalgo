import BlockFlow.Ipm.Nonlinear.CostTable.Rank
import Engine.MethodFoldWork
import BlockFlow.Spec.EvalGather

/-! # Measured all-block value and gradient service

Each block receives its own materialized local input vector and
returns one value and a gradient of precisely that local length.
The value is added once. Its gradient is scattered into the
shared global array by the stored disjoint membership indices.
There is one global initialization and no global gradient read
or initialization within a block invocation. -/
namespace BlockFlow.Ipm.Nonlinear.CostTable
open Engine Engine.Library BlockFlow.Spec BlockFlow.Gen.BinaryRounding

variable {J K : Nat} {V : Type}

abbrev LocalResult (L : Layout J K) (B : Fin K) (V : Type) := V×Vector V (width L B)
abbrev LocalCall (L : Layout J K) (B : Fin K) (V : Type) :=
  (Fin (width L B)→V)→Method (OpRet V) (Charged (LocalResult L B V))
abbrev Calls (L : Layout J K) (V : Type) := ∀ B,LocalCall L B V
abbrev Acc (V : Type) (J : Nat) := V×Vector V J

/-- Gather exactly the selected input coordinates once. -/
def inputPlan (L : Layout J K) (B : Fin K) (x : Fin J→V) (zero : V) : Charged (Vector V (width L B)) :=
  vectorPlan (fun l=>Charged.pay 2 (x (slot L B l))) zero

theorem inputPlan_read (L : Layout J K) (B : Fin K) (x : Fin J→V) (zero : V) :
    vectorFn (inputPlan L B x zero).value=fun l=>x (slot L B l) := by
  rw [inputPlan,vectorPlan_value]
  funext l
  simp [vectorFn]

theorem inputPlan_cost (L : Layout J K) (B : Fin K) (x : Fin J→V) (zero : V) :
    (inputPlan L B x zero).cost≤5*width L B := by
  unfold inputPlan
  have h := vectorPlan_cost_le (fun l=>Charged.pay 2 (x (slot L B l))) zero (fee:=2) (fun _=>le_rfl)
  omega

/-- Scatter a supplied local gradient with one indexed lookup,
read and write per position. The old global array is updated in
place in the indexed storage model. -/
def scatterFold (L : Layout J K) (B : Fin K) (g : Vector V (width L B)) :
    List (Fin (width L B))→Vector V J→Charged (Vector V J)
  | [],acc => Charged.free acc
  | l::ls,acc => (scatterFold L B g ls acc).thenDo fun a=>
      Charged.pay 4 (a.set (slot L B l).val (vectorFn g l))

def scatterPlan (L : Layout J K) (B : Fin K) (g : Vector V (width L B)) (acc : Vector V J) : Charged (Vector V J) :=
  (Charged.pay (width L B) (List.finRange (width L B))).thenDo (fun ls=>scatterFold L B g ls acc)

theorem scatterFold_cost (L : Layout J K) (B : Fin K) (g : Vector V (width L B))
    (ls : List (Fin (width L B))) (acc : Vector V J) : (scatterFold L B g ls acc).cost=4*ls.length := by
  induction ls with
  | nil => rfl
  | cons l ls ih => simp [scatterFold,ih,Nat.mul_succ]

theorem scatterPlan_cost (L : Layout J K) (B : Fin K) (g : Vector V (width L B)) (acc : Vector V J) :
    (scatterPlan L B g acc).cost=5*width L B := by
  simp [scatterPlan,scatterFold_cost]
  omega

-- Sketch: The selected cell is written by its unique local slot.
-- Earlier slots are disjoint, so they do not overwrite it.
theorem scatterFold_at {L : Layout J K} (B : Fin K) (hi : Function.Injective (slot L B))
    (g : Vector V (width L B)) (ls : List (Fin (width L B))) (acc : Vector V J)
    (l : Fin (width L B)) (hl : l∈ls) : vectorFn (scatterFold L B g ls acc).value (slot L B l)=vectorFn g l := by
  induction ls with
  | nil => simp at hl
  | cons j js ih =>
    change ((scatterFold L B g js acc).value.set (slot L B j).val (vectorFn g j))[(slot L B l).val]=vectorFn g l
    by_cases he : j=l
    · subst j
      exact Vector.getElem_set_self _
    · have hne : (slot L B j).val≠(slot L B l).val := fun h=>he (hi (Fin.ext h))
      rw [Vector.getElem_set_ne _ _ hne]
      exact ih ((List.mem_cons.mp hl).resolve_left (Ne.symm he))

-- Sketch: All writes concern one row, and hence leave an index
-- belonging to a different block untouched.
theorem scatterFold_away {L : Layout J K} (B : Fin K) (g : Vector V (width L B))
    (ls : List (Fin (width L B))) (acc : Vector V J) (j : Fin J) (hj : ∀ l∈ls,slot L B l≠j) :
    vectorFn (scatterFold L B g ls acc).value j=vectorFn acc j := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    change ((scatterFold L B g ls acc).value.set (slot L B l).val (vectorFn g l))[j.val]=vectorFn acc j
    have hn : (slot L B l).val≠j.val := fun h=>hj l List.mem_cons_self (Fin.ext h)
    rw [Vector.getElem_set_ne _ _ hn]
    exact ih fun i hi=>hj i (List.mem_cons_of_mem _ hi)

theorem scatterPlan_at {L : Layout J K} {key : Fin J→Fin K} (h : Valid L key) (B : Fin K)
    (g : Vector V (width L B)) (acc : Vector V J) (l : Fin (width L B)) :
    vectorFn (scatterPlan L B g acc).value (slot L B l)=vectorFn g l :=
  scatterFold_at B (h.injective B) g _ acc l (List.mem_finRange l)

theorem scatterPlan_away {L : Layout J K} {key : Fin J→Fin K} (h : Valid L key) (B : Fin K)
    (g : Vector V (width L B)) (acc : Vector V J) (j : Fin J) (hj : key j≠B) :
    vectorFn (scatterPlan L B g acc).value j=vectorFn acc j :=
  scatterFold_away B g _ acc j (fun l _ he=>hj (he ▸ h.belongs B l))

/-- One actual local oracle invocation. All work outside the
oracle is attached to the indexed input and scatter plans. -/
def stepM (L : Layout J K) (calls : Calls L V) (x : Fin J→V) (zero : V)
    (acc : Acc V J) (B : Fin K) : Method (OpRet V) (Charged (Acc V J)) := do
  let input := inputPlan L B x zero
  let reply ← calls B (vectorFn input.value)
  let total : V ← Method.ask (R:=OpRet V) (.add acc.1 reply.value.1)
  let out := scatterPlan L B reply.value.2 acc.2
  pure ⟨(total,out.value),input.cost+reply.cost+out.cost+2⟩

/-- One zero seed, then one visit per materialized cost block. -/
def fullCountedM (L : Layout J K) (calls : Calls L V) (x : Fin J→V) :
    Method (OpRet V) (Charged (V×(Fin J→V))) := do
  let zero : V ← Method.ask (R:=OpRet V) (.const 0)
  let out ← Method.foldWork (stepM L calls x zero) (List.finRange K)
    (Charged.pay (J+K+1) (zero,Vector.replicate J zero))
  pure ⟨(out.value.1,vectorFn out.value.2),out.cost+1⟩

/-- Erase the work observation to expose the ordinary scalar
provider consumed by the IPM exit and stage arithmetic. -/
def fullM (L : Layout J K) (calls : Calls L V) (x : Fin J→V) : Method (OpRet V) (V×(Fin J→V)) :=
  Charged.value <$> fullCountedM L calls x

end BlockFlow.Ipm.Nonlinear.CostTable
