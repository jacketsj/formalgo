import Engine.Library.EulerWords.State
import Engine.Library.ForestWords.Plan

/-! Actual Euler orientation from an already prepared CSR table.
The two mutable arrays are allocated explicitly. The retained
variant returns its original immutable graph for successive
binary rounding bits. -/

namespace Engine.Library.EulerWords
open Engine MachineKit.Control

def startPlan : Algorithm (fun x : Input => (x,start x)) :=
  ((Algorithm.appendRowsNat ForestWords.vertices (fun _ => 0)).thenDo
    (Algorithm.appendRowsNat (fun z : Input × List ℕ => ForestWords.edges z.1) (fun _ => 0))).map
      (fun z => (z.1.1,(0,0,z.1.2,z.2)))

-- Sketch: Two actual initialized tables and a constant frame.
theorem startPlan_cost (x : Input) : startPlan.cost x=ForestWords.vertices x+ForestWords.edges x+3 := by
  change (ForestWords.vertices x+1)+(ForestWords.edges x+1)+1=_
  omega

def tickPlan : Algorithm (fun z : (ℕ × Input) × State × ℕ => advance z.1.2 z.2.1) :=
  Algorithm.act (fun z : (ℕ × Input) × State × ℕ => advance z.1.2 z.2.1)

private theorem fold_iterate {A : Type} (f : A → A) (n : ℕ) (a : A) :
    (List.range n).foldl (fun s _ => f s) a=f^[n] a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,Function.iterate_succ_apply',ih]

def iterationPlan : Algorithm (fun z : Input × State =>
    (z.1,(advance z.1)^[ticks z.1] z.2)) :=
  (((Algorithm.rangeCalls Prod.fst (fun p s _ => advance p.2 s) tickPlan).prepare
    (fun z : Input × State => ((ticks z.1,z.1),z.2))).map (fun q => (q.1.2,q.2))).congr
      (fun z => by congr 1; exact fold_iterate (advance z.1) (ticks z.1) z.2)

-- Sketch: One local incidence/root action and three loop control
-- events per public deterministic tick.
theorem iterationPlan_cost (z : Input × State) :
    iterationPlan.cost z≤4*ticks z.1+5 := by
  have h := Algorithm.rangeCalls_cost_le Prod.fst (fun p s _ => advance p.2 s)
    tickPlan (fun _ _ => 1) (fun _ => by rfl) ((ticks z.1,z.1),z.2)
  simp only [List.map_const',List.sum_replicate,List.length_range,nsmul_eq_mul,Nat.cast_id] at h
  change (Algorithm.rangeCalls Prod.fst (fun p s _ => advance p.2 s) tickPlan).cost
    ((ticks z.1,z.1),z.2)≤ticks z.1*4+3 at h
  change 1+(Algorithm.rangeCalls Prod.fst (fun p s _ => advance p.2 s) tickPlan).cost
    ((ticks z.1,z.1),z.2)+1≤_
  omega

/-- The original graph stays retained, alongside the mark array. -/
def plan : Algorithm (fun x : Input => (x,output x)) :=
  (startPlan.thenDo iterationPlan).map (fun z => (z.1,marks z.2))

def work (x : Input) := 5*ForestWords.vertices x+9*ForestWords.edges x+9

-- Sketch: Charge both array allocations and all public ticks
-- regardless of the actual enabled-edge pattern.
theorem plan_cost (x : Input) : plan.cost x≤work x := by
  have h := iterationPlan_cost (x,start x)
  change startPlan.cost x+iterationPlan.cost (x,start x)+1≤_
  rw [startPlan_cost]
  change iterationPlan.cost (x,start x)≤4*(ForestWords.vertices x+2*ForestWords.edges x)+5 at h
  unfold work
  omega

theorem solves : plan.kernel.Solves (fun x y => y=(x,output x)) work := plan.correct.bound plan_cost

instance : Growth work := by unfold work ForestWords.vertices ForestWords.edges; infer_instance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
build_word compiled from solves

end Engine.Library.EulerWords
