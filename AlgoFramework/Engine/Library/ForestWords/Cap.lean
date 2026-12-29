import Engine.FixedGridInteger
import Engine.IterationPlan
import MachineKit.FunctionPlans
import MachineKit.WordDispatch

/-! Actual safe routing cap from the stored demand and flow
numerator arrays. A single scalar scan sums the raw nonnegative
parts (an upper bound on each absolute signed value), and the
final fixed arithmetic supplies the two-incidence residual
mass allowance. -/

namespace Engine.Library.ForestWords.Cap
open Engine Engine.FixedGrid MachineKit.Control

abbrev Input := List Parts × List Parts

def magSum (xs : List Parts) := (xs.map FixedGrid.magnitude).sum

def output (x : Input) := 2*(magSum x.2+2*magSum x.1)

def addMagnitude (a : ℕ) (p : Parts) := a+FixedGrid.magnitude p

private theorem fold_eq (xs : List Parts) (a : ℕ) :
    xs.foldl addMagnitude a=a+magSum xs := by
  induction xs generalizing a with
  | nil => simp [magSum]
  | cons p ps ih => simp [addMagnitude,magSum,ih,Nat.add_assoc]

/-- Exact mass sum of one actual input array, retaining it
for the downstream repair. -/
def sumPlan : Algorithm (fun xs : List Parts => (xs,magSum xs)) :=
  let f := Algorithm.rangeCalls (fun xs : List Parts => xs.length)
    (fun xs a i => addMagnitude a (Coordinates.read xs i))
    (Algorithm.act (fun z : List Parts × ℕ × ℕ => addMagnitude z.2.1 (Coordinates.read z.1 z.2.2)))
  (f.prepare (fun xs : List Parts => (xs,0))).congr (fun xs => by
    congr 1
    have he : (List.range xs.length).map (Coordinates.read xs)=xs := by
      apply List.ext_getElem
      · simp
      · intro i hi hj
        simp [Coordinates.read,List.getElem?_eq_getElem hj]
    have hf := fold_eq xs 0
    simp only [Nat.zero_add] at hf
    rw [←hf]
    conv => rhs; rw [←he,List.foldl_map])

-- Sketch: One constant local summand and three loop-control
-- events per actual signed input cell.
theorem sumPlan_cost (xs : List Parts) : sumPlan.cost xs≤4*xs.length+4 := by
  let step := fun xs : List Parts => fun a i => addMagnitude a (Coordinates.read xs i)
  let inner : Algorithm (fun z : List Parts × ℕ × ℕ => step z.1 z.2.1 z.2.2) :=
    Algorithm.act (fun z : List Parts × ℕ × ℕ => step z.1 z.2.1 z.2.2)
  have h := Algorithm.rangeCalls_cost_le List.length step inner (fun _ _ => 1) (fun _ => by rfl) (xs,0)
  simp only [List.map_const',List.sum_replicate,List.length_range,nsmul_eq_mul,Nat.cast_id] at h
  change (Algorithm.rangeCalls List.length step inner).cost (xs,0)≤xs.length*4+3 at h
  change 1+(Algorithm.rangeCalls List.length step inner).cost (xs,0)≤_
  omega

/-- Sum both actual arrays, retaining the original arrays and
the resulting safe cap for the next physical repair. -/
def plan : Algorithm (fun x : Input => (x,output x)) :=
  ((sumPlan.first (List Parts)).thenDo (sumPlan.second (List Parts × ℕ))).map
    (fun z => ((z.1.1,z.2.1),2*(z.2.2+2*z.1.2)))

-- Sketch: Both actual scalar scans and the final constant
-- multiplication/addition frame are completely charged.
theorem plan_cost (x : Input) : plan.cost x≤4*x.1.length+4*x.2.length+9 := by
  change sumPlan.cost x.1+sumPlan.cost x.2+1≤_
  have h₁ := sumPlan_cost x.1
  have h₂ := sumPlan_cost x.2
  omega

theorem solves : plan.kernel.Solves (fun x y => y=(x,output x))
    (fun x => 4*x.1.length+4*x.2.length+9) := plan.correct.bound plan_cost

build_word compiled from solves

end Engine.Library.ForestWords.Cap
