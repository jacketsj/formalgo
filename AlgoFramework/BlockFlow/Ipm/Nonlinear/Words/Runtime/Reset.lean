import BlockFlow.Ipm.Nonlinear.Words.Runtime.Selector
import Engine.NaturalMassTreeLoad
import MachineKit.VerifiedWord

/-! # Reset the shared state for a new capped trial

The caller supplies the already computed initial column cache
numerators and the leaf-weight loading input. Allocate zero primal
rows and zero-price column records once, then load the actual top
heap using the verified natural mass-tree initializer. -/
namespace BlockFlow.Ipm.Nonlinear.Words.Runtime.Reset
open Engine Engine.FixedGrid Engine.FixedGrid.Storage Engine.NaturalMassTree
open BlockFlow.Rbcd BlockFlow.Ipm.Driver BlockFlow.Impl.Finite
open MachineKit.Control Formalgo Formalgo.Lib.IR MachineKit.Portable

abbrev Input := Nat × List Nat × LoadInput

def column (x : Input) (j : Nat) : ColumnState :=
  ((0,0),((0,0),Storage.read x.2.1 j))

def reset (x : Input) : Mutable :=
  ((List.replicate x.1 (0,0),(List.range x.2.1.length).map (column x),0),load x.2.2)

/-- The first region produces the initialized shared dynamic arrays
and retains only the actual heap-loading frame. -/
def dynamicFramePlan : Algorithm (fun x : Input =>
    (x.2.2,(List.replicate x.1 (0,0),(List.range x.2.1.length).map (column x),0))) :=
  ((Algorithm.appendRowsDefault Parts (fun x : Input => x.1)).thenDo
    (Algorithm.fillRows (fun z : Input × List Parts => z.1.2.1.length)
      (fun z j => column z.1 j))).map (fun z => (z.1.1.2.2,(z.1.2,z.2,0)))

def plan : Algorithm reset :=
  (dynamicFramePlan.thenDo (loadPlan.first Storage.Dynamic)).map Prod.swap

def work (x : Input) : Nat := x.1+3*x.2.1.length+loadWork x.2.2+7

theorem plan_cost (x : Input) : plan.cost x ≤ work x := by
  have hl := loadPlan_cost_le x.2.2
  change x.1+1+(x.2.1.length+1+(2*x.2.1.length+3))+1+loadPlan.cost x.2.2+1 ≤ _
  unfold work
  omega

instance : Growth work := by
  letI : Growth (fun x : Input => x.1) := Growth.projectedNat _
  letI : Growth (fun x : Input => x.2.1.length) := Growth.projectedLength _
  letI : Growth (fun x : Input => x.2.2.1) := Growth.projectedNat _
  letI : Growth (fun x : Input => x.2.2.2.1) := Growth.projectedNat _
  letI : Growth (fun x : Input => x.2.2.2.2.length) := Growth.projectedLength _
  unfold work loadWork
  infer_instance

-- Elaborate the two allocated tables and the charged top-heap load.
set_option maxHeartbeats 3000000 in
noncomputable def region : VerifiedRegion reset := verified_bounded(plan,work,plan_cost)

theorem word : ∃ C : Nat, (tdWordRAM wordArithmetic).SolvableWithin
    ⟨fun (x : Input) (y : Mutable) => y=reset x⟩ (fun x => C*total work x) := region.word

#machine_check word

variable {S : SaddleSystem}

/-- The reset preserves the required shape and gives an exact zero
norm, independent of every supplied column weight or heap leaf. -/
theorem buffers (x : Input) (hn : x.1=S.N) (hp : x.2.1.length=S.p) :
    Buffers S (reset x) := by
  refine ⟨by simp [reset,hn],by simp [reset,hp],?_⟩
  simp [NormValid,normSum,reset,column,absNumerator,Engine.FixedGrid.normalize,magnitude,List.map_map,Function.comp_def]

/-- Every finite observed coordinate is initialized to zero; the
separate cached column weights do not enter the coordinate view. -/
theorem read_zero (x : Input) (hn : x.1=S.N) (hp : x.2.1.length=S.p) :
    readState S (reset x) = (0,0) := by
  apply Prod.ext
  · funext c
    have hc : c.val<x.1 := by rw [hn]; exact c.isLt
    change Storage.read (List.replicate x.1 (0,0)) c.val=(0,0)
    simp [Coordinates.read,hc]
  · funext j
    have hj : j.val<x.2.1.length := by rw [hp]; exact j.isLt
    change (Storage.read ((List.range x.2.1.length).map (column x)) j.val).1=(0,0)
    change (((List.range x.2.1.length).map (column x))[j.val]?.getD default).1=(0,0)
    rw [List.getElem?_eq_getElem (by simpa using hj),List.getElem_map,List.getElem_range]
    rfl

theorem observe_zero (x : Input) (n : Nat) (hn : x.1=S.N) (hp : x.2.1.length=S.p) :
    observe S n (reset x) = (0,0) := by
  unfold observe
  rw [read_zero x hn hp]
  apply Prod.ext <;> funext i <;> simp [decoded,Engine.FixedGrid.value,raw]

end BlockFlow.Ipm.Nonlinear.Words.Runtime.Reset
