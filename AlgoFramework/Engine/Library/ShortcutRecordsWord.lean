import Engine.Library.ShortcutStoreWords
import Engine.PlanAllocation
import Engine.WordMetric
import Engine.MapCallsBound
import Engine.RationalScaleGrid
import MachineKit.QuoteInvariantProgram
import MachineKit.WordDispatch

/-! Emit the logical matching prefix as canonical rational
weights for the projection update. Only occupied records
are read and reduced; duplicate endpoints and zero pruned
weights retain their exact positions. -/

namespace Engine.Library.ShortcutRecordsWord

open Engine MachineKit.Control Engine.RationalWords Formalgo.Lib.IR
open ShortcutStoreWords

abbrev Counters := Nat × Nat × Nat × Nat × Nat × Nat × Nat
abbrev Input := Nat × Nat × List Record × Counters
abbrev Row := Nat × Nat × Words
abbrev Output := List Row × Counters

def record (x : Input) (i : Nat) := Coordinates.read x.2.2.1 i

def rows (x : Input) : List Record := (List.range x.2.1).map (record x)

def item (D : Nat) (r : Record) : Row := (tail r,head r,scaleGrid (1,amount r,D))

def itemPlan : Algorithm (fun z : Nat × Record => item z.1 z.2) :=
  ((scaleGridPlan.first (Nat × Nat)).prepare (fun z : Nat × Record => ((1,amount z.2,z.1),tail z.2,head z.2))).map
    (fun z => (z.2.1,z.2.2,z.1))

def collect : Algorithm (fun x : Input => ((rows x,x.1),x.2.2.2)) :=
  (Algorithm.fillRows (fun x : Input => x.2.1) record).map (fun z => ((z.2,z.1.1),z.1.2.2.2))

def output (x : Input) : Output := ((rows x).map (item x.1),x.2.2.2)

def plan : Algorithm output := collect.thenDo ((Algorithm.mapCaptured item itemPlan).first Counters)

-- Sketch: The physical record read is exact below the
-- allocated length. Thus the prefix gather observes the
-- same ordered list as the proof's logical take operation.
theorem rows_take (x : Input) (h : x.2.1 ≤ x.2.2.1.length) : rows x = x.2.2.1.take x.2.1 := by
  apply List.ext_getElem
  · simp [rows,Nat.min_eq_left h]
  · intro i hi hj
    have hi' : i < x.2.1 := by simpa [rows] using hi
    simp [rows,record,Coordinates.read,hi'.trans_le h]

-- Sketch: The bit scale of every encountered row is
-- controlled by the retained input metric, including a
-- default row if the count is malformed.
def work (x : Input) : Nat := x.2.1*(36*((inputMetric x).log2+1)+80)+12

theorem cost_le (x : Input) : plan.cost x ≤ work x := by
  let b := (inputMetric x).log2
  have hx := WordMetric.prod_iff (inputMetric x) x.1 x.2 |>.mp (WordMetric.fits_metric x)
  have hrest := WordMetric.prod_iff (inputMetric x) x.2.1 x.2.2 |>.mp hx.2
  have hrows := WordMetric.prod_iff (inputMetric x) x.2.2.1 x.2.2.2 |>.mp hrest.2
  have hlog {u : Nat} (h : u ≤ inputMetric x) : u.log2 ≤ b := by simpa [b,Nat.log2_eq_log_two] using Nat.log_mono_right (b := 2) h
  have hd := hlog ((WordMetric.nat_iff _ _).mp hx.1)
  have hitem (r : Record) (hr : r ∈ rows x) : itemPlan.cost (x.1,r) ≤ 36*(b+1)+64 := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
    have hM : amount (record x i) ≤ inputMetric x := by
      unfold record Coordinates.read
      cases he : x.2.2.1[i]? with
      | none => change 0≤_; omega
      | some r =>
        have hf := (WordMetric.list_iff _ _).mp hrows.1 |>.2 r (List.mem_of_getElem? he)
        exact (WordMetric.nat_iff _ _).mp ((WordMetric.prod_iff _ _ _).mp ((WordMetric.prod_iff _ _ _).mp hf).2).2
    have hcost := scaleGridPlan_cost (1,amount (record x i),x.1)
    have hu := hlog hM
    change 1+scaleGridPlan.cost (1,amount (record x i),x.1)+1≤_
    unfold scaleGridWork at hcost
    dsimp only at hcost
    have hz : (1:Nat).log2=0 := rfl
    omega
  have hmap := Algorithm.mapCaptured_cost_le itemPlan (rows x,x.1) (36*(b+1)+64) hitem
  change (x.2.1+1+(2*x.2.1+3)+1)+(Algorithm.mapCaptured item itemPlan).cost (rows x,x.1) ≤ _
  have hlen : (rows x).length=x.2.1 := by simp [rows]
  change (Algorithm.mapCaptured item itemPlan).cost (rows x,x.1)≤(rows x).length*(36*(b+1)+64+3)+2 at hmap
  rw [hlen] at hmap
  change _ ≤ x.2.1*(36*(b+1)+80)+12
  rw [show 36*(b+1)+64+3=36*(b+1)+67 by omega,Nat.mul_add] at hmap
  rw [Nat.mul_add]
  omega

theorem solves : plan.kernel.Solves (fun x y => y=output x) work := plan.correct.bound cost_le

end Engine.Library.ShortcutRecordsWord
