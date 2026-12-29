import Engine.Library.IndexReach.Basic
import Engine.RetainedFold
import Engine.PlanAllocation

/-!
# Flat reachability plan with explicit allocations

Two tables hold outgoing links. Two more hold marks and the stack
of saved pointers. Retain the caller input across both passes so
that client programs can check the resulting cut without rereading
or duplicating the input. Endpoint and enable functions in a client
instance still have to pass the compiler's operation checks.
-/

namespace Engine.Library.IndexReach.Network

variable {X : Type} (g : X → Network)

/-- Allocate the head and successor arrays, then link edges in order. -/
def buildPlan : Algorithm (fun x => (x, (g x).build)) :=
  let alloc := (Algorithm.appendRowsNat (fun x => (g x).n) (fun _ => 0)).thenDo
    (Algorithm.appendRowsNat (fun z : X × List Nat => (g z.1).m) (fun _ => 0))
  alloc.thenDo ((Algorithm.rangeFoldKeeping (fun x => (g x).link)).prepare
    (fun z : (X × List Nat) × List Nat =>
      ((g z.1.1).m, z.1.1, z.1.2, z.2)))

/-- Allocate zero marks and stack storage and prepare the first frame. -/
def seedPlan : Algorithm (fun x : X × Links =>
    ((g x.1).ticks, x, (g x.1).start x.2)) :=
  let alloc := (Algorithm.appendRowsNat (fun x : X × Links => (g x.1).n)
    (fun _ => 0)).thenDo (Algorithm.appendRowsNat
      (fun z : (X × Links) × List Nat => (g z.1.1).ticks + 1) (fun _ => 0))
  alloc.map fun z =>
    let s := (g z.1.1.1).source
    ((g z.1.1.1).ticks, z.1.1, z.1.2.set s 1, z.2.set 0 (z.1.1.2.1.getD s 0), 1)

-- Sketch: The step ignores the range index, so the fold is iteration.
private theorem range_iterate {S : Type} (f : S → S) (s : S) (n : Nat) :
    (List.range n).foldl (fun a _ => f a) s = f^[n] s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, ih, Function.iterate_succ_apply']
    rfl

/-- Complete reachability plan, returning marks alongside the input. -/
def explorePlan : Algorithm (fun x => (x, (g x).explore)) :=
  let loop := Algorithm.rangeFoldKeeping
    (fun z : X × Links => fun a _ => (g z.1).advance z.2 a)
  ((((buildPlan g).thenDo (seedPlan g)).thenDo loop).map
    (fun z => (z.1.1, z.2.1))).congr (fun x => by
      simp only [range_iterate]
      rfl)

-- Sketch: Two range loops, four allocations, setup and final projection.
theorem explorePlan_cost (x : X) :
    (explorePlan g).cost x = 5 * (g x).n + 6 * (g x).m + 16 := by
  let n := (g x).n
  let m := (g x).m
  let t := n + m
  change n + 1 + (m + 1) + (1 + (2 * m + 3 + 1)) +
    (n + 1 + (t + 1 + 1) + 1) + (2 * t + 3 + 1) + 1 = 5 * n + 6 * m + 16
  unfold t
  omega

end Engine.Library.IndexReach.Network
