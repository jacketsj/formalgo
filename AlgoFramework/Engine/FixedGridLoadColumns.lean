import Engine.TreeLayout
import Engine.DuplicateRows
import Engine.NaturalMassBatchLoad
import Engine.FixedGridPackForest

/-!
# Packed column heaps from primitive words

One public height limit, one length table and the two flattened
payloads of keys and weights suffice. The allocation is capped by
the weight count even on inconsistent input.
-/

namespace Engine.FixedGrid.Storage.LoadColumns

open NaturalMassTree

abbrev Input := Nat × List Nat × List Nat × List Nat

def args (x : Input) : TreeShape.Input := (x.1, x.2.1)

def bound (x : Input) := 4 * x.2.2.2.length + 2 * x.2.1.length

def batch (x : Input) (l : TreeShape.Layout) : BatchLoad.Input :=
  ((x.2.1, x.2.2.2), l.1, x.1, min (bound x) l.2.2)

def build (x : Input) : PackForest.Raw :=
  let l := TreeShape.layout (args x)
  ((x.2.1, x.2.2.1), (l.2.1, BatchLoad.build (batch x l)), l.1)

abbrev Keep := (List Nat × List Nat) × List Nat × List TreeShape.Shape

abbrev Rest := Nat × List Nat × Nat × List Nat × List Nat
abbrev Shapes := List TreeShape.Shape
abbrev Copies := (List Nat × List Nat) × (Shapes × Shapes) × Rest

def split (y : Copies) : BatchLoad.Input × Keep :=
  let r := y.2.2
  let x : Input := (r.1, y.1.1, r.2.2.2)
  (batch x (y.2.1.1, r.2.1, r.2.2.1), (y.1.2, r.2.2.2.1), r.2.1, y.2.1.2)

def plan : Algorithm build :=
  let layout := (TreeShape.layoutPlan.first (List Nat × List Nat)).prepare
    (fun x : Input => (args x, x.2.2))
  let group := layout.map (fun z =>
    (z.1.1.2, z.1.2.1, z.1.1.1, z.1.2.2.1, z.1.2.2.2, z.2))
  let lengths := (Algorithm.duplicateRows Nat).first (Shapes × Rest)
  let dims := ((Algorithm.duplicateRows TreeShape.Shape).first Rest).second (List Nat × List Nat)
  let copies := (group.thenDo lengths).thenDo dims
  ((copies.map split).thenDo (BatchLoad.plan.first Keep)).map
    (fun z => (z.2.1, (z.2.2.1, z.1), z.2.2.2))

def work (x : Input) :=
  x.2.1.length * (1 + (2 * x.1 + 4) + 5) + 57 * x.2.1.length + 34 +
    (4 * x.2.2.2.length + x.2.2.2.length * (2 * (x.1 + 1) + 33))

theorem cost_le (x : Input) : plan.cost x ≤ work x := by
  let l := TreeShape.layout (args x)
  change 1 + TreeShape.layoutPlan.cost (args x) + 1 +
    (Algorithm.duplicateRows Nat).cost x.2.1 +
    (Algorithm.duplicateRows TreeShape.Shape).cost (TreeShape.table (args x)) + 1 +
    BatchLoad.plan.cost (batch x l) + 1 ≤ _
  rw [TreeShape.layout_cost, Algorithm.duplicateRows_cost, Algorithm.duplicateRows_cost,
    TreeShape.table_eq, List.length_map]
  have hb := BatchLoad.cost_le (batch x l)
  change BatchLoad.plan.cost (batch x l) ≤ min (bound x) l.2.2 +
    x.2.2.2.length * (2 * (x.1 + 1) + 33) + 31 * x.2.1.length + 9 at hb
  simp only [args, work, bound] at hb ⊢
  omega

theorem solves : plan.kernel.Solves (fun x y => y = build x) work :=
  plan.correct.bound cost_le

end Engine.FixedGrid.Storage.LoadColumns
