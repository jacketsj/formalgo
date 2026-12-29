import BlockFlow.MaxFlow.Check.Scan
import Engine.Library.Compression.Plan

/-!
# A sparse normalization plan on the public edge table

The two terminals precede the tail block and head block. Sort only
these indices, retaining isolated terminals and both endpoints even
for zero-capacity edges. Then replace each zero-capacity edge by a
unit loop in the compact graph, preserving every edge position.
-/

namespace BlockFlow.MaxFlow.Pack

open Check Engine Engine.Library

def count (g : Graph) := g.2.2.2.length
def len (g : Graph) := 2 * count g + 2
def bound (g : Graph) := g.1

def edge (g : Graph) (i : Nat) := g.2.2.2.getD i (0, 0, 0)

/-- A virtual label array of length 2m+2. -/
def key (g : Graph) (i : Nat) :=
  if i = 0 then g.2.1
  else if i = 1 then g.2.2.1
  else if i < count g + 2 then (edge g (i - 2)).1
  else (edge g (i - (count g + 2))).2.1

def table := Compression.compress len bound key

/-- Graph and ranking data while assembling the result. -/
abbrev Source := Graph × Compression.Table

def rewriteEdge (x : Source) (i : Nat) : Edge :=
  let v := x.2.2.getD (2 + i) 0
  let u := x.2.2.getD (count x.1 + 2 + i) 0
  let c := (edge x.1 i).2.2
  (v, if c = 0 then v else u, max 1 c)

/-- Compact graph followed by the inverse dictionary, padded to 2m+2. -/
abbrev Output := Graph × List Nat

def pack (g : Graph) : Output :=
  let t := table g
  ((t.1.1, t.2.getD 0 0, t.2.getD 1 0, (List.range (count g)).map (rewriteEdge (g,t))),
    t.1.2)

def assemble : Algorithm (fun x : Source =>
    ((x.2.1.1, x.2.2.getD 0 0, x.2.2.getD 1 0,
      (List.range (count x.1)).map (rewriteEdge x)), x.2.1.2)) :=
  (Algorithm.fillRows (fun x : Source => count x.1) rewriteEdge).map fun z =>
    ((z.1.2.1.1, z.1.2.2.getD 0 0, z.1.2.2.getD 1 0, z.2), z.1.2.1.2)

def plan : Algorithm pack :=
  (Compression.plan len bound key).thenDo assemble

def work (g : Graph) := Compression.work len bound g + (3 * count g + 5)

-- Sketch: One allocation and one indexed pass over the original edges.
theorem plan_cost (g : Graph) : plan.cost g = work g := by
  change (Compression.plan len bound key).cost g + (count g + 1 + (2 * count g + 3) + 1) = _
  rw [Compression.plan_cost, work]
  omega

end BlockFlow.MaxFlow.Pack
