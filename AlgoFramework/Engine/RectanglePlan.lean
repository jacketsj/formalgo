import Engine.RectangleFill
import Engine.Tabulate
import Engine.DeferredWrite

/-! Allocate a rectangular result once, then fill it using an arbitrary
certified cell operation. A constant-cost operation specializes to a
linear bound in the number of cells and rows. -/
namespace Engine.Algorithm

variable {X A : Type}

private def writeCell (cols : X → Nat) (entry : X → Nat → Nat → A)
    (inner : Algorithm (fun z : X × Nat × Nat => entry z.1 z.2.1 z.2.2)) :
    Algorithm (fun z : (X × Nat) × List A × Nat =>
      z.2.1.set (z.1.2 * cols z.1.1 + z.2.2) (entry z.1.1 z.1.2 z.2.2)) :=
  ((inner.first (List A × Nat)).prepare (fun z : (X × Nat) × List A × Nat =>
    ((z.1.1, z.1.2, z.2.2), z.2.1, z.1.2 * cols z.1.1 + z.2.2))).map
      (fun y => y.2.1.set y.2.2 y.1)

private def writeRow (cols : X → Nat) (entry : X → Nat → Nat → A)
    (inner : Algorithm (fun z : X × Nat × Nat => entry z.1 z.2.1 z.2.2)) :
    Algorithm (fun z : X × List A × Nat => (List.range (cols z.1)).foldl
      (fun xs j => xs.set (z.2.2 * cols z.1 + j) (entry z.1 z.2.2 j)) z.2.1) := by
  let step := fun (p : X × Nat) (ys : List A) j =>
    ys.set (p.2 * cols p.1 + j) (entry p.1 p.2 j)
  let row := rangeCallsBounded (fun p => cols p.1) step (writeCell cols entry inner)
    (fun p j => inner.cost (p.1, p.2, j) + 2) (by
      intro z
      change 1 + inner.cost (z.1.1, z.1.2, z.2.2) + 1 ≤ inner.cost (z.1.1, z.1.2, z.2.2) + 2
      omega)
  exact (row.prepare (fun z : X × List A × Nat => ((z.1, z.2.2), z.2.1))).map Prod.snd

/-- The price of a cell computation can depend on both coordinates. -/
def rectangle [Inhabited A] (rows cols : X → Nat) (entry : X → Nat → Nat → A)
    (inner : Algorithm (fun z : X × Nat × Nat => entry z.1 z.2.1 z.2.2)) :
    Algorithm (fun x => Rectangle.tabulate (rows x) (cols x) (entry x)) := by
  let rowFee := fun x i => ((List.range (cols x)).map fun j => inner.cost (x,i,j) + 5).sum + 5
  let step := fun x (ys : List A) i => (List.range (cols x)).foldl
    (fun xs j => xs.set (i * cols x + j) (entry x i j)) ys
  let write := rangeCallsBounded rows step (writeRow cols entry inner) rowFee (by
    intro z
    change 1 + (((List.range (cols z.1)).map
      fun j => inner.cost (z.1,z.2.2,j) + 5).sum + 3) + 1 ≤ _
    dsimp only [rowFee]
    omega)
  let alloc := appendRowsDefault A (fun x => rows x * cols x)
  let plan : Algorithm (fun x => Rectangle.tabulate (rows x) (cols x) (entry x)) :=
    ((alloc.thenDo write).map Prod.snd).congr (fun x => by
      change (List.range (rows x)).foldl (step x)
        (List.replicate (rows x * cols x) default) = _
      unfold step
      rw [Rectangle.fill_eq _ _ _ _ (by simp)]
      simp)
  exact plan.bound (fun x => ((List.range (rows x)).map fun i => rowFee x i + 3).sum +
    rows x * cols x + 5) (by
      intro x
      change rows x * cols x + 1 +
        (((List.range (rows x)).map fun i => rowFee x i + 3).sum + 3) + 1 ≤ _
      omega)

/-- Constant work per cell. No coordinate division or materialized index
list is required, including when a dimension is zero. -/
def rectangleAction [Inhabited A] (rows cols : X → Nat) (entry : X → Nat → Nat → A) :
    Algorithm (fun x => Rectangle.tabulate (rows x) (cols x) (entry x)) :=
  (rectangle rows cols entry (act (fun z : X × Nat × Nat => entry z.1 z.2.1 z.2.2))).bound
    (fun x => 7 * (rows x * cols x) + 8 * rows x + 5) (by
      intro x
      change ((List.range (rows x)).map fun _ =>
        ((List.range (cols x)).map fun _ => (6 : Nat)).sum + 5 + 3).sum + rows x * cols x + 5 ≤ _
      simp only [List.map_const', List.sum_replicate_nat, List.length_range]
      simp only [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm _ 6]
      rw [Nat.mul_assoc 6, Nat.mul_assoc 7]
      omega)

end Engine.Algorithm

namespace Engine.Algorithm

variable {X A : Type}

/-- Fill a supplied vector with the rectangular table, retaining the original input. -/
def fillRectangle (rows cols : X → Nat) (entry : X → Nat → Nat → A)
    (inner : Algorithm (fun z : X × Nat × Nat => entry z.1 z.2.1 z.2.2)) :
    Algorithm (fun z : X × List A => (z.1, (List.range (rows z.1)).foldl
      (fun ys i => (List.range (cols z.1)).foldl
        (fun xs j => xs.set (i * cols z.1 + j) (entry z.1 i j)) ys) z.2)) := by
  let rowFee := fun x i => ((List.range (cols x)).map fun j => inner.cost (x,i,j) + 5).sum + 5
  let step := fun x (ys : List A) i => (List.range (cols x)).foldl
    (fun xs j => xs.set (i * cols x + j) (entry x i j)) ys
  exact rangeCallsBounded rows step (writeRow cols entry inner) rowFee (by
    intro z
    change 1 + (((List.range (cols z.1)).map
      fun j => inner.cost (z.1,z.2.2,j) + 5).sum + 3) + 1 ≤ _
    dsimp only [rowFee]
    omega)

/-- Allocate a rectangular table alongside the input retained during its computation. -/
def appendRectangle [Inhabited A] (rows cols : X → Nat) (entry : X → Nat → Nat → A)
    (inner : Algorithm (fun z : X × Nat × Nat => entry z.1 z.2.1 z.2.2)) :
    Algorithm (fun x => (x, Rectangle.tabulate (rows x) (cols x) (entry x))) := by
  let alloc := appendRowsDefault A (fun x => rows x * cols x)
  let plan : Algorithm (fun x => (x, Rectangle.tabulate (rows x) (cols x) (entry x))) :=
    (alloc.thenDo (fillRectangle rows cols entry inner)).congr (fun x => by
    refine Prod.ext rfl ?_
    change (List.range (rows x)).foldl
      (fun ys i => (List.range (cols x)).foldl
        (fun xs j => xs.set (i * cols x + j) (entry x i j)) ys)
      (List.replicate (rows x * cols x) default) = Rectangle.tabulate (rows x) (cols x) (entry x)
    rw [Rectangle.fill_eq _ _ _ _ (by simp)]
    simp)
  exact plan.bound (fun x => ((List.range (rows x)).map fun i =>
    ((List.range (cols x)).map fun j => inner.cost (x,i,j) + 5).sum + 5 + 3).sum +
    rows x * cols x + 4) (by
      intro x
      change rows x * cols x + 1 +
        (((List.range (rows x)).map fun i =>
          ((List.range (cols x)).map fun j => inner.cost (x,i,j) + 5).sum + 5 + 3).sum + 3) ≤ _
      omega)

end Engine.Algorithm

namespace Engine.Rectangle

/-- Fit a rectangular result into an existing fixed-length vector using zero for missing entries. -/
def replace (old : List Nat) (m n : Nat) (f : Nat → Nat → Nat) : List Nat :=
  let scratch := (List.range m).foldl
    (fun xs i => (List.range n).foldl (fun zs j => zs.set (i * n + j) (f i j)) xs)
    (List.replicate old.length 0)
  (List.range old.length).map fun i => (scratch[i]?).getD 0

@[simp] theorem length_replace (old : List Nat) (m n : Nat) (f : Nat → Nat → Nat) :
    (replace old m n f).length = old.length := by simp [replace]

/-- On a valid shape all writes fit and every destination is initialized. -/
theorem replace_eq {old : List Nat} {m n : Nat} (f : Nat → Nat → Nat)
    (h : old.length = m * n) : replace old m n f = tabulate m n f := by
  unfold replace
  rw [h, fill_eq _ _ _ _ (by simp)]
  rw [show (List.replicate (m * n) (0 : Nat)).drop (m * n) = [] by simp, List.append_nil]
  exact Focus.copy_eq (length_tabulate _ _ _)

end Engine.Rectangle

namespace Engine.Focus

variable {S T : Type}

/-- Compute a rectangular table from the original state before the remaining updates
and finally overwrite the destination with its original layout. -/
def deferredRectangle (src : Focus S (List Nat)) (dst : Focus T (List Nat))
    (rows cols : S → Nat) (entry : S → Nat → Nat → Nat)
    (inner : Algorithm (fun z : S × Nat × Nat => entry z.1 z.2.1 z.2.2))
    {rest : S → T} (others : Algorithm rest) (saved : ∀ s, dst.get (rest s) = src.get s) :
    Algorithm (fun s => dst.put (rest s)
      (Rectangle.replace (src.get s) (rows s) (cols s) (entry s))) := by
  let fill := Algorithm.fillRectangle rows cols entry inner
  let body := (fill.thenDo (others.first (List Nat))).thenDo dst.overwrite
  let run := Algorithm.withScratch (fun s => (src.get s).length) (fun _ => 0) body
  refine run.congr ?_
  intro s
  let ys := (List.range (rows s)).foldl
    (fun xs i => (List.range (cols s)).foldl
      (fun zs j => zs.set (i * cols s + j) (entry s i j)) xs)
    (List.replicate (src.get s).length 0)
  change dst.put (rest s) ((List.range (dst.get (rest s)).length).map fun i => (ys[i]?).getD 0) = _
  rw [saved s]
  rfl

/-- Rebuild one rectangular destination from the unmodified original state. -/
def rebuildRectangle (dst : Focus S (List Nat))
    (rows cols : S → Nat) (entry : S → Nat → Nat → Nat)
    (inner : Algorithm (fun z : S × Nat × Nat => entry z.1 z.2.1 z.2.2)) :
    Algorithm (fun s => dst.put s (Rectangle.replace (dst.get s) (rows s) (cols s) (entry s))) :=
  deferredRectangle dst dst rows cols entry inner (Algorithm.act id) (fun _ => rfl)

end Engine.Focus
