import Mathlib.Algebra.Ring.Nat
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Engine.PlanAllocation
import Engine.CallRange

/-!
# Emitting variable-length rows into a shared allocation

An indexed algorithm computes each row once. Copy its cells at the
running cursor and release the temporary row before the next call.
Only the representation theorem needs an exact output size.
-/

namespace Engine.EmitRows

variable {A P : Type} [Inhabited A]

abbrev Buffer (A : Type) := List A × Nat

def put (row : List A) (s : Buffer A) (i : Nat) : Buffer A :=
  (s.1.set s.2 (row.getD i default), s.2 + 1)

def copy (row : List A) (s : Buffer A) : Buffer A :=
  (List.range row.length).foldl (put row) s

def copyPlan (A : Type) [Inhabited A] :
    Algorithm (fun z : List A × Buffer A => copy z.1 z.2) :=
  (Algorithm.rangeCallsBounded List.length put
    (Algorithm.act (fun z : List A × Buffer A × Nat => put z.1 z.2.1 z.2.2))
    (fun _ _ => 1) (fun _ => le_rfl)).map Prod.snd

-- Sketch: One guard, two counter actions and the write per cell.
theorem copy_cost (z : List A × Buffer A) :
    (copyPlan A).cost z = z.1.length * 4 + 4 := by
  change ((List.range z.1.length).map (fun _ => (1 + 3 : Nat))).sum + 3 + 1 = _
  rw [List.map_const', List.sum_replicate, List.length_range, nsmul_eq_mul]
  rfl

-- Sketch: At step k the written part is the prefix of length k.
theorem copy_eq (row pre : List A) (n : Nat) (h : row.length ≤ n) :
    copy row (pre ++ List.replicate n default, pre.length) =
      (pre ++ row ++ List.replicate (n - row.length) default, (pre ++ row).length) := by
  have aux (k : Nat) (hk : k ≤ row.length) :
      (List.range k).foldl (put row) (pre ++ List.replicate n default, pre.length) =
        (pre ++ row.take k ++ List.replicate (n - k) default, (pre ++ row.take k).length) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, ih (by omega)]
      have hs : n - k = (n - (k+1)) + 1 := by omega
      have ht : k < row.length := hk
      simp only [List.foldl_cons, List.foldl_nil, put, List.set_append_right _ _ le_rfl,
        Nat.sub_self, hs, List.replicate_succ, List.set_cons_zero, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem ht, Option.getD_some, List.take_succ_eq_append_getElem ht]
      simp only [List.append_assoc, List.singleton_append, List.length_append,
        List.length_cons, List.length_nil, Nat.add_assoc]
  simpa [copy] using aux row.length le_rfl

variable (length size : P → Nat) (row : P → Nat → List A)

def emit (p : P) (s : Buffer A) (i : Nat) := copy (row p i) s

def build (p : P) :=
  ((List.range (length p)).foldl (emit row p) (List.replicate (size p) default, 0)).1

-- Sketch: Consume exactly enough cells for each row in order.
theorem build_eq (p : P) (h : size p = ((List.range (length p)).flatMap (row p)).length) :
    build length size row p = (List.range (length p)).flatMap (row p) := by
  have aux (is : List Nat) (pre : List A) :
      (is.foldl (emit row p)
        (pre ++ List.replicate (is.flatMap (row p)).length default, pre.length)).1 =
      pre ++ is.flatMap (row p) := by
    induction is generalizing pre with
    | nil => simp
    | cons i is ih =>
      rw [List.flatMap_cons, List.length_append, List.foldl_cons, emit, copy_eq _ _ _ (by omega),
        Nat.add_sub_cancel_left, ih, List.append_assoc]
  simpa only [build, h, List.nil_append, List.length_nil] using
    aux (List.range (length p)) []

variable (a : Algorithm (fun x : P × Nat => row x.1 x.2))

def emitPlan : Algorithm (fun z : P × Buffer A × Nat => emit row z.1 z.2.1 z.2.2) :=
  ((a.first (Buffer A)).prepare (fun z : P × Buffer A × Nat =>
    ((z.1, z.2.2), z.2.1))).thenDo (copyPlan A)

def fee (p : P) (i : Nat) := 1 + a.cost (p, i) + ((row p i).length * 4 + 4)

def plan : Algorithm (build length size row) :=
  let alloc := (Algorithm.appendRowsDefault A size).map (fun x => (x.1, x.2, 0))
  let loop := Algorithm.rangeCallsBounded length (emit row) (emitPlan row a) (fee row a)
    (fun z => by
      change 1 + a.cost _ + (copyPlan A).cost _ ≤ _
      rw [copy_cost]
      exact le_rfl)
  (alloc.thenDo loop).map (fun x => x.2.1)

-- Sketch: Add allocation and loop overhead to the sum of row charges.
theorem plan_cost (p : P) :
    (plan length size row a).cost p =
      size p + 2 + (((List.range (length p)).map (fun i => fee row a p i + 3)).sum + 3) + 1 := rfl

end Engine.EmitRows
