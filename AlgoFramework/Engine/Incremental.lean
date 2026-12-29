import Engine.Delta
import Engine.Storage

/-! Maintain a sum of per-record contributions under replacement and deletion.
The row table and the aggregate table have independently chosen implementations.
The sum over all rows occurs only in specifications and proofs. -/
namespace Engine

structure Aggregate (R K G : Type) [DecidableEq K] [AddCommGroup G] where
  contribution : R → K → G
  emit : R → List (K × G)
  local_eq : ∀ r k, Delta.total (emit r) k = contribution r k

namespace Aggregate
open Dictionary Delta
variable {I R K G : Type} [DecidableEq I] [DecidableEq K] [AddCommGroup G]
    (a : Aggregate R K G)

def changes (r : Option R) := r.elim [] a.emit
def component (r : Option R) (k : K) := r.elim 0 (fun x => a.contribution x k)

theorem changes_eq (r : Option R) (k : K) :
    total (a.changes r) k = a.component r k := by
  cases r with
  | none => rfl
  | some r => exact a.local_eq r k

abbrev Rows (I R : Type) := I → Option R
abbrev Edit (I R : Type) := I × Option R

def revise (rows : Rows I R) (e : Edit I R) := Function.update rows e.1 e.2

variable [Fintype I]
def sum (rows : Rows I R) (k : K) := ∑ i, a.component (rows i) k

theorem sum_revise (rows : Rows I R) (e : Edit I R) (k : K) :
    a.sum (revise rows e) k =
      a.sum rows k + (-a.component (rows e.1) k + a.component e.2 k) := by
  have keep : ∑ i ∈ Finset.univ.erase e.1, a.component (revise rows e i) k =
      ∑ i ∈ Finset.univ.erase e.1, a.component (rows i) k := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [revise,Function.update_of_ne (Finset.mem_erase.mp hi).1]
  unfold sum
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ e.1),keep,
      ← Finset.sum_erase_add _ (fun i => a.component (rows i) k) (Finset.mem_univ e.1)]
  simp only [revise, Function.update_self]
  abel

variable (D : Implementation I (Option R)) (C : Implementation K G)

/-- Rows are a ghost parameter. Only the two dictionaries and instrumented
count are retained during evaluation. -/
structure Index (rows : Rows I R) where
  data : D.State
  cache : C.State
  increments : Nat
  read : ∀ i, (D.lookup data i).join = rows i
  correct : ∀ k, value C cache k = a.sum rows k

def empty : a.Index D C (fun _ => none) where
  data := D.empty
  cache := C.empty
  increments := 0
  read := by simp [D.lookup_empty]
  correct := by simp [sum,component]

variable {a D C} {rows : Rows I R}
namespace Index
def get (t : a.Index D C rows) : K → G := value C t.cache

theorem get_eq (t : a.Index D C rows) (k : K) : t.get k = a.sum rows k :=
  t.correct k

def write (t : a.Index D C rows) (e : Edit I R) : a.Index D C (revise rows e) :=
  let old := (D.lookup t.data e.1).join
  let ops := negate (a.changes old) ++ a.changes e.2
  let updated := scatter C t.cache ops
  { data := D.update t.data e.1 e.2
    cache := updated.1
    increments := t.increments + updated.2
    read := by
      intro i
      by_cases eq : i = e.1
      · subst i; simp [D.lookup_update,revise]
      · simp [D.lookup_update,Ne.symm eq,revise,eq,t.read]
    correct := by
      intro k
      simp only [updated,ops,old,scatter_value,t.correct,t.read,total_append,
        total_negate,changes_eq,sum_revise] }

theorem increments_write (t : a.Index D C rows) (e : Edit I R) :
    (t.write e).increments = t.increments +
      ((a.changes (rows e.1)).length + (a.changes e.2).length) := by
  simp only [write,scatter_count,List.length_append,negate,List.length_map,t.read]

def batch {rows : Rows I R} (t : a.Index D C rows) : (xs : List (Edit I R)) → a.Index D C (xs.foldl revise rows)
  | [] => t
  | e :: xs => (t.write e).batch xs

theorem increments_le (t : a.Index D C rows) (xs : List (Edit I R))
    {n : Nat} (bound : ∀ r, (a.emit r).length ≤ n) :
    (t.batch xs).increments ≤ t.increments + xs.length * (n+n) := by
  have le (r : Option R) : (a.changes r).length ≤ n := by
    cases r with
    | none => exact Nat.zero_le _
    | some r => exact bound r
  induction xs generalizing rows with
  | nil => simp [batch]
  | cons e xs ih =>
    have step := ih (t.write e)
    rw [increments_write] at step
    rw [batch,List.length_cons,Nat.succ_mul]
    have := le (rows e.1)
    have := le e.2
    omega

theorem agree {D' : Implementation I (Option R)} {C' : Implementation K G}
    (t : a.Index D C rows) (u : a.Index D' C' rows) : t.get = u.get :=
  funext fun k => (t.get_eq k).trans (u.get_eq k).symm
end Index

def build [Storage I] [Storage K] (a : Aggregate R K G) (xs : List (Edit I R)) :=
  (a.empty indexed indexed).batch xs
end Aggregate
end Engine
