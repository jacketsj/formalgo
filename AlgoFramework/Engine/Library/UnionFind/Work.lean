import Engine.Library.UnionFind.Join
import Mathlib.Data.Nat.BinaryRec

/-!
# Charged union by size

All counters, sizes and pointers are exact integers or finite
indices. Initialization allocates two vertex tables. The
binary-logarithm limit is computed by a charged halving loop
once per caller's table. A find is a fixed number of charged
indexed parent reads. A union consists of two finds and a
constant-size root comparison and update. No list-index scan
or recursive copying is assumed in the storage cost model.
-/

namespace Engine.Library.UnionFind

variable {n : ℕ}

/-- Compute floor(log₂ n)+1 by repeated integer halving,
charging each test, division and returned increment. -/
def limitPlan (n : ℕ) : Charged ℕ :=
  if hn : n ≤ 1 then Charged.pay 1 1
  else
    let half := n / 2
    (Charged.pay 2 half).thenDo fun _ =>
      (limitPlan half).thenDo fun k => Charged.pay 1 (k + 1)
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

/-- The limit decreases by one when n>1 is halved. -/
-- Sketch: Apply the logarithm's binary shift identity.
theorem findLimit_half (n : ℕ) (hn : 1 < n) :
    findLimit n = findLimit (n / 2) + 1 := by
  have hh : n >>> 1 ≠ 0 := by
    rw [Nat.shiftRight_eq_div_pow]
    simp only [pow_one]
    exact Nat.div_ne_zero_iff.mpr ⟨by decide, hn⟩
  have hlog := Nat.log2_eq_succ_log2_shiftRight hh
  rw [Nat.shiftRight_eq_div_pow, pow_one] at hlog
  simp [findLimit, hlog]

/-- The charged halving loop computes the precise parent bound. -/
-- Sketch: Induct by input size using findLimit_half.
@[simp] theorem limitPlan_value (n : ℕ) : (limitPlan n).value = findLimit n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [limitPlan]
    split
    next hn =>
      have hn' : n = 0 ∨ n = 1 := by omega
      rcases hn' with rfl | rfl <;> rfl
    next hn =>
      simp only [Charged.thenDo_value, Charged.pay_value]
      rw [ih _ (Nat.div_lt_self (by omega) (by decide)), findLimit_half n (by omega)]

/-- The halving loop charges constant work per logarithm bit. -/
-- Sketch: Its nonbase branch recurses on n/2 and adds three
-- exact-integer events.
theorem limitPlan_cost (n : ℕ) :
    (limitPlan n).cost ≤ 3 * findLimit n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [limitPlan]
    split
    next hn =>
      have hn' : n = 0 ∨ n = 1 := by omega
      rcases hn' with rfl | rfl <;> decide
    next hn =>
      simp only [Charged.thenDo_cost, Charged.pay_cost]
      have hh := ih (n / 2) (Nat.div_lt_self (by omega) (by decide))
      rw [findLimit_half n (by omega)]
      omega

/-- Explicit allocation of the parent and size tables. -/
def startPlan (n : ℕ) : Charged (State n) :=
  (Charged.pay n (Vector.replicate n none)).thenDo fun parents =>
    (Charged.pay n (Vector.replicate n 1)).thenDo fun sizes =>
      Charged.pay 1 ⟨parents, sizes⟩

/-- Allocation computes the usual singleton state. -/
-- Sketch: Substitute both charged vector allocations.
@[simp] theorem startPlan_value (n : ℕ) : (startPlan n).value = start n := rfl

/-- Initialization has linear allocation cost. -/
-- Sketch: Charge both n-entry vectors and the table record.
@[simp] theorem startPlan_cost (n : ℕ) : (startPlan n).cost = 2 * n + 1 := by
  simp [startPlan]
  omega

/-- Execute a bounded parent walk with three events per step:
loop/index, pointer read and optional-parent interpretation. -/
def findPlan (s : State n) : ℕ → Fin n → Charged (Fin n)
  | 0, v => Charged.free v
  | k + 1, v => (Charged.pay 3 (s.parent v)).thenDo (findPlan s k)

/-- The parent walk plan computes exactly the corresponding iterate. -/
-- Sketch: Induct over the supplied read count.
theorem findPlan_value (s : State n) (k : ℕ) (v : Fin n) :
    (findPlan s k v).value = s.parent^[k] v := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih => simp [findPlan, Function.iterate_succ_apply, ih]

/-- The parent walk charge is three times its supplied step count. -/
-- Sketch: Accumulate the fixed fee over the recursion.
@[simp] theorem findPlan_cost (s : State n) (k : ℕ) (v : Fin n) :
    (findPlan s k v).cost = 3 * k := by
  induction k generalizing v with
  | zero => simp [findPlan]
  | succ k ih => simp [findPlan, ih, Nat.mul_succ, Nat.add_comm]

/-- Use the already computed walk limit to join two vertices.
The constant final fee covers root equality, size lookup and
comparison, potential pointer and size writes, integer addition
and result construction. -/
def joinPlan (s : State n) (k : ℕ) (u v : Fin n) : Charged (JoinResult n) :=
  (findPlan s k u).thenDo fun a =>
    (findPlan s k v).thenDo fun b =>
      Charged.pay 12 (s.joinRoots a b)

/-- With the certified read count the join plan computes exactly
the union-by-size join. -/
-- Sketch: Substitute the two bounded parent-walk equalities.
theorem joinPlan_value (s : State n) (u v : Fin n) :
    (joinPlan s (findLimit n) u v).value = s.join u v := by
  simp [joinPlan, findPlan_value, State.find, State.join]

/-- Every union pays two bounded parent walks and its local update. -/
-- Sketch: Add the two walk fees and the constant join fee.
@[simp] theorem joinPlan_cost (s : State n) (k : ℕ) (u v : Fin n) :
    (joinPlan s k u v).cost = 6 * k + 12 := by
  simp [joinPlan]
  omega

end Engine.Library.UnionFind
