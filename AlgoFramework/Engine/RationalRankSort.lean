import Engine.RationalRank
import Engine.Library.Radix.StableSort
import Engine.MapCallsBound

/-!
# Stable rational index sorting on the word RAM

Turn each signed fraction into a nonnegative bounded key. Retain
only the common cap while computing keys. Radix sort then returns
the original indices in increasing order, breaking ties by position.
-/

namespace Engine.RationalWords.Rank.Sort

open Engine.Library

abbrev Input := List Words × Nat
abbrev Table := List Nat × Nat

def table (x : Input) : Table := (x.1.map (key x.2),x.2)
def len (x : Table) := x.1.length
def bound (x : Table) := ceiling x.2
def value (x : Table) (i : Nat) := x.1.getD i 0

def output (x : Input) := Radix.order len bound value (table x)

def itemPlan : Algorithm (fun x : Nat × Words => key x.1 x.2) :=
  DivisionLoop.quotient.prepare (fun x : Nat × Words => (shifted x.1 x.2 * (x.1 * x.1), x.2.2))

def tablePlan : Algorithm table :=
  ((Algorithm.mapCaptured key itemPlan).first Nat).prepare (fun x => (x,x.2))

def plan : Algorithm output :=
  (tablePlan.thenDo (Radix.plan len bound value)).map Prod.snd

def work (x : Input) :=
  x.1.length * (4 * (ceiling x.2).log2 + 10) + 3 +
    ((ceiling x.2).log2 + 1) * (5 * x.1.length + 18) + 3 * x.1.length + 12

-- Sketch: The quotient's bit count is bounded by the radix
-- ceiling. The radix phase sees exactly one key per input word triple.
theorem plan_cost (x : Input) : plan.cost x ≤ work x := by
  have ha : ∀ a ∈ x.1, itemPlan.cost (x.2,a) ≤ 4 * (ceiling x.2).log2 + 7 := by
    intro a _
    change 1 + (4 * (key x.2 a).log2 + 6) ≤ _
    have hh := Nat.log_mono_right (b := 2) (key_le x.2 a)
    rw [← Nat.log2_eq_log_two,← Nat.log2_eq_log_two] at hh
    omega
  have ht := Algorithm.mapCaptured_cost_le itemPlan x _ ha
  rw [Nat.add_assoc _ 7 3,show 7 + 3 = (10 : ℕ) by decide] at ht
  change 1 + (Algorithm.mapCaptured key itemPlan).cost x +
    (Radix.plan len bound value).cost (table x) + 1 ≤ _
  rw [Radix.plan_cost]
  simp only [Radix.work,Radix.bits,bound,len,table,List.length_map,work]
  omega

theorem solves : plan.kernel.Solves (fun x y => y = output x) work :=
  plan.correct.bound plan_cost

end Engine.RationalWords.Rank.Sort
