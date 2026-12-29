import BlockFlow.Impl.Settings.FractionWords
import Engine.Library.CeilLogAlgorithm
import Engine.Library.CappedPower
import MachineKit.WordDispatch

/-! Primitive natural-fraction logarithm and fixed arithmetic
on unreduced word pairs. The supplied cap bounds every
constructed power on arbitrary inputs. -/

namespace BlockFlow.Impl.Settings.Words
open Engine Engine.Library MachineKit.Control

abbrev Q := NatFraction.Parts

def ceil (q : Q) : ℕ := (q.1+q.2-1)/q.2

def clog (n : ℕ) : ℕ := if 1 < n then (n-1).log2+1 else 0

-- Sketch: Use the verified predecessor logarithm identity
-- and the two small-input values of ceiling log.
theorem clog_eq (n : ℕ) : clog n=Nat.clog 2 n := by
  unfold clog
  split
  · exact clogTwo_eq_log2_pred ‹_›
  · exact (Nat.clog_of_right_le_one (by omega : n ≤ 1) 2).symm

def clogPlan : Algorithm clog :=
  Library.ceilLogAlgorithm.congr (fun n => (clog_eq n).symm)

def log (q : Q) := clog (ceil q)
def logPlan : Algorithm log := clogPlan.prepare ceil

def q (n : ℕ) : Q := NatFraction.ofNat n
def plus := NatFraction.add
def times := NatFraction.mul
def quot := NatFraction.div
def lower := NatFraction.min
def higher := NatFraction.max
def sq (a : Q) := times a a
def cube (a : Q) := times (times a a) a

local infixl:65 " +q " => plus
local infixl:70 " *q " => times
local infixl:70 " /q " => quot

@[simp] theorem log_words (a : Fraction) : log a.words=(Fraction.logPlan a).value := by
  unfold log ceil Fraction.logPlan Fraction.ceil Fraction.words
  rw [clog_eq]
  simp

-- Sketch: The floor-log loop's cost is two per returned bit
-- plus constant arithmetic and the small-number branch.
theorem clogPlan_cost (n : ℕ) : clogPlan.cost n ≤ 2*clog n+6 := by
  change 1+max (1+Library.log2.cost (n-1)+1) 1≤_
  change 1+max (1+(2*(n-1).log2+3)+1) 1≤2*clog n+6
  unfold clog
  split
  · omega
  · have h : n-1=0 := by omega
    rw [h]
    decide

theorem logPlan_cost (a : Q) : logPlan.cost a≤2*log a+7 := by
  change 1+clogPlan.cost (ceil a)≤_
  exact Nat.add_le_add_left (clogPlan_cost _) _ |>.trans_eq (by unfold log; omega)

end BlockFlow.Impl.Settings.Words
