import Engine.Basic
import MachineKit.FunctionPlans

/-! Stateful traversal checks covering sums, optional rows and flags. -/
namespace Bench.Variants
open Engine

def exchange (s : List (Option Nat)) (i : Nat) :=
  (s.set i (some i), (s[i]?).getD none)

def updateAll (x : List (Option Nat) × List Nat) := Kernel.scanResult exchange x.2 x.1

def edits (start : List (Option Nat)) : Protocol Nat (Option Nat) (List (Option Nat)) :=
  Protocol.function start fun i s => ((s[i]?).getD none, s.set i (some i))

theorem replies (x : List (Option Nat) × List Nat) : (edits x.1).accepts x.2 (updateAll x).1 := by
  have h : (Protocol.action x.1 (fun p => exchange p.1 p.2)).Refines (edits x.1) :=
    Protocol.represents Eq rfl (by rintro s _ i rfl; exact ⟨_,rfl,rfl⟩)
  exact h.scan x.2

build_all messages within (fun x => x.2.length) for updateAll from replies

def add (x : List (Option Nat)) := x.foldl (fun s item => s + item.getD 0) 0
theorem formula (x : List (Option Nat)) : add x = (x.map (·.getD 0)).sum := by
  simp [add, List.sum_eq_foldl_nat, List.foldl_map]

build_all totals within List.length for add from formula

def lifted (x : List Nat) := x.map (fun i => if i = 0 then none else some i)
theorem recover (x : List Nat) : (lifted x).map (·.getD 0) = x := by
  induction x with
  | nil => rfl
  | cons i xs ih =>
    change ((if i = 0 then none else some i) :: lifted xs).map (·.getD 0) = _
    cases i <;> simp [ih]

build_all lifting within List.length for lifted from recover

def unpack (x : Sum Nat Nat) := match x with
  | .inl j => 2 * j
  | .inr k => k

theorem cap (x : Sum Nat Nat) : unpack x ≤ 2 * x.elim id id := by
  cases x <;> simp [unpack]
  omega

build_all casesOn for unpack from cap

def gate (x : Bool × Nat) := if x.1 then x.2 else 0
theorem bound (x : Bool × Nat) : gate x ≤ x.2 := by
  unfold gate
  split <;> simp

build_all flag for gate from bound

end Bench.Variants
