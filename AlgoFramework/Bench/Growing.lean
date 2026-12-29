import Engine.Basic
import MachineKit.FunctionPlans

/-! Entries at both ends of independent lists share a single time
estimate. The final values, including emitted histories, are ordinary
mathematical lists. -/

open Engine
namespace Bench.Growing

def scatter (s : List Nat × List Nat) (a : Nat) := (a :: s.1, s.2 ++ [a])
def mirror (xs : List Nat) := xs.foldl scatter ([], [])
theorem both (xs : List Nat) : mirror xs = (xs.reverse, xs) := by
  suffices ∀ s, xs.foldl scatter s = (xs.reverse ++ s.1, s.2 ++ xs) by
    simpa [mirror] using this ([], [])
  induction xs with
  | nil => simp
  | cons a xs ih =>
    intro s
    rw [List.foldl_cons, ih]
    simp [scatter]

build_all paired within List.length for mirror from both

def shift (s : List Nat) (i : Nat) := if i = 0 then s.tail else s ++ [i]
def remaining (xs : List Nat) := xs.foldl shift []
theorem shrink (xs : List Nat) : (remaining xs).length ≤ xs.length := by
  have h (s : List Nat) : (xs.foldl shift s).length ≤ xs.length + s.length := by
    induction xs generalizing s with
    | nil => simp
    | cons a xs ih =>
      apply (ih (shift s a)).trans
      unfold shift
      split <;> simp <;> omega
  simpa [remaining] using h []

build_all conditional within List.length for remaining from shrink

def change (s : List Nat) (v : Nat) := (v :: s, s.headD 0)
def trace (xs : List Nat) := Kernel.scanResult change xs []
theorem check (xs : List Nat) : (trace xs).2 = xs.reverse := by
  have aux (s : List Nat) : (Kernel.scanResult change xs s).2 = xs.reverse ++ s := by
    induction xs generalizing s <;> simp [Kernel.scanResult, change, *]
  simp [trace, aux]

build_all history within List.length for trace from check

/-- A variable-length sequence of product values can be returned directly. -/
def record (xs : List (Nat × Nat)) := xs.foldl (fun acc a => a :: acc) []

theorem records (xs : List (Nat × Nat)) : record xs = xs.reverse := by
  have aux (s : List (Nat × Nat)) :
      xs.foldl (fun acc a => a :: acc) s = xs.reverse ++ s := by
    induction xs generalizing s <;> simp [*]
  simp [record, aux]

build_all rows within List.length for record from records

/-- Initialize a dense table before introducing two independent histories.
Both are visible in the final result. -/
def update (s : List Nat × List Nat × List (Option Nat)) (i : Nat) :=
  (s.1.set i i, s.2.1 ++ [i], some i :: s.2.2)
def table (xs : List Nat) := xs.foldl update (List.replicate xs.length 0, [], [])

theorem law (xs : List Nat) :
    (table xs).1 = xs.foldl (fun v i => v.set i i) (List.replicate xs.length 0) ∧
    (table xs).2 = (xs, xs.reverse.map some) := by
  have h (s : List Nat × List Nat × List (Option Nat)) :
      (xs.foldl update s).1 = xs.foldl (fun v i => v.set i i) s.1 ∧
      (xs.foldl update s).2 = (s.2.1 ++ xs, xs.reverse.map some ++ s.2.2) := by
    induction xs generalizing s with
    | nil => simp
    | cons a xs ih => simpa [update] using ih (update s a)
  simpa [table] using h (List.replicate xs.length 0, [], [])

build_all combined within List.length for table from law

end Bench.Growing
