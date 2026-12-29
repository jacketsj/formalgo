import Engine.Basic
import MachineKit.FunctionPlans

open Engine
/-! Read fallbacks can be input data, including inside guards and fields
of product values. -/
namespace Bench.DefaultRead

def outer (x : List Nat × Nat × Nat) := (x.1[x.2.1]?).getD x.2.2
theorem outer_read (x : List Nat × Nat × Nat) : outer x = x.1.getD x.2.1 x.2.2 := by
  simp [outer, List.getD_eq_getElem?_getD]
build_all outer_ok within (fun _ => 0) for outer from outer_read

def inner (x : List (Nat × Nat) × Nat × Nat) :=
  ((x.1[x.2.1]?).getD (3, x.2.2)).2
theorem inner_read (x : List (Nat × Nat) × Nat × Nat) :
    x.1.length ≤ x.2.1 → inner x = x.2.2 := by
  intro he
  simp [inner, he]
build_all inner_ok within (fun _ => 0) for inner from inner_read

def test (x : List Nat × Nat × Nat) := if x.1.getD x.2.1 x.2.2 = x.2.2 then 1 else 2
theorem test_read (x : List Nat × Nat × Nat) : test x = 1 ↔ (x.1[x.2.1]?).getD x.2.2 = x.2.2 := by
  simp [test, List.getD_eq_getElem?_getD]
build_all test_ok within (fun _ => 0) for test from test_read

end Bench.DefaultRead
