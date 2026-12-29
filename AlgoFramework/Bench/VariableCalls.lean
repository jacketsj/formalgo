import Engine.Basic
import MachineKit.FunctionPlans
open Engine
/-! A traversal charges an input-dependent price for each update.
The cost of iterating zero times still includes inspecting the request.
A second family builds a table directly from its index expression. -/
namespace Bench.VariableCalls
def jump (m n : Nat) := (fun x => x + m)^[n] 0
theorem val (m n : Nat) : jump m n = n * m := by
  induction n <;> simp_all [jump, Function.iterate_succ_apply', Nat.succ_mul]

def amounts (xs : List Nat) := xs.map (jump 2)
theorem amounts_ok (xs : List Nat) : amounts xs = xs.map (· * 2) := by
  simp [amounts, show jump 2 = (· * 2) from funext (val 2)]

build_all amountsAll within (fun x => x.length + x.sum) for amounts from amounts_ok

def orders (x : List Nat × Nat) := x.1.map (jump x.2)
theorem orders_ok (x : List Nat × Nat) : orders x = x.1.map (· * x.2) := by
  simp [orders, show jump x.2 = (· * x.2) from funext (val x.2)]

build_all ordersAll within (fun x => x.1.length + x.1.sum) for orders from orders_ok

def track (s a : Nat) := (s + jump 2 a, s)
def history (xs : List Nat) := Kernel.scanResult track xs 0
def requests : Protocol Nat Nat Nat :=
  Protocol.function 0 (fun i s => (s, s + i * 2))

theorem history_ok (xs : List Nat) :
    requests.accepts xs (history xs).1 ∧ (history xs).2 = xs.sum * 2 := by
  have h : (Protocol.action 0 (fun p => track p.1 p.2)).Refines requests :=
    Protocol.represents Eq rfl (by
      rintro s _ i rfl
      exact ⟨s + i * 2, rfl, by simp [track, val]⟩)
  refine ⟨h.scan xs, ?_⟩
  have aux (s : Nat) : (Kernel.scanResult track xs s).2 = s + xs.sum * 2 := by
    induction xs generalizing s <;>
      simp [Kernel.scanResult, track, val, *, Nat.add_mul, Nat.add_assoc]
  simpa [history] using aux 0
build_all scanAll within (fun x => x.length + x.sum) for history from history_ok

def series (x : Nat × Nat) := (List.range x.1).map (fun i => jump i x.2)

theorem series_ok (x : Nat × Nat) : series x = (List.range x.1).map (x.2 * ·) := by
  simp [series, val]

build_all indexed within (fun x => x.1 * (x.2 + 1)) for series from series_ok

end Bench.VariableCalls
