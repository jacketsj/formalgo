import Engine.Basic
import MachineKit.FunctionPlans
open Engine

/-! Composition check. A client makes requests, then takes the final reply.
Only the provider sees a linked representation or pays traversal costs. -/
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

namespace AdapterCheck

def count : Recursive (List Nat) Nat where
  step xs := match xs with
    | [] => .done 0
    | _ :: ys => .recur ys (fun k => k + 1)
  rank := List.length
  decrease xs := by cases xs <;> simp

theorem length : count.Correct (fun _ => True) (fun xs k => k = xs.length) := by
  apply Recursive.contract
  intro xs _
  cases xs <;> simp [count]

def op (i : Nat) (xs : List Nat) : Charged (List Nat × Nat) := do
  if i = 0 then
    let n ← count.call xs
    pure ([], n)
  else pure (i :: xs, 0)

def rule := Protocol.action 0 (fun p : Nat × Nat =>
  if p.2 = 0 then (0, p.1) else (p.1 + 1, 0))

def port := rule.offer Nat (fun _ _ => 1)

theorem sim : PricedSimulation [] op rule (fun xs n => xs.length = n) List.length 1 := by
  refine PricedSimulation.ofView List.length rfl ?_
  intro i xs
  have h : count.eval xs = xs.length := length xs trivial
  have ht : count.rank xs = xs.length := rfl
  by_cases hi : i = 0 <;>
    simp [Charged.Ensures, op, rule, Protocol.action, hi, h, ht]

def ask (c : Nat × Nat) := c.1 - 1
def consumer := port.drive (fun _ => 0) (fun n : Nat => (n+1,0)) (fun c => 0 < c.1)
  ask (fun c o => (c.1-1, o)) Prod.snd
def budget (n : Nat) := 2 * (n + 1)

theorem uses : consumer.RunsIn (fun n y => y = n) budget := by
  refine Interface.drive.funded (fun n c m => if 0 < c.1 then c.1 + m = n + 1 else c.2 = n)
    (fun _ c _ => 2 * c.1) ?_ (fun _ _ _ _ _ => trivial) ?_ ?_
  · intro n
    simp [port, Protocol.offer, rule, Protocol.action, budget]
  · intro n c m o z h active step
    change (z,o) = (if c.1 - 1 = 0 then (0,m) else (m+1,0)) at step
    split at step <;> simp [active, port, Protocol.offer] at h step ⊢ <;>
      split <;> omega
  · intro n c m h stop
    simpa [stop] using h

def offered := uses.install (sim.amortized List.length rfl
  (by
    intro i xs n hn
    have ht : count.rank xs = xs.length := rfl
    by_cases hi : i = 0 <;> simp [op, hi, ht]
    omega))

build_all verified from offered
#machine_check verified.word
#machine_check verified.integer
#machine_check verified.real
end AdapterCheck
