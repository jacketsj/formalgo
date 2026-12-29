import Engine.Access

/-! A transaction with a data-dependent traversal. -/
namespace Engine.Access
open MachineKit (Input Requests)

abbrev Count := ℕ → ℕ → ℕ → Array ℕ → ℕ

def total (f : Request) (count : Count) (n : ℕ) (a : Array ℕ) : Requests → ℕ
  | [] => 0
  | (i,x)::qs => count n i x a + total f count n ((f n i x).run a).2 qs

def work (f : Request) (count : Count) (p : Input) : ℕ :=
  p.1 + p.2.length + 1 + total f count p.1 (Array.replicate p.1 0) p.2

/-- The first zero cursor or an exhausted traversal ends the loop. -/
def walk (f : Request) (n x : ℕ) : ℕ → ℕ → Txn ℕ
  | 0, i => pure i
  | k+1, i => if i = 0 then pure i else do
      let j ← f n i x
      walk f n x k j

def visits (f : Request) (n x : ℕ) : ℕ → ℕ → Array ℕ → ℕ
  | 0, _, _ => 0
  | k+1, i, a => if i = 0 then 0 else
      let r := (f n i x).run a
      visits f n x k r.1 r.2 + 1

theorem visits_le (f : Request) (n x k i : ℕ) (a : Array ℕ) :
    visits f n x k i a ≤ k := by
  induction k generalizing i a with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    rw [visits]
    split
    · exact Nat.zero_le _
    · exact Nat.succ_le_succ (ih _ _)

structure Traversal where
  start : Request
  step : Request
  finish : Request

namespace Traversal

def request (p : Traversal) : Request := fun n i x => do
  let first ← p.start n i x
  let last ← walk p.step n x n first
  p.finish n last x

def count (p : Traversal) : Count := fun n i x a =>
  let r := (p.start n i x).run a
  visits p.step n x n r.1 r.2

theorem count_le (p : Traversal) (n i x : ℕ) (a : Array ℕ) : p.count n i x a ≤ n :=
  visits_le .. 

def spec (p : Traversal) := Access.spec p.request

def budget (p : Traversal) := work p.request p.count
end Traversal
end Engine.Access
