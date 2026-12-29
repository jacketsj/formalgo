import MachineKit.FunctionPlans

/-! A growing list with a logarithmic public reserve estimate. -/

namespace Bench.CostCalls
open Engine

private abbrev S := Nat × List Nat

private def step (s : S) : S := (s.1 - 1, s.2 ++ [s.1])

private def kernel : Kernel Nat (List Nat) :=
  ((Kernel.loop (fun s : S => 0 < s.1) (Kernel.act step)).prepare
    (fun n => (n, []))).map Prod.snd

private theorem exact : kernel.Solves (fun n xs => xs.length = n)
    (fun n => 3 * (n * (Nat.log2 n + 1) + 1)) := by
  intro n
  have initial : (fun s : S => s.1 + s.2.length = n) (n, []) := by simp
  have run := Kernel.meets_rank_loop (g := fun s : S => 0 < s.1) step
    (fun s => s.1 + s.2.length = n) Prod.fst (by
      intro s hi hg
      simp only [step, List.length_append, List.length_cons, List.length_nil,
        Nat.zero_add]
      omega) initial
  refine ((run.prepare (fun n => (n, []))).map Prod.snd
    (fun s hs => by have := hs.1; have := hs.2; omega)).weaken (fun _ h => h) ?_
  change 1 + (2 * n + 1) + 1 ≤ 3 * (n * (Nat.log2 n + 1) + 1)
  rw [Nat.mul_succ, Nat.left_distrib]
  omega

build_all checked from exact

private theorem asymptotic : kernel.RunsIn (fun n xs => xs.length = n)
    (fun n => n * (Nat.log2 n + 1)) := ⟨3, exact⟩

build_all hiddenFactor from asymptotic

private theorem listBudget : (kernel.prepare (List.length (α := Nat))).Solves
    (fun xs ys => ys.length = xs.length)
    (fun xs => 4 * (xs.length * (Nat.log 2 xs.length + 1) + 1)) := by
  refine (exact.prepare List.length).bound (fun xs => ?_)
  rw [← Nat.log2_eq_log_two]
  omega

build_all listLength from listBudget

#machine_check checked.word
#machine_check checked.integer
#machine_check checked.real
#machine_check hiddenFactor.word
#machine_check hiddenFactor.integer
#machine_check hiddenFactor.real
#machine_check listLength.word
#machine_check listLength.integer
#machine_check listLength.real

end Bench.CostCalls
