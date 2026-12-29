import MachineKit.FunctionPlans

/-! A counter can grow repeatedly, yet a clipped increment preserves
an upper bound even before the counter first lies below the limit. -/
namespace BoundedCounter
open Engine
abbrev State := Nat × Nat × Nat

def tick (s : State) : State :=
  let d := min s.1 (if s.2.2 = 0 then s.2.1 - s.1 else s.1)
  (if s.2.2 = 0 then s.1 + d else s.1 - d, s.2.1, s.2.2 - 1)

def run (x : Nat × State) := (tick^[x.1]) x.2

theorem bounded (x : Nat × State) : (run x).1 ≤ max x.2.1 x.2.2.1 := by
  rcases x with ⟨n,s⟩
  suffices ∀ t : State, max ((tick^[n]) t).1 ((tick^[n]) t).2.1 ≤ max t.1 t.2.1 from
    (le_max_left _ _).trans (this s)
  induction n with
  | zero => exact fun _ => le_rfl
  | succ n ih =>
    intro t
    rw [Function.iterate_succ_apply]
    refine (ih (tick t)).trans ?_
    unfold tick
    by_cases h : t.2.2 = 0
    · simp [h]
      omega
    · simp [h]

build_all counter within (fun x => x.1 + 1) for run from bounded
#machine_check counter.word
#machine_check counter.integer
#machine_check counter.real
end BoundedCounter
