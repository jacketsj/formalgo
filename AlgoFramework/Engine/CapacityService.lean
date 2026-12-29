import Engine.Capacity
import Engine.ReserveTrial
import Engine.ServiceKernel

/-! A service whose requests have a fixed storage allowance may allocate
its workspace from the request count and execute a single pass. -/

namespace Engine.Kernel

variable {S T I O : Type}

/-- A conversation uses one allowance per request and preserves its work. -/
theorem Conversation.capacity {rep : Reserve S T} {p : Kernel (S × I) (S × O)}
    {q : Kernel (T × I) (T × O)} {used : Nat}
    (step : Capacity (rep.prod (Reserve.same I)) (rep.prod (Reserve.same O)) p q used)
    {s t : S} {xs : List I} {ys : List O} {k : Nat} (hr : Conversation p s xs t ys k)
    {x : T} {n : Nat} (hx : rep.fits (used * xs.length + n) s x) :
    ∃ y, Conversation q x xs y ys k ∧ rep.fits n t y := by
  induction hr generalizing x n with
  | nil s => exact ⟨x, .nil x, by simpa using hx⟩
  | @cons s t v a b xs ys i j move tail ih =>
    have hs : rep.fits (used + (used * xs.length + n)) s x := by
      simpa only [List.length_cons, Nat.mul_succ, Nat.add_assoc, Nat.add_left_comm] using hx
    obtain ⟨⟨z, o⟩, hq, hz, ho⟩ := step.run (x := (x, a)) (n := used * xs.length + n) move ⟨hs, rfl⟩
    change o = b at ho
    subst o
    obtain ⟨y, ht, hy⟩ := ih hz
    exact ⟨y, .cons hq ht, hy⟩

end Engine.Kernel

namespace Engine.Scratch
open Kernel
variable {I O S T : Type} {p : Kernel (S × I) (S × O)} {q : Kernel (T × I) (T × O)}
  {initial : S} {rep : Reserve S T} {init : Kernel (List I × Nat) (List I × T)}
  {b used : Nat}

/-- Provision the state from the number of requests and execute the service
once, with a uniform expansion factor. -/
theorem fixed (h : Scratch initial rep init b)
    (step : Capacity (rep.prod (Reserve.same I)) (rep.prod (Reserve.same O)) p q used) :
    Expansion (p.serve initial)
      (((init.prepare (fun xs : List I => (xs, used * xs.length))).thenDo q.batch).map Prod.fst)
      (b * (used + 1) + 1) where
  run := by
    rintro xs ys k ⟨⟨zs, s⟩, _, _, ⟨_, _, j, ⟨rfl, rfl⟩, conv, rfl⟩, ⟨rfl, rfl⟩, rfl⟩
    change Conversation p initial xs s ys j at conv
    have setup := (h.ready xs (used * xs.length)).prepare
      (x := xs) (fun xs : List I => (xs, used * xs.length))
    have run := setup.thenDo (r := q.batch) (m := j) (R := fun z => z.1 = ys) (by
      rintro ⟨is, x⟩ ⟨he, hx⟩
      change is = xs at he
      subst is
      obtain ⟨y, hq, _⟩ := conv.capacity step (n := 0) (by simpa only [Nat.add_zero] using hx)
      exact ⟨(ys, y), j, hq, rfl, le_rfl⟩)
    obtain ⟨_, k, hr, rfl, hk⟩ := run.map Prod.fst (goal := fun z => z = ys) (fun _ hz => hz)
    refine ⟨k, hr, ?_⟩
    have hc := conv.length_add_one_le
    have hl := Nat.mul_le_mul_left b (show used * xs.length + 1 ≤ (used + 1) * (1 + j + 1) by
      rw [Nat.add_mul, Nat.one_mul]
      have hm := Nat.mul_le_mul_left used (show xs.length ≤ 1 + j + 1 by omega)
      omega)
    rw [← Nat.mul_assoc] at hl
    rw [Nat.add_mul, Nat.one_mul]
    omega

end Engine.Scratch
