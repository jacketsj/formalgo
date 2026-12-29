import Engine.Client
import Engine.ServiceKernel
import Engine.Operation

/-! A deterministic stateful specification can be served by any device
that realizes its local transitions at the stated prices. The complete
stream proof is independent of the device's private representation. -/

namespace Engine

structure Device (I O : Type) where
  State : Type
  start : State
  call : Kernel (State × I) (State × O)

namespace Device
variable {S I O : Type}

/-- An implementation covers each request on related states with a
uniform multiple of its abstract, state-dependent price. -/
def Implements (initial : S) (step : I → S → S × O) (price : I → S → Nat)
    (d : Device I O) : Prop :=
  ∃ c : Nat, ∃ rep : d.State → S → Prop, rep d.start initial ∧
    ∀ i x s, rep x s →
      d.call.Meets (x, i) (fun z => rep z.1 (step i s).1 ∧ z.2 = (step i s).2)
        (c * (price i s + 1))

/-- The abstract unit-work action is itself an admissible supplier. -/
def ofAction (initial : S) (step : I → S → S × O) : Device I O where
  State := S
  start := initial
  call := Kernel.act (fun x => step x.2 x.1)

theorem ofAction_implements (initial : S) (step : I → S → S × O) (price : I → S → Nat) :
    Implements initial step price (ofAction initial step) :=
  ⟨1, Eq, rfl, by
    rintro i x _ rfl
    exact ⟨step i x, 1, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, by simp⟩⟩

end Device

namespace Client.RunsIn
universe u

/-- A uniform mathematical comparison of work estimates applies
independently of the supplier chosen for a client. -/
theorem bound {D : Type u} {A B : Type} {requires : D → Prop} {p : Client requires A B}
    {goal : A → B → Prop} {time larger : A → Nat} (h : p.RunsIn goal time) (K : Nat)
    (le : ∀ x, time x ≤ K * (larger x + 1)) : p.RunsIn goal larger :=
  fun d hd => (h d hd).bound K le

end Client.RunsIn

variable {S I O M : Type}

/-- The complete stream uses the chosen device for every request. -/
def respond (initial : S) (step : I → S → S × O) (price : I → S → Nat) :
    Client (Device.Implements initial step price) (List I) (List O) :=
  ⟨fun d => d.call.serve d.start⟩

namespace respond

/-- Sum the abstract prices on the actual logical trajectory, allowing
one unit of overhead for every request. -/
def work (initial : S) (step : I → S → S × O) (price : I → S → Nat)
    (xs : List I) : Nat :=
  match xs with
  | [] => 0
  | i :: rest => price i initial + 1 + work (step i initial).1 step price rest
termination_by structural xs

@[simp] theorem work_nil (initial : S) (step : I → S → S × O) (price : I → S → Nat) :
    work initial step price [] = 0 := rfl

theorem work_cons (initial : S) (step : I → S → S × O) (price : I → S → Nat)
    (i : I) (xs : List I) :
    work initial step price (i :: xs) = price i initial + 1 +
      work (step i initial).1 step price xs := rfl

/-- Every admissible supplier realizes the same deterministic scan
of the abstract state, with a uniform work bound for that supplier. -/
theorem correct (initial : S) (step : I → S → S × O) (price : I → S → Nat) :
    (respond initial step price).RunsIn
      (fun xs ys => ys = (Kernel.scanResult (fun s i => step i s) xs initial).1)
      (work initial step price) := by
  rintro d ⟨c, rep, seed, move⟩
  have conversation : ∀ xs x s, rep x s →
      ∃ y k, Kernel.Conversation d.call x xs y
        (Kernel.scanResult (fun s i => step i s) xs s).1 k ∧
        rep y (Kernel.scanResult (fun s i => step i s) xs s).2 ∧
        k ≤ (c + 1) * work s step price xs + 1 := by
    intro xs
    induction xs with
    | nil =>
      intro x s hx
      exact ⟨x, 1, .nil x, hx, by simp⟩
    | cons i xs ih =>
      intro x s hx
      obtain ⟨⟨z, o⟩, k, hr, ⟨hz, ho⟩, hk⟩ := move i x s hx
      change o = (step i s).2 at ho
      subst o
      obtain ⟨y, j, ht, hy, hj⟩ := ih z (step i s).1 hz
      have paid : 1 + c * (price i s + 1) ≤ (c + 1) * (price i s + 1) := by
        rw [Nat.add_mul, Nat.one_mul]
        omega
      refine ⟨y, 1 + k + j, .cons hr ht, hy, ?_⟩
      rw [work_cons, Nat.mul_add]
      omega
  refine ⟨c + 4, fun xs => ?_⟩
  obtain ⟨y, k, hr, _, hk⟩ := conversation xs d.start initial seed
  have run : d.call.batch.Meets (xs, d.start)
      (fun z => z.1 = (Kernel.scanResult (fun s i => step i s) xs initial).1)
      ((c + 1) * work initial step price xs + 1) :=
    ⟨(_, y), k, hr, rfl, hk⟩
  have prepared := Kernel.Meets.prepare (fun xs => (xs, d.start)) run
  refine (prepared.map Prod.fst (fun _ hz => hz)).weaken (fun _ hz => hz) ?_
  have le := Nat.mul_le_mul_right (work initial step price xs)
    (show c + 1 ≤ c + 4 by omega)
  change 1 + ((c + 1) * work initial step price xs + 1) + 1 ≤
    (c + 4) * (work initial step price xs + 1)
  rw [Nat.mul_add, Nat.mul_one]
  omega

variable {initial : S} {step : I → S → S × O} {price : I → S → Nat}
  {spec : Protocol I O M}

/-- Transfer the complete stream theorem along a protocol refinement. -/
theorem refines (h : (Protocol.action initial (fun x => step x.2 x.1)).Refines spec) :
    (respond initial step price).RunsIn spec.accepts (work initial step price) :=
  fun d hd => ((correct initial step price) d hd).refine
    (fun xs _ eq => eq.symm ▸ h.scan xs)

/-- Local mathematical state interpretation suffices for every device
implementing the abstract update. -/
theorem realizes (view : S → M) (inv : S → Prop)
    (init : inv initial ∧ view initial = spec.initial)
    (move : ∀ i s, inv s → let t := step i s; inv t.1 ∧
      spec.step i (view s) t.2 (view t.1)) :
    (respond initial step price).RunsIn spec.accepts (work initial step price) := by
  apply refines
  refine Protocol.represents (fun s m => inv s ∧ view s = m) init ?_
  rintro s _ i ⟨hs, rfl⟩
  obtain ⟨hn, hm⟩ := move i s hs
  exact ⟨_, hm, hn, rfl⟩

/-- For a deterministic protocol, prove the local state-and-reply
commutation equation. -/
theorem action {start : M} {update : M × I → M × O} (view : S → M) (inv : S → Prop)
    (init : inv initial ∧ view initial = start)
    (move : ∀ i s, inv s → let t := step i s; inv t.1 ∧
      (view t.1, t.2) = update (view s, i)) :
    (respond initial step price).RunsIn (Protocol.action start update).accepts
      (work initial step price) :=
  realizes view inv init move

/-- Aggregate a logical credit account over a stream, retaining the
remaining credit after the last request. -/
theorem work_paid (inv : S → Prop) (credit : S → Nat) (fee : I → Nat)
    (init : inv initial)
    (pay : ∀ i s, inv s → inv (step i s).1 ∧
      price i s + credit (step i s).1 ≤ fee i + credit s)
    (xs : List I) :
    work initial step price xs + credit (xs.foldl (fun s i => (step i s).1) initial) ≤
      (xs.map (fun i => fee i + 1)).sum + credit initial := by
  induction xs generalizing initial with
  | nil => simp
  | cons i xs ih =>
    obtain ⟨hn, hp⟩ := pay i initial init
    have tail := ih hn
    simp only [work_cons, List.foldl_cons, List.map_cons, List.sum_cons]
    omega

theorem work_le (inv : S → Prop) (credit : S → Nat) (fee : I → Nat)
    (init : inv initial)
    (pay : ∀ i s, inv s → inv (step i s).1 ∧
      price i s + credit (step i s).1 ≤ fee i + credit s)
    (xs : List I) :
    work initial step price xs ≤ (xs.map (fun i => fee i + 1)).sum + credit initial :=
  (Nat.le_add_right _ _).trans (work_paid inv credit fee init pay xs)

/-- Replace the state-dependent work theorem by the sum of local
request fees and the one-time initial credit. -/
theorem funded {goal : List I → List O → Prop}
    (h : (respond initial step price).RunsIn goal (work initial step price))
    (inv : S → Prop) (credit : S → Nat) (fee : I → Nat)
    (init : inv initial)
    (pay : ∀ i s, inv s → inv (step i s).1 ∧
      price i s + credit (step i s).1 ≤ fee i + credit s) :
    (respond initial step price).RunsIn goal
      (fun xs => (xs.map (fun i => fee i + 1)).sum + credit initial) := by
  apply Client.RunsIn.bound h 1
  intro xs
  rw [Nat.one_mul]
  exact (work_le inv credit fee init pay xs).trans (Nat.le_add_right _ 1)

end respond
end Engine
