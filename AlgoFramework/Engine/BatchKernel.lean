import Engine.KernelLaws
import Engine.Protocol

/-! A metered service handles a sequence of requests, carrying its private
state between calls. A local credit proof pays for the full conversation. -/
namespace Engine

namespace Protocol
variable {I O M : Type}

/-- A trace retaining its final logical state, for callers that continue
using the same object. -/
inductive TraceTo (spec : Protocol I O M) : M → List I → M → List O → Prop
  | nil (m : M) : TraceTo spec m [] m []
  | cons {m n r : M} {i : I} {o : O} {is : List I} {os : List O}
      (move : spec.step i m o n) (tail : TraceTo spec n is r os) :
      TraceTo spec m (i :: is) r (o :: os)

theorem TraceTo.trace {spec : Protocol I O M} {m n : M} {is : List I} {os : List O}
    (h : spec.TraceTo m is n os) : spec.Trace m is os := by
  induction h with
  | nil m => exact .nil m
  | cons move _ ih => exact .cons move ih

end Protocol

namespace Kernel
variable {S I O M : Type}

/-- Every request contributes the work of its operation and one unit of
control flow. The empty conversation includes the final guard test. -/
inductive Conversation (p : Kernel (S × I) (S × O)) : S → List I → S → List O → Nat → Prop
  | nil (s : S) : Conversation p s [] s [] 1
  | cons {s t u : S} {i : I} {o : O} {is : List I} {os : List O} {k j : Nat}
      (move : p.run (s, i) (t, o) k) (tail : Conversation p t is u os j) :
      Conversation p s (i :: is) u (o :: os) (1 + k + j)

def batch (p : Kernel (S × I) (S × O)) : Kernel (List I × S) (List O × S) where
  run x y k := Conversation p x.2 x.1 y.2 y.1 k

variable {p : Kernel (S × I) (S × O)}

theorem Conversation.length_eq {s t : S} {is : List I} {os : List O} {k : Nat}
    (h : Conversation p s is t os k) : is.length = os.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simpa using congrArg Nat.succ ih

/-- The work allowance for requests, one guard per request, initial stored
credit, and the final guard. -/
def batchBudget (fee : I → Nat) (credit : S → Nat) (x : List I × S) : Nat :=
  (x.1.map (fun i => 1 + fee i)).sum + credit x.2 + 1

@[simp] theorem batchBudget_constant (c : Nat) (credit : S → Nat) (xs : List I) (s : S) :
    batchBudget (fun _ => c) credit (xs, s) = (1 + c) * xs.length + credit s + 1 := by
  have hsum : (xs.map (fun _ => 1 + c)).sum = (1 + c) * xs.length := by
    induction xs with
    | nil => simp
    | cons i xs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ, ih]
      exact Nat.add_comm _ _
  change (xs.map (fun _ => 1 + c)).sum + credit s + 1 = (1 + c) * xs.length + credit s + 1
  rw [hsum]

/-- One local obligation. A request must have a legal implementation run
that preserves the logical representation and pays for its actual work
from the request's allowance and its available credit. -/
def Serves (p : Kernel (S × I) (S × O)) (spec : Protocol I O M)
    (rep : S → M → Prop) (credit : S → Nat) (fee : I → Nat) : Prop :=
  ∀ i s m, rep s m → ∃ t o k n,
    p.run (s, i) (t, o) k ∧ spec.step i m o n ∧ rep t n ∧ k + credit t ≤ fee i + credit s

namespace Serves
variable {spec : Protocol I O M} {rep : S → M → Prop} {credit : S → Nat} {fee : I → Nat}

/-- All intermediate credits cancel. Retaining the final credit also allows
several batches to be analyzed as one conversation. -/
theorem conversation (h : p.Serves spec rep credit fee) {s : S} {m : M}
    (initial : rep s m) (xs : List I) :
    ∃ t os k n, Conversation p s xs t os k ∧ spec.TraceTo m xs n os ∧ rep t n ∧
      k + credit t ≤ batchBudget fee credit (xs, s) := by
  induction xs generalizing s m with
  | nil => exact ⟨s, [], 1, m, .nil s, .nil m, initial, by simp [batchBudget, Nat.add_comm]⟩
  | cons i xs ih =>
    obtain ⟨t, o, k, n, hm, hs, hr, hpaid⟩ := h i s m initial
    obtain ⟨u, os, j, r, htail, htrace, hrep, hbound⟩ := ih hr
    refine ⟨u, o :: os, 1 + k + j, r, .cons hm htail, .cons hs htrace, hrep, ?_⟩
    simp only [batchBudget, List.map_cons, List.sum_cons] at hbound ⊢
    omega

theorem meets (h : p.Serves spec rep credit fee) {s : S} {m : M}
    (initial : rep s m) (xs : List I) :
    (batch p).Meets (xs, s) (fun y => ∃ n, spec.TraceTo m xs n y.1 ∧ rep y.2 n)
      (batchBudget fee credit (xs, s)) := by
  obtain ⟨t, os, k, n, hr, ht, hrep, hbound⟩ := h.conversation initial xs
  exact ⟨(os, t), k, hr, ⟨n, ht, hrep⟩, by omega⟩

/-- Starting in the specified initial state gives a legal reply trace. -/
theorem accepts (h : p.Serves spec rep credit fee) {init : S}
    (initial : rep init spec.initial) (xs : List I) :
    (batch p).Meets (xs, init) (fun y => spec.accepts xs y.1) (batchBudget fee credit (xs, init)) :=
  (h.meets initial xs).weaken (fun _ ⟨_, trace, _⟩ => trace.trace) (Nat.le_refl _)

theorem accepts_constant {c : Nat} (h : p.Serves spec rep credit (fun _ => c)) {init : S}
    (initial : rep init spec.initial) (xs : List I) :
    (batch p).Meets (xs, init) (fun y => spec.accepts xs y.1)
      ((1 + c) * xs.length + credit init + 1) := by
  simpa only [batchBudget_constant] using h.accepts initial xs

/-- Every supplied implementation state represents some logical state. Its
initial and final logical witnesses are included in the postcondition. -/
theorem solves (h : p.Serves spec rep credit fee) (related : ∀ s, ∃ m, rep s m) :
    (batch p).Solves (fun x y => ∃ m n, rep x.2 m ∧ spec.TraceTo m x.1 n y.1 ∧ rep y.2 n)
      (batchBudget fee credit) := by
  intro x
  obtain ⟨m, hm⟩ := related x.2
  exact (h.meets hm x.1).weaken (fun _ ⟨n, ht, hn⟩ => ⟨m, n, hm, ht, hn⟩) (Nat.le_refl _)

theorem solves_accepts (h : p.Serves spec rep credit fee) (related : ∀ s, rep s spec.initial) :
    (batch p).Solves (fun x y => spec.accepts x.1 y.1) (batchBudget fee credit) :=
  fun x => h.accepts (related x.2) x.1

end Serves

/-- No separate representation is needed when the kernel state is itself
the logical state of the protocol. -/
theorem solves_batch_direct {spec : Protocol I O S} (credit : S → Nat) (fee : I → Nat)
    (step : ∀ i s, ∃ t o k,
      p.run (s, i) (t, o) k ∧ spec.step i s o t ∧ k + credit t ≤ fee i + credit s) :
    (batch p).Solves (fun x y => spec.TraceTo x.2 x.1 y.2 y.1) (batchBudget fee credit) := by
  have h : p.Serves spec Eq credit fee := by
    rintro i s _ rfl
    obtain ⟨t, o, k, hr, ht, hpay⟩ := step i s
    exact ⟨t, o, k, t, hr, ht, rfl, hpay⟩
  intro x
  refine (h.meets (show x.2 = x.2 from rfl) x.1).weaken ?_ (Nat.le_refl _)
  rintro y ⟨n, ht, he⟩
  change y.2 = n at he
  rw [he]
  exact ht

end Kernel
end Engine
