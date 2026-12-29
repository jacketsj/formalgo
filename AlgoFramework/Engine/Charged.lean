import Engine.Assuming

/-! Mathematical values may carry the abstract work already charged to
produce them. A priced loop can state each transition as one such value. -/
namespace Engine

structure Charged (A : Type) where
  value : A
  cost : Nat

namespace Charged

variable {A B C : Type}

def free (a : A) : Charged A := ⟨a, 0⟩

/-- State a traversal charge first so Lean knows the expected type of
the result, including empty collections and polymorphic constructors. -/
def pay (cost : Nat) (value : A) : Charged A := ⟨value, cost⟩

@[simp] theorem pay_value (cost : Nat) (value : A) : (pay cost value).value = value := rfl
@[simp] theorem pay_cost (cost : Nat) (value : A) : (pay cost value).cost = cost := rfl

def map (f : A → B) (c : Charged A) : Charged B :=
  ⟨f c.value, c.cost⟩

def thenDo (c : Charged A) (f : A → Charged B) : Charged B :=
  let next := f c.value
  ⟨next.value, c.cost + next.cost⟩

@[simp] theorem free_value (a : A) : (free a).value = a := rfl
@[simp] theorem free_cost (a : A) : (free a).cost = 0 := rfl
@[simp] theorem map_value (f : A → B) (c : Charged A) : (map f c).value = f c.value := rfl
@[simp] theorem map_cost (f : A → B) (c : Charged A) : (map f c).cost = c.cost := rfl

@[simp] theorem thenDo_value (c : Charged A) (f : A → Charged B) :
    (c.thenDo f).value = (f c.value).value := rfl

@[simp] theorem thenDo_cost (c : Charged A) (f : A → Charged B) :
    (c.thenDo f).cost = c.cost + (f c.value).cost := rfl

@[simp] theorem map_id (c : Charged A) : map id c = c := by cases c; rfl

theorem map_map (f : A → B) (g : B → C) (c : Charged A) :
    map g (map f c) = map (g ∘ f) c := rfl

@[simp] theorem free_thenDo (a : A) (f : A → Charged B) :
    (free a).thenDo f = f a := by
  simp [free, thenDo]

@[simp] theorem thenDo_free (c : Charged A) : c.thenDo free = c := by
  cases c
  rfl

theorem thenDo_assoc (c : Charged A) (f : A → Charged B) (g : B → Charged C) :
    (c.thenDo f).thenDo g = c.thenDo (fun a => (f a).thenDo g) := by
  simp [thenDo, Nat.add_assoc]

end Charged

variable {I S B : Type}

/-- Preserve the immutable input alongside the running state, and
charge the work specified by each initializer and transition. -/
def repeatWhile (start : I → Charged S) (more : S → Prop)
    (step : I → S → Charged S) (finish : S → B) : Kernel I B :=
  Kernel.iterateCalls (fun x => (x, (start x).value)) (fun x => (start x).cost)
    (fun p => more p.2) (fun p => (p.1, (step p.1 p.2).value))
    (fun p => (step p.1 p.2).cost) (fun p => finish p.2)

namespace repeatWhile

variable {start : I → Charged S} {more : S → Prop} {step : I → S → Charged S}
  {finish : S → B} {goal : I → B → Prop} {time : I → Nat}

/-- A local credit proof restricted to valid inputs establishes the
corresponding domain theorem for the priced recurrence. -/
theorem assuming {valid : I → Prop} {sample : Subtype valid}
    (inv : I → S → Prop) (credit : I → S → Nat)
    (initial : ∀ x, valid x → inv x (start x).value ∧
      (start x).cost + credit x (start x).value ≤ time x)
    (move : ∀ x, valid x → ∀ s, inv x s → more s → inv x (step x s).value ∧
      (step x s).cost + 1 + credit x (step x s).value ≤ credit x s)
    (done : ∀ x, valid x → ∀ s, inv x s → ¬ more s → goal x (finish s)) :
    (repeatWhile start more step finish).RunsOn (Domain.subtype valid sample)
      (fun x => goal x.val) time := by
  apply Kernel.runs_assuming valid sample _ _ _ _ _ _
    (fun x p => p.1 = x ∧ inv x p.2) (fun x p => credit x p.2)
  · intro x hx
    obtain ⟨hi, hc⟩ := initial x hx
    exact ⟨⟨rfl, hi⟩, hc⟩
  · rintro x ⟨p, s⟩ hx ⟨rfl, hi⟩ hg
    obtain ⟨hn, hc⟩ := move p hx s hi hg
    exact ⟨⟨rfl, hn⟩, hc⟩
  · rintro x ⟨p, s⟩ hx ⟨_, hi⟩ hg
    exact done x hx s hi hg

/-- The analogous credit proof when every input is admitted. -/
theorem prove (inv : I → S → Prop) (credit : I → S → Nat)
    (initial : ∀ x, inv x (start x).value ∧
      (start x).cost + credit x (start x).value ≤ time x)
    (move : ∀ x s, inv x s → more s → inv x (step x s).value ∧
      (step x s).cost + 1 + credit x (step x s).value ≤ credit x s)
    (done : ∀ x s, inv x s → ¬ more s → goal x (finish s)) :
    (repeatWhile start more step finish).RunsIn goal time := by
  apply Kernel.runs_charging _ _ _ _ _ _
    (fun x p => p.1 = x ∧ inv x p.2) (fun x p => credit x p.2)
  · intro x
    obtain ⟨hi, hc⟩ := initial x
    exact ⟨⟨rfl, hi⟩, hc⟩
  · rintro x ⟨p, s⟩ ⟨rfl, hi⟩ hg
    obtain ⟨hn, hc⟩ := move p s hi hg
    exact ⟨⟨rfl, hn⟩, hc⟩
  · rintro x ⟨p, s⟩ ⟨_, hi⟩ hg
    exact done x s hi hg

end repeatWhile
end Engine
