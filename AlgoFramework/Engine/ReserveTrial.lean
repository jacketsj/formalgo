import Engine.Provision
import Engine.Scope

/-! Bound storage by an explicit allowance. A trial returns the input and
a completion indicator and releases its private workspace. A final pass
may instead return the public result. Neither ever evaluates a symbolic
work estimate. -/

namespace Engine

variable {A B S T X Y : Type}

/-- Fill a private state while retaining an arbitrary public input. -/
structure Scratch (initial : S) (rep : Reserve S T) (init : Kernel (A × Nat) (A × T))
    (cost : Nat) : Prop where
  ready : ∀ x n, init.Meets (x, n) (fun z => z.1 = x ∧ rep.fits n initial z.2) (cost * (n + 1))

namespace Scratch

theorem ofProvision {u : Reserve X Y} {seed : A → X} {init : Kernel (A × Nat) (Y × Nat)}
    {f : X → A × S} {g : Y → A × T} {cost base : Nat} {rep : Reserve S T}
    (p : Provision u seed init cost)
    (set : Reserve.Maps u ((Reserve.same A).prod rep) f g base)
    (initial : S) (shape : ∀ x, f (seed x) = (x, initial)) :
    Scratch initial rep
      ((init.prepare (fun x : A × Nat => (x.1, base + x.2))).map (fun z => g z.1))
      (cost * (base + 1) + 2) := by
  constructor
  intro x n
  have setup := Kernel.Meets.prepare (fun x : A × Nat => (x.1, base + x.2))
    (x := (x, n)) (p.ready (x, base + n))
  apply (setup.map (fun z => g z.1) (fun z hz => set.run n _ _ hz.2)).weaken
  · intro y related
    rw [shape] at related
    exact related
  · have hl : base + n + 1 ≤ (base + 1) * (n + 1) := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_succ]
      omega
    have le := Nat.mul_le_mul_left cost hl
    change 1 + cost * (base + n + 1) + 1 ≤ _
    rw [Nat.add_mul, Nat.mul_assoc]
    omega

variable {initial : S} {rep : Reserve S T} {init : Kernel (A × Nat) (A × T)}
  {cost rate factor : Nat}

def trial (init : Kernel (A × Nat) (A × T))
    (body : Kernel ((A × T) × Nat) ((A × T) × Nat)) (scale : Nat) :
    Kernel (A × Nat) (A × Nat) :=
  Kernel.scope ((((init.first Nat).prepare
      (fun x : A × Nat => ((x.1, scale * (x.2 + 1)), x.2))).thenDo body).map
        (fun z => ((z.1.1, z.2), z.1.2)))

private theorem release {U V R : Type} {p : Kernel U (V × R)} {x : U}
    {goal : V → Prop} {k : Nat}
    (h : p.Meets x (fun z => goal z.1) k) :
    p.scope.Meets x goal (k + 1) := by
  obtain ⟨⟨y, r⟩, j, hr, hy, hj⟩ := h
  exact ⟨y, j + 1, ⟨r, j, hr, rfl⟩, hy, Nat.add_le_add_right hj 1⟩

private theorem try_transfer {p : Kernel ((A × S) × Nat) ((A × S) × Nat)}
    {q : Kernel ((A × T) × Nat) ((A × T) × Nat)}
    (h : Scratch initial rep init cost)
    (simulation : Kernel.Buffered (((Reserve.same A).prod rep).prod (Reserve.same Nat))
      (((Reserve.same A).prod rep).prod (Reserve.same Nat)) p q rate factor)
    {x : A} {n f : Nat} {post : (A × S) × Nat → Prop} {goal : A × Nat → Prop}
    (measured :
      p.Meets ((x, initial), n) post (f * (n + 1)))
    (lift : ∀ (z : (A × T) × Nat) (a : (A × S) × Nat), post a →
      z.1.1 = a.1.1 → z.2 = a.2 → goal (z.1.1, z.2)) :
    (trial init q (rate * f)).Meets (x, n) goal
      (1 + cost * (rate * f * (n + 1) + 1) + factor * (f * (n + 1)) + 1 + 1) := by
  have prepared := ((h.ready x (rate * f * (n + 1))).first n).prepare
    (x := (x, n)) (fun x : A × Nat => ((x.1, rate * f * (x.2 + 1)), x.2))
  have run := prepared.thenDo (r := q) (m := factor * (f * (n + 1))) (fun y hy =>
    simulation.meets measured (by
      rw [← Nat.mul_assoc]
      exact ⟨hy.1, hy.2⟩))
  have recorded := run.map (fun z => ((z.1.1, z.2), z.1.2))
    (goal := fun z => goal z.1) (by
      rintro z ⟨a, hg, hr⟩
      exact lift z a hg hr.1.1 hr.2)
  exact release (goal := goal) recorded

/-- Run a computation that preserves the public input and reports the
unused part of its allowance. Keeping only those two values permits the
whole trial to be repeated from scratch. -/
theorem try_meets {p : Kernel ((A × S) × Nat) ((A × S) × Nat)}
    {q : Kernel ((A × T) × Nat) ((A × T) × Nat)}
    (h : Scratch initial rep init cost)
    (simulation : Kernel.Buffered (((Reserve.same A).prod rep).prod (Reserve.same Nat))
      (((Reserve.same A).prod rep).prod (Reserve.same Nat)) p q rate factor)
    {x : A} {n k f : Nat} (measured :
      p.Meets ((x, initial), n) (fun z => z.1.1 = x ∧ z.2 = n - k) (f * (n + 1))) :
    (trial init q (rate * f)).Meets (x, n) (fun z => z.1 = x ∧ (z.2 ≠ 0 ↔ k < n))
      ((cost * (rate * f + 1) + factor * f + 3) * (n + 1)) := by
  refine (try_transfer h simulation measured
    (goal := fun z => z.1 = x ∧ (z.2 ≠ 0 ↔ k < n)) ?_).weaken (fun _ hz => hz) ?_
  · rintro z a ⟨hx, hk⟩ hx' hk'
    exact ⟨hx'.trans hx, by change z.2 ≠ 0 ↔ k < n; omega⟩
  have le := Nat.mul_le_mul_left cost
    (show rate * f * (n + 1) + 1 ≤ (rate * f + 1) * (n + 1) by
      rw [Nat.add_mul, Nat.one_mul]; omega)
  rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc cost, Nat.mul_assoc factor]
  omega

/-- Run a computation with private workspace, retaining any predicate of
its public result and remaining allowance. -/
theorem try_result {p : Kernel ((A × S) × Nat) ((A × S) × Nat)}
    {q : Kernel ((A × T) × Nat) ((A × T) × Nat)}
    (h : Scratch initial rep init cost)
    (simulation : Kernel.Buffered (((Reserve.same A).prod rep).prod (Reserve.same Nat))
      (((Reserve.same A).prod rep).prod (Reserve.same Nat)) p q rate factor)
    {x : A} {n f : Nat} {goal : A × Nat → Prop} (measured :
      p.Meets ((x, initial), n) (fun z => goal (z.1.1, z.2)) (f * (n + 1))) :
    (trial init q (rate * f)).Meets (x, n) goal
      ((cost * (rate * f + 1) + factor * f + 3) * (n + 1)) := by
  refine (try_transfer h simulation measured (goal := goal) ?_).weaken (fun _ hz => hz) ?_
  · intro z a ha hx hk
    rwa [hx, hk]
  have le := Nat.mul_le_mul_left cost
    (show rate * f * (n + 1) + 1 ≤ (rate * f + 1) * (n + 1) by
      rw [Nat.add_mul, Nat.one_mul]; omega)
  rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc cost, Nat.mul_assoc factor]
  omega

def finish (init : Kernel (A × Nat) (A × T)) (body : Kernel (A × T) (B × T))
    (rate : Nat) : Kernel (A × Nat) B :=
  Kernel.scope ((init.prepare (fun x : A × Nat => (x.1, rate * x.2))).thenDo body)

theorem finish_meets {p : Kernel (A × S) (B × S)} {q : Kernel (A × T) (B × T)}
    (h : Scratch initial rep init cost)
    (simulation : Kernel.Buffered ((Reserve.same A).prod rep) ((Reserve.same B).prod rep)
      p q rate factor) {x : A} {n : Nat} {goal : B → Prop}
    (final : p.Meets (x, initial) (fun z => goal z.1) n) :
    (finish init q rate).Meets (x, n) goal
      ((cost * (rate + 1) + factor + 2) * (n + 1)) := by
  have prepared := (h.ready x (rate * n)).prepare (x := (x, n))
    (fun x : A × Nat => (x.1, rate * x.2))
  have run := prepared.thenDo (r := q) (m := factor * n)
    (fun y hy => simulation.meets final hy)
  have result := run.weaken (Q := fun z => goal z.1) (by
    rintro z ⟨a, hg, hr⟩
    have hz : z.1 = a.1 := hr.1
    rwa [hz]) le_rfl
  apply (release (goal := goal) result).weaken (fun _ h => h)
  have le := Nat.mul_le_mul_left cost
    (show rate * n+1 ≤ (rate + 1) * (n + 1) by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_succ]; omega)
  rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc cost, Nat.mul_succ factor]
  omega

end Scratch
end Engine
