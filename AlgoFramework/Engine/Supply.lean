import Engine.Domain

/-! A constant parameter may be supplied outside a computation and kept
alongside its earlier stages until the stage that uses it. -/
namespace Engine.Kernel

structure Supply {A B V : Type} (v : V) (p : Kernel A B) (q : Kernel (A × V) B) : Prop where
  run : ∀ {a b k}, p.run a b k → q.run (a, v) b k

namespace Supply

variable {A B C V E : Type} {v : V} {p : Kernel A B} {q : Kernel (A × V) B}

theorem action (v : V) (f : A → B) (g : A × V → B) (eq : ∀ a, g (a, v) = f a) :
    Supply v (act f) (act g) where
  run := by
    intro a b k hr
    obtain ⟨rfl, rfl⟩ := hr
    exact ⟨(eq a).symm, rfl⟩

/-- Carry the parameter through an earlier computation. -/
theorem before (p : Kernel A B) {r : Kernel B C} {q : Kernel (B × V) C}
    (h : Supply v r q) : Supply v (p.thenDo r) ((p.first V).thenDo q) where
  run := by
    intro a c k hr
    obtain ⟨b, i, j, hp, hq, rfl⟩ := hr
    exact ⟨(b, v), i, j, ⟨hp, rfl⟩, h.run hq, rfl⟩

/-- Once consumed by a computation, the parameter is no longer needed
by the subsequent stage. -/
theorem after (h : Supply v p q) (r : Kernel B C) :
    Supply v (p.thenDo r) (q.thenDo r) where
  run := by
    intro a c k hr
    obtain ⟨b, i, j, hp, hq, rfl⟩ := hr
    exact ⟨b, i, j, h.run hp, hq, rfl⟩

theorem meets (h : Supply v p q) {a : A} {goal : B → Prop} {n : Nat}
    (source : p.Meets a goal n) : (q.prepare (fun x => (x, v))).Meets a goal (n + 1) := by
  obtain ⟨b, k, hr, hb, hk⟩ := source
  exact ⟨b, 1 + k, ⟨(a, v), 1, k, ⟨rfl, rfl⟩, h.run hr, rfl⟩, hb, by omega⟩

theorem solves (h : Supply v p q) {goal : A → B → Prop} {time : A → Nat}
    (source : p.Solves goal time) :
    (q.prepare (fun x => (x, v))).Solves goal (fun x => time x + 1) :=
  fun x => h.meets (source x)

theorem solvesOn (h : Supply v p q) {d : Domain E A} {goal : E → B → Prop} {time : A → Nat}
    (source : p.SolvesOn d goal time) :
    (q.prepare (fun x => (x, v))).SolvesOn d goal (fun x => time x + 1) :=
  fun x => h.meets (source x)

end Supply

variable {A B E : Type} {p : Kernel A B} {time : A → Nat} {k : Nat}

private theorem squeeze_bound (k n : Nat) : k * ((n + 1) + 1) ≤ (2 * k) * (n + 1) := by
  rw [Nat.mul_comm 2 k, Nat.mul_assoc]
  exact Nat.mul_le_mul_left k (by omega)

/-- Absorb one additional action inside a scaled work allowance. -/
theorem Solves.squeeze {goal : A → B → Prop}
    (h : p.Solves goal (fun x => k * ((time x + 1) + 1))) :
    p.Solves goal (fun x => (2 * k) * (time x + 1)) :=
  h.bound (fun x => squeeze_bound k (time x))

theorem SolvesOn.squeeze {d : Domain E A} {goal : E → B → Prop}
    (h : p.SolvesOn d goal (fun x => k * ((time x + 1) + 1))) :
    p.SolvesOn d goal (fun x => (2 * k) * (time x + 1)) :=
  h.bound (fun x => squeeze_bound k (time (d.encode x)))

end Engine.Kernel
