import Engine.KernelMap

/-! An optional constant-factor specification for metered kernels.
The exact work of every execution is still accounted for by Kernel.Solves. -/

namespace Engine.Kernel

variable {A B C : Type}

/-- A successful run bounded by a uniform multiple of the stated
input-dependent time estimate, including constant work. -/
def RunsIn (p : Kernel A B) (goal : A → B → Prop) (time : A → Nat) : Prop :=
  ∃ C : Nat, p.Solves goal (fun x => C * (time x + 1))

variable {p q : Kernel A B} {P Q : A → B → Prop} {a b : A → Nat}

theorem Solves.runsIn (h : p.Solves P a) : p.RunsIn P a :=
  ⟨1, h.bound (fun x => by simp)⟩

namespace RunsIn

theorem refine (h : p.RunsIn P a) (imp : ∀ x y, P x y → Q x y) : p.RunsIn Q a := by
  obtain ⟨C, hc⟩ := h
  exact ⟨C, hc.refine imp⟩

/-- Enlarge the estimate by any uniform constant-factor comparison,
allowing its own constant term. -/
theorem bound (h : p.RunsIn P a) (K : Nat)
    (le : ∀ x, a x ≤ K * (b x + 1)) : p.RunsIn P b := by
  obtain ⟨C, hc⟩ := h
  refine ⟨C * (K + 1), hc.bound ?_⟩
  intro x
  rw [Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  rw [Nat.add_mul, Nat.one_mul]
  have hx := le x
  omega

/-- A later cost estimate may depend on the intermediate result.
Bounding it by an input-dependent estimate yields a sum of the two. -/
theorem thenDo {r : Kernel B C} {R : B → C → Prop} {rest : B → Nat}
    {estimate : A → Nat} (h : p.RunsIn P a) (next : r.RunsIn R rest)
    (le : ∀ x y, P x y → rest y ≤ estimate x) :
    (p.thenDo r).RunsIn (fun x z => ∃ y, P x y ∧ R y z)
      (fun x => a x + estimate x) := by
  obtain ⟨K, hk⟩ := h
  obtain ⟨L, hl⟩ := next
  refine ⟨K + L, hk.thenDo hl ?_⟩
  intro x y hy
  change K * (a x + 1) + L * (rest y + 1) ≤ (K + L) * (a x + estimate x + 1)
  rw [Nat.add_mul]
  exact Nat.add_le_add
    (Nat.mul_le_mul_left K (by omega))
    (Nat.mul_le_mul_left L (by have := le x y hy; omega))

theorem map {goal : A → C → Prop} (h : p.RunsIn P a) (f : B → C)
    (post : ∀ x y, P x y → goal x (f y)) : (p.map f).RunsIn goal a := by
  obtain ⟨K, hk⟩ := h
  refine ⟨K + 1, (hk.map f post).bound ?_⟩
  intro x
  rw [Nat.add_mul, Nat.one_mul]
  omega

theorem prepare (h : p.RunsIn P a) (f : C → A) :
    (p.prepare f).RunsIn (fun x => P (f x)) (fun x => a (f x)) := by
  obtain ⟨K, hk⟩ := h
  refine ⟨K + 1, (hk.prepare f).bound ?_⟩
  intro x
  change 1 + K * (a (f x) + 1) ≤ (K + 1) * (a (f x) + 1)
  rw [Nat.add_mul, Nat.one_mul]
  omega

theorem first (h : p.RunsIn P a) (C : Type) :
    (p.first C).RunsIn (fun x y => P x.1 y.1 ∧ y.2 = x.2) (fun x => a x.1) := by
  obtain ⟨K, hk⟩ := h
  exact ⟨K, hk.first C⟩

theorem second (h : p.RunsIn P a) (C : Type) :
    (p.second C).RunsIn (fun x y => P x.2 y.2 ∧ y.1 = x.1) (fun x => a x.2) := by
  obtain ⟨K, hk⟩ := h
  exact ⟨K, hk.second C⟩

/-- Either branch is bounded by the maximum of the estimates, while the
constant-factor witness also pays for the test. -/
theorem branch (h : p.RunsIn P a) (next : q.RunsIn P b) (g : A → Prop) :
    (Kernel.branch g p q).RunsIn P (fun x => max (a x) (b x)) := by
  obtain ⟨K, hk⟩ := h
  obtain ⟨L, hl⟩ := next
  refine ⟨max K L + 1, ?_⟩
  intro x
  by_cases hg : g x
  · refine ((hk x).branch_true hg).weaken (fun _ hy => hy) ?_
    change 1 + K * (a x + 1) ≤ (max K L + 1) * (max (a x) (b x) + 1)
    have hmul := Nat.mul_le_mul (Nat.le_max_left K L)
      (Nat.add_le_add_right (Nat.le_max_left (a x) (b x)) 1)
    rw [Nat.add_mul, Nat.one_mul]
    omega
  · refine ((hl x).branch_false hg).weaken (fun _ hy => hy) ?_
    change 1 + L * (b x + 1) ≤ (max K L + 1) * (max (a x) (b x) + 1)
    have hmul := Nat.mul_le_mul (Nat.le_max_right K L)
      (Nat.add_le_add_right (Nat.le_max_right (a x) (b x)) 1)
    rw [Nat.add_mul, Nat.one_mul]
    omega

end RunsIn
end Engine.Kernel
